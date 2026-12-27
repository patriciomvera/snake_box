import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s38653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255332443) (lf 6789140484234552836104) (lf 57349)) (node (lf 103914654638229) (lf 3539327) (lf 990895278289027120) (lf 103914654638229)) (node (lf 9150449853405433495704) (lf 927825091357114392) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 104576584825608357357961290) (lf 981901273039798344) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 13745036271623) (lf 3219847) (lf 9002956938666584981512) (lf 13745036271623)) (node (lf 1400995) (lf 1597512) (lf 7674728343549600366652) (lf 1400995)) (node (lf 1597507) (lf 9298113862040845713436) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 9127321608) (lf 1843297) (lf 1843297))) (node (node (lf 927837190347636870) (lf 3522863) (lf 91269397528596) (lf 927837190347636870)) (node (lf 837765199679471754) (lf 1135026963804553306) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206509461643) (lf 116560447045686) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781927) (lf 882796792805621798) (lf 16577781927) (lf 16577781927))) (node (node (lf 14429659287) (lf 3277139) (lf 882796790993518630) (lf 14429659287)) (node (lf 16443023509) (lf 123151745351696) (lf 16443023509) (lf 16443023509)) (node (lf 50033483997203) (lf 9298023799943902789678) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577896691) (lf 936857586962661446) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597575) (lf 70926889558077) (lf 8707628889501600137224) (lf 1597575)) (node (lf 270359) (lf 138551552344080) (lf 1062960569982206000) (lf 270359)) (node (lf 7010609527555859234970) (lf 9298140881439586730008) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956382669815962) (lf 1117005965339246668) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 92369178402950) (lf 3326221) (lf 747674507178983436) (lf 92369178402950)) (node (lf 56628003266567) (lf 16643981347) (lf 8117477227315245695044) (lf 56628003266567)) (node (lf 97926681115941660810297348) (lf 7084333443002902364200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 891817738975625228) (lf 942187) (lf 942187))) (node (node (lf 5570224147) (lf 3359035) (lf 8707709960891962720276) (lf 5570224147)) (node (lf 131403384971431) (lf 85767007469584) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132727140421) (lf 116561118134336) (lf 51132727140421) (lf 51132727140421)) (node (lf 8255266891) (lf 105015708942384) (lf 8255266891) (lf 8255266891))) (node (node (lf 10330428900450345582600) (lf 3244381) (lf 114360350015526) (lf 10330428900450345582600)) (node (lf 93696104730988573316399126) (lf 981901273039798288) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8929206032956583854226) (lf 981884780365316150) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936101522781798484) (lf 13960208464) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4630683653) (lf 139104664395965) (lf 6936804508817045258248) (lf 4630683653)) (node (lf 1564827) (lf 89620667236380) (lf 1099008059235991600) (lf 1564827)) (node (lf 139101174472891) (lf 119857237147676) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057693) (lf 8043735292514105196622) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 11476885643) (lf 3375389) (lf 7674674273965792755724) (lf 11476885643)) (node (lf 1384489) (lf 105564055601216) (lf 134153707094086) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 8265006128515753967656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 860285395295158292) (lf 1990851) (lf 1990851))) (node (node (lf 46731190509573) (lf 3227973) (lf 91270471270436) (lf 46731190509573)) (node (lf 1466419) (lf 12214255632) (lf 1466419) (lf 1466419)) (node (lf 114912858300615) (lf 14362001484) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441399517260) (lf 860290894866645042) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 6107127827) (lf 3178861) (lf 101166478721066) (lf 6107127827)) (node (lf 35737953558569) (lf 9297861658262689251352) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206611) (lf 963875879145504832) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147507) (lf 16375513183) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2617368583) (lf 115457138689183988937637950) (lf 7453367386077380771848) (lf 2617368583)) (node (lf 6509830161) (lf 1134999476013858856) (lf 8707746009480191049784) (lf 6509830161)) (node (lf 1564855) (lf 927827290380369948) (lf 1564855) (lf 1564855)) (node (lf 139103053717661) (lf 860264503768612872) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 9463480452) (lf 3326245) (lf 8117477196528920117260) (lf 9463480452)) (node (lf 12416524455) (lf 119859854393420) (lf 129757136912476) (lf 12416524455)) (node (lf 12101424440460528091144) (lf 102266258800686) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676933) (lf 1062954525352886292) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235077) (lf 3195211) (lf 107763145932836) (lf 117108257235077)) (node (lf 16443187379) (lf 1008901980485435408) (lf 16443187379) (lf 16443187379)) (node (lf 44535523155985) (lf 136353804124246) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943791) (lf 882810542942093372) (lf 16040943791) (lf 16040943791))) (node (node (lf 51129237020685) (lf 3473785) (lf 990889780730806320) (lf 51129237020685)) (node (lf 16711622839) (lf 136349643374616) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 9298113881832055013440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 8707493781512778776584) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 90119) (lf 16980599003) (lf 90169080578056) (lf 90119)) (node (lf 121508719763613) (lf 89620666875920) (lf 936856480001851440) (lf 121508719763613)) (node (lf 33539064422427) (lf 1008889885857742872) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439179) (lf 1008923970718318664) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 40134926016521) (lf 3293443) (lf 8707854069482969071624) (lf 40134926016521)) (node (lf 1315106069458231330) (lf 1597516) (lf 108864268189756) (lf 1315106069458231330)) (node (lf 680003) (lf 100066832859176) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 990866691188293640) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 44531361882121) (lf 3162419) (lf 846758097833033748) (lf 44531361882121)) (node (lf 8633913991695749628042) (lf 864774695634010128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173196812426) (lf 136351656640566) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16711999657) (lf 860285396771553322) (lf 16711999657) (lf 16711999657))) (node (node (lf 14429642887) (lf 3359063) (lf 11140464678) (lf 14429642887)) (node (lf 1098979476094877844) (lf 116553870311440) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 102157552558725185994768402) (lf 1008901980485681198) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 990900782491205702) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335443) (lf 68726792364093) (lf 882780298319101960) (lf 1335443)) (node (lf 221199) (lf 10201096216) (lf 990906273405468720) (lf 221199)) (node (lf 9224227823600260169882) (lf 7084306414808068325404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 1008922871206674508) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 2885787659) (lf 3490065) (lf 765688905688498188) (lf 2885787659)) (node (lf 88859811120682653817520134) (lf 16912769148) (lf 8707800059272789360708) (lf 88859811120682653817520134)) (node (lf 125357547602052) (lf 8264925063722461151272) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892581) (lf 12818939916) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3178813) (lf 108861583835156) (lf 10134659219)) (node (lf 1071961176664260774) (lf 837761893560287248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132727140365) (lf 136352327729216) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846266603) (lf 107758515421232) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715094446217) (lf 3375457) (lf 129753513033766) (lf 101715094446217)) (node (lf 101717107859607) (lf 981902372551442448) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045651) (lf 8043735279319965663286) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549875) (lf 14094426194) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074084997) (lf 1139548161054572732) (lf 101164197019656) (lf 11074084997)) (node (lf 1564815) (lf 927848736091652124) (lf 108863597101106) (lf 1564815)) (node (lf 12953559197) (lf 6862972507520915324956) (lf 12953559197) (lf 12953559197)) (node (lf 68725718491165) (lf 9150566958536455831630) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 15944059559947) (lf 3522845) (lf 7674692288364302270476) (lf 15944059559947)) (node (lf 31339370061863) (lf 1116998271643877440) (lf 115462277578826) (lf 31339370061863)) (node (lf 127008023109831) (lf 954855485617012776) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 882810540257738772) (lf 1876069) (lf 1876069))) (node (node (lf 10182981044251920580612) (lf 3162439) (lf 828752495148138532) (lf 10182981044251920580612)) (node (lf 11289920813158002606098) (lf 622608) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858267791) (lf 16912449612) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 860290895269298232) (lf 16980484325) (lf 16980484325))) (node (node (lf 12550643867) (lf 3342701) (lf 107763548586026) (lf 12550643867)) (node (lf 66524279136297) (lf 9297915701458217795608) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704470319253) (lf 1135012667535720512) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986798679) (lf 5460866824533992112136) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4765048839) (lf 2023663) (lf 8707745983091911983112) (lf 4765048839)) (node (lf 15100813469) (lf 12215148598) (lf 8707773031077955321912) (lf 15100813469)) (node (lf 35737953509409) (lf 1008892084880998428) (lf 35737953509409) (lf 35737953509409)) (node (lf 1135030266232520860) (lf 860280996443275272) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 1171471) (lf 3260711) (lf 8707800028486463782924) (lf 1171471)) (node (lf 11342749833) (lf 138549404860492) (lf 11342749833) (lf 11342749833)) (node (lf 50033081294923) (lf 113261375242286) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 860290893927120932) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295474325) (lf 3342667) (lf 111061680865316) (lf 14295474325)) (node (lf 12013838485) (lf 105557948629008) (lf 12013838485) (lf 12013838485)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958125) (lf 12617244732) (lf 1958125) (lf 1958125))) (node (node (lf 85837127537679366701088780) (lf 3219847) (lf 891813885987192880) (lf 85837127537679366701088780)) (node (lf 101717107875993) (lf 8264925054926368129048) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804116164759) (lf 116553870311496) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693423836756623476) (lf 6567707497755597504520) (lf 1693423836756623476) (lf 1693423836756623476))))) (node (node (node (node (lf 1106053) (lf 16846250203) (lf 91268592222216) (lf 1106053)) (node (lf 121508719730829) (lf 1597456) (lf 1062957271447273520) (lf 121508719730829)) (node (lf 94905178124558541550665754) (lf 1116976278525280280) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1135026961187029064) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 79791760605869319544422404) (lf 3408135) (lf 7231790286609372577804) (lf 79791760605869319544422404)) (node (lf 11342749829) (lf 14228414548) (lf 120958896275516) (lf 11342749829)) (node (lf 1728707) (lf 11274911784) (lf 1728707) (lf 1728707)) (node (lf 123709958095008) (lf 860277698176778252) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 82209907356971112272592904) (lf 3309875) (lf 9932505108) (lf 82209907356971112272592904)) (node (lf 61026184060967) (lf 981868287690473488) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162635) (lf 12482871354) (lf 59928820162635) (lf 59928820162635)) (node (lf 2039977) (lf 882798991828877354) (lf 2039977) (lf 2039977))) (node (node (lf 13745439023113) (lf 3490135) (lf 7674674288259443916838) (lf 13745439023113)) (node (lf 31339772796967) (lf 138546787221520) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410953392339) (lf 864791189114060854) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 936859785985917002) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 872488965) (lf 139105067245805) (lf 945830694041813000) (lf 872488965)) (node (lf 86441664369572614215221262) (lf 927831143637172248) (lf 990907372917112880) (lf 86441664369572614215221262)) (node (lf 68723570860061) (lf 100066027552796) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 1008923970718318668) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 2885902347) (lf 3277077) (lf 882782497342357516) (lf 2885902347)) (node (lf 127005875314855) (lf 1135014320159031342) (lf 134153572876356) (lf 127005875314855)) (node (lf 56630151028807) (lf 7084387486198430908456) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876131) (lf 1062926485121916940) (lf 1876131) (lf 1876131))) (node (node (lf 12013723795) (lf 3408193) (lf 115458653700116) (lf 12013723795)) (node (lf 35737416622121) (lf 927833887449874448) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928551661581) (lf 14227767368) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 115461539381296) (lf 16040943787) (lf 16040943787))) (node (node (lf 828750302635278484) (lf 3490145) (lf 846770192460939306) (lf 828750302635278484)) (node (lf 135801968418967) (lf 1135026961187029008) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158293) (lf 102259682246714) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980582645) (lf 1062964973599031378) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 13221601413) (lf 1056887) (lf 7305757404690416893960) (lf 13221601413)) (node (lf 2214830105) (lf 1135014318951071772) (lf 129754318340146) (lf 2214830105)) (node (lf 1135012671898730652) (lf 819740898920677404) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218715) (lf 9298167936022699835476) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 42333143965709) (lf 3473695) (lf 7674728317161321299980) (lf 42333143965709)) (node (lf 26940786647049) (lf 119857706909768) (lf 115462680232016) (lf 26940786647049)) (node (lf 1035941177349128326) (lf 927833887450169384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564549) (lf 909832138022010900) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268876947) (lf 3293511) (lf 945846087204601892) (lf 10268876947)) (node (lf 16308953267) (lf 14630469648) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092566125297862) (lf 123159127523406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 936853738202202168) (lf 7449927759) (lf 7449927759))) (node (node (lf 8043618171440365453450) (lf 3228021) (lf 120957688315946) (lf 8043618171440365453450)) (node (lf 66524816023577) (lf 105563317338136) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704470204565) (lf 1116998268757835840) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 6789032397843495747592) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11208302727) (lf 8658067577) (lf 108860778528776) (lf 11208302727)) (node (lf 1008911880453062808) (lf 13087752250) (lf 8707800052675719594040) (lf 1008911880453062808)) (node (lf 96718788228421268288241696) (lf 1008892084881031196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 794719) (lf 860290892048072712) (lf 794719) (lf 794719))) (node (node (lf 3154239495) (lf 3195179) (lf 134149814779916) (lf 3154239495)) (node (lf 32438747488267) (lf 963883583041880142) (lf 32438747488267) (lf 32438747488267)) (node (lf 58829979607051) (lf 123156980039726) (lf 58829979607051) (lf 58829979607051)) (node (lf 6912794663) (lf 945860936114782244) (lf 6912794663) (lf 6912794663))) (node (node (lf 1677910023) (lf 3440975) (lf 129753378816036) (lf 1677910023)) (node (lf 12685090965) (lf 963875879145439248) (lf 12685090965) (lf 12685090965)) (node (lf 12396644407632502292552) (lf 9297996778346138517550) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15973843152) (lf 945863680263340100) (lf 15973843152) (lf 15973843152))) (node (node (lf 85837127663781805736230924) (lf 3506557) (lf 12348489776) (lf 85837127663781805736230924)) (node (lf 12953526425) (lf 7084387477402337886232) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951382) (lf 138546787221576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693423836756607032) (lf 7453151213295266594824) (lf 1693423836756607032) (lf 1693423836756607032))))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 7231889363602151653384) (lf 1597573)) (node (lf 8117414157133615939724) (lf 116561319460880) (lf 1062958370958917680) (lf 8117414157133615939724)) (node (lf 103916399648923) (lf 9150512885654113337368) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 954876376337989708) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 756688309476966532) (lf 3178765) (lf 6125057699778824273932) (lf 756688309476966532)) (node (lf 30239724216359) (lf 14631067738) (lf 7453376426261984362564) (lf 30239724216359)) (node (lf 55531042054213) (lf 119858042454056) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 860288693293219852) (lf 876645) (lf 876645))) (node (node (lf 82209907429036952849055752) (lf 3506487) (lf 97866467393556) (lf 82209907429036952849055752)) (node (lf 91276186993368266130636814) (lf 10469212176) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 42336231399437) (lf 138550948364346) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 12819185706) (lf 7315742795) (lf 7315742795))) (node (node (lf 31337759285257) (lf 3473755) (lf 103365233573926) (lf 31337759285257)) (node (lf 65424633258023) (lf 1008919572671741968) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 9298023804341949300790) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 13556768842) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1409392645) (lf 139105067180221) (lf 1098953083654111240) (lf 1409392645)) (node (lf 1564833) (lf 10940022812) (lf 15838576688) (lf 1564833)) (node (lf 1423205656064114716) (lf 10469605404) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725987057749) (lf 1135026961187029068) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 11476770955) (lf 3408153) (lf 990868890009862156) (lf 11476770955)) (node (lf 8486322024707362447522) (lf 1008906383028650038) (lf 114362497499206) (lf 8486322024707362447522)) (node (lf 56629748359175) (lf 864783492532666408) (lf 56629748359175) (lf 56629748359175)) (node (lf 1892515) (lf 747678908379611156) (lf 1892515) (lf 1892515))) (node (node (lf 14161436819) (lf 3522881) (lf 8707854076080038838292) (lf 14161436819)) (node (lf 1369129474381430824) (lf 1008898681950502928) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 44535523139655) (lf 16643981384) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 120959097602096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269787) (lf 3228003) (lf 990885382684278826) (lf 1269787)) (node (lf 9076653869361651925142) (lf 6862891440528599253016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 9150539925943575281722) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 14764728412) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1105927) (lf 1007727) (lf 103363220307976) (lf 1105927)) (node (lf 2214797329) (lf 13087604776) (lf 7453367412465659838520) (lf 2214797329)) (node (lf 516151) (lf 837755297430192156) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 105012756471820) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 9887797112474035109892) (lf 3195173) (lf 108861046964236) (lf 9887797112474035109892)) (node (lf 101716168335525) (lf 116559171977292) (lf 8707854109065387671632) (lf 101716168335525)) (node (lf 40136939708425) (lf 1116985074618302504) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 12819005460) (lf 2007269) (lf 2007269))) (node (node (lf 86321931657349) (lf 3424585) (lf 1098968476816900132) (lf 86321931657349)) (node (lf 8929061901273685835922) (lf 864786790262095888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 136353669906516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958119) (lf 14966784056) (lf 1958119) (lf 1958119))) (node (node (lf 18143888187405) (lf 3252619) (lf 846774590507466800) (lf 18143888187405)) (node (lf 11511308765289750265880) (lf 116558433779736) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1098995421161226388) (lf 9150512907644345892928) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 7674476113383164837896) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208417415) (lf 8658034753) (lf 8707773004689676255240) (lf 11208417415)) (node (lf 352291) (lf 13087801408) (lf 129754720993336) (lf 352291)) (node (lf 106115624304824) (lf 9150512887853136592924) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 909801897895477256) (lf 1843423) (lf 1843423))) (node (node (lf 13892706443) (lf 3326251) (lf 90169885884436) (lf 13892706443)) (node (lf 10994736881380117200906) (lf 1008922875703066708) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99740291233316286277107722) (lf 105565330604086) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1892519) (lf 990896932388569124) (lf 1892519) (lf 1892519))) (node (node (lf 5838921751) (lf 3244369) (lf 6936741474914936373286) (lf 5838921751)) (node (lf 16443187349) (lf 113254932742160) (lf 16443187349) (lf 16443187349)) (node (lf 50033618231379) (lf 7822284274044454305838) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 990899676537126980) (lf 7852679251) (lf 7852679251))) (node (node (lf 103914386186381) (lf 3408255) (lf 909830483788398640) (lf 103914386186381)) (node (lf 16711622809) (lf 864774696439644184) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278219) (lf 1008919572671742024) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905708437688) (lf 8707529810309797806088) (lf 136905708437688) (lf 136905708437688)))))) (node (node (node (node (node (lf 90117) (lf 8255135803) (lf 7231862342004387381256) (lf 90117)) (node (lf 121506840682645) (lf 1597475) (lf 1062952873400696880) (lf 121506840682645)) (node (lf 1531963) (lf 954846689523990552) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 1008922871206674504) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 40133852209159) (lf 3252619) (lf 120955406614536) (lf 40133852209159)) (node (lf 1466531) (lf 622627) (lf 107764756545596) (lf 1466531)) (node (lf 565315) (lf 8265123215508996046876) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 12818907144) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 26939175854093) (lf 3211569) (lf 9002758786880050085908) (lf 26939175854093)) (node (lf 1053944579064422562) (lf 1135030262339436640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173398212802) (lf 117659958689846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15503777959) (lf 12819152934) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282159251) (lf 3293523) (lf 891803990382477350) (lf 12282159251)) (node (lf 846777896962130068) (lf 136347495497744) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 63227623530515) (lf 95662612480046) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846332147) (lf 945864786217418822) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1204363) (lf 68727329366109) (lf 801715503818473480) (lf 1204363)) (node (lf 270351) (lf 878287699444989976) (lf 1098989367538040880) (lf 270351)) (node (lf 9224227824150620029098) (lf 9150593950447406153752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 1135020364117164108) (lf 1810525) (lf 1810525))) (node (node (lf 92369178402948) (lf 3375377) (lf 6936723446222775697420) (lf 92369178402948)) (node (lf 56628540137479) (lf 16644333688) (lf 8707773037675025088580) (lf 56628540137479)) (node (lf 97926681115943859833552900) (lf 783718698971414568) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876579) (lf 909804096918732812) (lf 876579) (lf 876579))) (node (node (lf 3422773267) (lf 3391803) (lf 7453367392674450538516) (lf 3422773267)) (node (lf 131403384971407) (lf 1008892084880637968) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 117660629778496) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255266859) (lf 105015977410608) (lf 8255266859) (lf 8255266859))) (node (node (lf 84122774184073) (lf 3277149) (lf 8707800042780114944038) (lf 84122774184073)) (node (lf 101717107957927) (lf 1008922871206674448) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929206034056095482002) (lf 1008906378532192310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 13959422032) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4630814725) (lf 139104127525053) (lf 7231952413996934955016) (lf 4630814725)) (node (lf 1826971) (lf 107212853280796) (lf 103366038880306) (lf 1826971)) (node (lf 12685107357) (lf 123155772080156) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556749) (lf 8043744299713359953998) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 13624369291) (lf 3391773) (lf 101164465455116) (lf 13624369291)) (node (lf 26940786663461) (lf 927847087293972544) (lf 114362765934666) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 9298023796645367906344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 860288693830090772) (lf 1990819) (lf 1990819))) (node (node (lf 10182728842672787832836) (lf 3260741) (lf 765702099828031524) (lf 10182728842672787832836)) (node (lf 32439284424723) (lf 12482723856) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405666967755) (lf 14630469708) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788191944845590604) (lf 12819251250) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 6107389979) (lf 3244397) (lf 7453331375972059414570) (lf 6107389979)) (node (lf 35737953558553) (lf 92369177608216) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510330785941) (lf 981890277923422272) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 1062970465587028060) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4764852231) (lf 2056439) (lf 7674728314962298044424) (lf 4764852231)) (node (lf 6510092321) (lf 11678277678) (lf 108863999754296) (lf 6510092321)) (node (lf 1564847) (lf 954848888547246108) (lf 1564847) (lf 1564847)) (node (lf 1135030266232520916) (lf 666607515869544456) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 10470137994) (lf 3162407) (lf 8707773006888699510796) (lf 10470137994)) (node (lf 11342766217) (lf 123156241842252) (lf 134155183489116) (lf 11342766217)) (node (lf 1477224663142154248) (lf 105564793733166) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15906676901) (lf 1098983322371915796) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295441557) (lf 3244363) (lf 8707745998485074772004) (lf 14295441557)) (node (lf 12685041829) (lf 864791188308672528) (lf 12685041829) (lf 12685041829)) (node (lf 53331750412361) (lf 123159932829786) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 936852082962071612) (lf 16040911055) (lf 16040911055))) (node (node (lf 51131384569877) (lf 3506553) (lf 1062947375842476080) (lf 51131384569877)) (node (lf 106115288719529) (lf 138548666662936) (lf 106115288719529) (lf 106115288719529)) (node (lf 12618104422856248573974) (lf 9298140903429819285568) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 6051198663690790535176) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 155655) (lf 16980598971) (lf 8707601867903835865096) (lf 155655)) (node (lf 103914386137229) (lf 92369915805712) (lf 945863679390810160) (lf 103914386137229)) (node (lf 67624059232299) (lf 1116976278525247512) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139091) (lf 1135024762163740744) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 40134926082057) (lf 3318163) (lf 9003074032256896827400) (lf 40134926082057)) (node (lf 10773348921001831055364) (lf 13825761358) (lf 111063291478076) (lf 10773348921001831055364)) (node (lf 1614019) (lf 102265856147496) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450596896) (lf 1062954524547579912) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 44533509398541) (lf 3195187) (lf 882786895388868628) (lf 44533509398541)) (node (lf 1433647) (lf 83567715745808) (lf 1433647) (lf 1433647)) (node (lf 8634058124478159274122) (lf 138550679928886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2040037) (lf 860288695306485802) (lf 2040037) (lf 2040037))) (node (node (lf 14429905047) (lf 3408215) (lf 1098969576328527910) (lf 14429905047)) (node (lf 1098981675118133396) (lf 119852807847952) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 102158438002440724053245970) (lf 7084387493895012302902) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 1062958376529264710) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 114852675792889672658419804) (lf 891787497708060680) (lf 1597587)) (node (lf 778267) (lf 13087473688) (lf 1062963868517138480) (lf 778267)) (node (lf 1548349) (lf 756690504137375772) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 1117009263874179148) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 5033271307) (lf 3522833) (lf 93467883945996) (lf 5033271307)) (node (lf 100617059377319) (lf 16913031292) (lf 115461874925636) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 7084369471799921393704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925349) (lf 9396019212) (lf 1925349) (lf 1925349))) (node (node (lf 10403094675) (lf 3277117) (lf 111060607123476) (lf 10403094675)) (node (lf 1071961176664260750) (lf 864783491727163408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 138551351017536) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 108864469516336) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715631349897) (lf 3408225) (lf 134151559610406) (lf 101715631349897)) (node (lf 135802102669479) (lf 1008923970718318608) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995624981) (lf 8265123229802647207990) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662549) (lf 14093639762) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221568645) (lf 1139548160517701820) (lf 8117396129536604045320) (lf 13221568645)) (node (lf 1826959) (lf 954870333855924252) (lf 114361155321906) (lf 1826959)) (node (lf 16980123837) (lf 783712102170083356) (lf 16980123837) (lf 16980123837)) (node (lf 105181121531399715726983244) (lf 9298140911126400680014) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 42332338626571) (lf 3359007) (lf 103363488743436) (lf 42332338626571)) (node (lf 26940786663433) (lf 1135012670153392192) (lf 120959835799626) (lf 26940786663433)) (node (lf 118211393151111) (lf 981877083783888936) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 882786897200971796) (lf 7852630117) (lf 7852630117))) (node (node (lf 10182981046450943836164) (lf 3211591) (lf 846766893926055972) (lf 10182981046450943836164)) (node (lf 11289920815357025861650) (lf 13825064976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405532717255) (lf 116562057658446) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554371817700) (lf 882810542673657912) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14698127515) (lf 3285391) (lf 7674737340853250474026) (lf 14698127515)) (node (lf 66524279136281) (lf 95667712540696) (lf 66524279136281) (lf 66524279136281)) (node (lf 134705007206597) (lf 927847081589702720) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986798647) (lf 6051162634893771505672) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 79187223900077411688054791) (lf 2023615) (lf 9002893888271801679880) (lf 79187223900077411688054791)) (node (lf 12953329817) (lf 12214362166) (lf 7748569360841078079544) (lf 12953329817)) (node (lf 70922862534705) (lf 1116978477548503068) (lf 70922862534705) (lf 70922862534705)) (node (lf 1135028616763703452) (lf 105012487651336) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 1140973575) (lf 3309863) (lf 115458116829196) (lf 1140973575)) (node (lf 12416524425) (lf 138551552344140) (lf 12416524425) (lf 12416524425)) (node (lf 58829174317131) (lf 116559910174766) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892455) (lf 882810541331480612) (lf 1892455) (lf 1892455))) (node (node (lf 7822122132367603810436) (lf 3375437) (lf 114360215797796) (lf 7822122132367603810436)) (node (lf 16443138213) (lf 105558217064464) (lf 16443138213) (lf 16443138213)) (node (lf 44535388905489) (lf 138555109113976) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040960209) (lf 1062954528037240892) (lf 16040960209) (lf 16040960209))) (node (node (lf 85837127663781805736280084) (lf 3375485) (lf 909828284765110320) (lf 85837127663781805736280084)) (node (lf 136901614297257) (lf 819738699897421848) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116066455) (lf 119852807848008) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 6936642379230459625480) (lf 13872528070710259515448) (lf 13872528070710259515448))))) (node (node (node (node (lf 1138821) (lf 16846250171) (lf 765686706665242632) (lf 1138821)) (node (lf 6936696433977169445004) (lf 105564055535632) (lf 1098986069003108400) (lf 6936696433977169445004)) (node (lf 94905178124558541550600218) (lf 1134990677303197720) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 1117015860944044104) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 79791760605869320014209028) (lf 3457287) (lf 7453151215494289850380) (lf 79791760605869320014209028)) (node (lf 15369314469) (lf 14227767363) (lf 129754989428796) (lf 15369314469)) (node (lf 1613893) (lf 113260972589096) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 860280996711710732) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 82209907429028706310520840) (lf 3326259) (lf 990873288056373268) (lf 82209907429028706310520840)) (node (lf 25841409253391) (lf 1008889885857349648) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921869) (lf 116560715481146) (lf 44535388921869) (lf 44535388921869)) (node (lf 136354878750888) (lf 909832139498405930) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 31337759301653) (lf 3539287) (lf 101166210285606) (lf 31337759301653)) (node (lf 31339772698647) (lf 954876376337989648) (lf 31339772698647) (lf 31339772698647)) (node (lf 133605092925651) (lf 7600923349557583544374) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 936859779543466058) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 139105067245789) (lf 9127198728) (lf 1409359877)) (node (lf 1319067) (lf 954870333587488792) (lf 1062964968028782640) (lf 1319067)) (node (lf 68723839311901) (lf 102265050841116) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398229021) (lf 1135024762163740748) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 5033517067) (lf 3293461) (lf 909804095509233676) (lf 5033517067)) (node (lf 100617059360903) (lf 864791194952532022) (lf 8707854102468317904964) (lf 100617059360903)) (node (lf 43435608825863) (lf 837761894499958824) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925351) (lf 1098983321835044876) (lf 1925351) (lf 1925351))) (node (node (lf 14161207443) (lf 3440961) (lf 120956211920916) (lf 14161207443)) (node (lf 26941189333009) (lf 954855485616750608) (lf 26941189333009) (lf 26941189333009)) (node (lf 59929625468941) (lf 14362001480) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250187) (lf 115455096930352) (lf 16846250187) (lf 16846250187))) (node (node (lf 828746454143238280) (lf 3514795) (lf 936842186350526506) (lf 828746454143238280)) (node (lf 135801968320663) (lf 1135030259721961488) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327672045637) (lf 954865381221662778) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114405) (lf 1062964968028889170) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11074183301) (lf 1056879) (lf 7453331357280361742344) (lf 11074183301)) (node (lf 2214830097) (lf 11274616867) (lf 134152364916786) (lf 2214830097)) (node (lf 1564735) (lf 819740899189112860) (lf 1564735) (lf 1564735)) (node (lf 123709890977949) (lf 8265123247394833252438) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 9887580933094851559428) (lf 3490079) (lf 107761535320076) (lf 9887580933094851559428)) (node (lf 31338833158153) (lf 123156241842248) (lf 120960238452816) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 954855485617045544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 909808494965243924) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235091) (lf 3342663) (lf 11006246948) (lf 117108257235091)) (node (lf 12550824083) (lf 15033171984) (lf 12550824083) (lf 12550824083)) (node (lf 8191291231262545068174) (lf 136353267253326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 945860937456959544) (lf 7449927727) (lf 7449927727))) (node (node (lf 1286173) (lf 3277173) (lf 129753781469226) (lf 1286173)) (node (lf 66524279021593) (lf 10201137176) (lf 66524279021593) (lf 66524279021593)) (node (lf 1098999269653364932) (lf 1135012667535753280) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130775) (lf 6936606350433440595976) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13355786375) (lf 8658067553) (lf 8707754990291166740488) (lf 13355786375)) (node (lf 1335331) (lf 12885426211) (lf 9002947957855609290808) (lf 1335331)) (node (lf 96718788228421268288176160) (lf 1134992876326453276) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 778331) (lf 846751503112175624) (lf 778331) (lf 778331))) (node (node (lf 5301723143) (lf 3244331) (lf 8707854071681992327180) (lf 5301723143)) (node (lf 10994520702000933650442) (lf 1135020366734786638) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99740291233317385855918146) (lf 136351119769646) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1958119) (lf 945846088077295652) (lf 1958119) (lf 1958119))) (node (node (lf 3691192343) (lf 3457359) (lf 134151425392676) (lf 3691192343)) (node (lf 16443220153) (lf 981890277923356688) (lf 16443220153) (lf 16443220153)) (node (lf 15101206735) (lf 864786790799114286) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 13153894463) (lf 1990771) (lf 1990771))) (node (node (lf 86322065875085) (lf 3539325) (lf 1062950674377408560) (lf 86322065875085)) (node (lf 16711688377) (lf 837753098406936600) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553853078) (lf 954876376337989704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130805) (lf 7748299118475156291592) (lf 16712130805) (lf 16712130805))))) (node (node (node (node (lf 1138823) (lf 68727732084845) (lf 7453250292487068925960) (lf 1138823)) (node (lf 8117414155484147122316) (lf 117660831105040) (lf 936859778536783920) (lf 8117414155484147122316)) (node (lf 138001394393259) (lf 9298086838244058185752) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 963883575726948428) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 83572078723204) (lf 3244301) (lf 738667307924226060) (lf 83572078723204)) (node (lf 25841275035655) (lf 14631329882) (lf 108864805060676) (lf 25841275035655)) (node (lf 46734143692805) (lf 123156577386536) (lf 46734143692805) (lf 46734143692805)) (node (lf 942181) (lf 860290892316508172) (lf 942181) (lf 942181))) (node (node (lf 1204243) (lf 3522871) (lf 7674674278363839266836) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 837755296490422288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59929625469003) (lf 12885491776) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 990896932791222314) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330320810210796666888) (lf 3490139) (lf 107763280150566) (lf 10330320810210796666888)) (node (lf 93696104730989123407855654) (lf 1117005965339246608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929206034056162730178) (lf 100060658991158) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306045013) (lf 990902975072010314) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2483134469) (lf 139105067049149) (lf 6936777487219280986120) (lf 2483134469)) (node (lf 1826977) (lf 13087506460) (lf 16375513136) (lf 1826977)) (node (lf 1423205656265465884) (lf 113260167282716) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 53332555767837) (lf 1117015860944044108) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 13624254603) (lf 3424537) (lf 1062926485121531916) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 1135007172595253302) (lf 115462009143366) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 7600923341861002149928) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990891) (lf 860280997248581652) (lf 1990891) (lf 1990891))) (node (node (lf 1220629) (lf 3547567) (lf 747687701318516772) (lf 1220629)) (node (lf 1369121227842846736) (lf 1116985074618007568) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 100948774286038799349235726) (lf 16912449608) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 129755190755376) (lf 1941613) (lf 1941613))) (node (node (lf 1946378251) (lf 3260771) (lf 1062942977795948586) (lf 1946378251)) (node (lf 9076653869361651826838) (lf 7084252369413516525592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879364) (lf 105558217130048) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549845) (lf 15839256684) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1006706695) (lf 1007711) (lf 8117414143935113560072) (lf 1006706695)) (node (lf 4362346521) (lf 107213658619944) (lf 7674728341350577111096) (lf 4362346521)) (node (lf 516143) (lf 864776895194464284) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 115461539487826) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 9887797112474236461060) (lf 3227941) (lf 8707754992490189996044) (lf 9887797112474236461060)) (node (lf 92919941079177) (lf 116561319460940) (lf 120960372670546) (lf 92919941079177)) (node (lf 44535120453641) (lf 8265069178910537269288) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876165) (lf 9932890132) (lf 1876165) (lf 1876165))) (node (node (lf 10537345173) (lf 3457353) (lf 7674674287159932289060) (lf 10537345173)) (node (lf 12685090995) (lf 95662343831568) (lf 12685090995) (lf 12685090995)) (node (lf 1712209) (lf 138552693194836) (lf 1712209) (lf 1712209)) (node (lf 1958095) (lf 990896933730746424) (lf 1958095) (lf 1958095))) (node (node (lf 33537319477269) (lf 3375481) (lf 936846584397054000) (lf 33537319477269)) (node (lf 12953526455) (lf 117657945423896) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 9298086860234290741312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 7748263089678137262088) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355901063) (lf 8657838145) (lf 114358336749576) (lf 13355901063)) (node (lf 417827) (lf 589859) (lf 134152767569976) (lf 417827)) (node (lf 869299194305118368) (lf 9298086840443081441308) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1827035) (lf 936853734980976648) (lf 1827035) (lf 1827035))) (node (node (lf 11745222791) (lf 3359023) (lf 9002749779680795328532) (lf 11745222791)) (node (lf 102816082649227) (lf 1008922877850550356) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291233317385788735498) (lf 12214403126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 990882084351082532) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268893331) (lf 3162451) (lf 801731996492890150) (lf 10268893331)) (node (lf 12684927125) (lf 116553870278672) (lf 12684927125) (lf 12684927125)) (node (lf 63227757764691) (lf 7896071250339426730030) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679219) (lf 1062957277017636932) (lf 7852679219) (lf 7852679219))) (node (node (lf 121506572230797) (lf 3441023) (lf 936852081955274800) (lf 121506572230797)) (node (lf 106115288604825) (lf 8265006119719660945432) (lf 106115288604825) (lf 106115288604825)) (node (lf 67626072694859) (lf 1117005965339246664) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 9002677715489687502856) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 155653) (lf 16980599027) (lf 7305649318299359805448) (lf 155653)) (node (lf 103914654638221) (lf 1335363) (lf 1098981670956531760) (lf 103914654638221)) (node (lf 33539064487979) (lf 963853888912949272) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 1135023662652096584) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 22541666230281) (lf 3260675) (lf 129751499767816) (lf 22541666230281)) (node (lf 1351717) (lf 1335372) (lf 8707746011679214305340) (lf 1351717)) (node (lf 581699) (lf 9298167905236374257692) (lf 581699) (lf 581699)) (node (lf 12986944728738600452128) (lf 9127583752) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 26939175854089) (lf 3244337) (lf 765693303735009300) (lf 26939175854089)) (node (lf 1053937981793255562) (lf 702645106632753168) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981897982089117834) (lf 119858981978166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040039) (lf 11140849702) (lf 2040039) (lf 2040039))) (node (node (lf 14429642899) (lf 3342675) (lf 936839987327270950) (lf 14429642899)) (node (lf 1098981675520901284) (lf 138546787188752) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 50033618214931) (lf 981880382318772270) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 13289119814) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1335435) (lf 68727329366077) (lf 828737101985349640) (lf 1335435)) (node (lf 778273) (lf 10200834072) (lf 945870276460675120) (lf 778273)) (node (lf 9224227824150620029082) (lf 92369446043676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 963886874261880908) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1138699) (lf 3440913) (lf 7674593209172499939340) (lf 1138699)) (node (lf 88859811120685952419553314) (lf 16643981379) (lf 114362363281476) (lf 88859811120685952419553314)) (node (lf 125358554259650) (lf 783718699239850024) (lf 125358554259650) (lf 125358554259650)) (node (lf 942115) (lf 936825694683004940) (lf 942115) (lf 942115))) (node (node (lf 5570256915) (lf 3440955) (lf 107762072190996) (lf 5570256915)) (node (lf 131403384938639) (lf 1134992876326060048) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 119859653066816) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 103360468844592) (lf 7181262891) (lf 7181262891))) (node (node (lf 101715094462601) (lf 3342685) (lf 115459861659686) (lf 101715094462601)) (node (lf 101717107957911) (lf 1117009263874179088) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 1116992771199696950) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 14966980688) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 9463472261) (lf 1139548161054703836) (lf 7453313342881852227592) (lf 9463472261)) (node (lf 1237135) (lf 107212853313564) (lf 7748515314347014651954) (lf 1237135)) (node (lf 16980091067) (lf 136349911810076) (lf 16980091067) (lf 16980091067)) (node (lf 51132995575837) (lf 9298122896727891165262) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 13624500363) (lf 3440925) (lf 7231970430594467725324) (lf 13624500363)) (node (lf 31338833174565) (lf 963875884313002048) (lf 8117504252211544850506) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 92364077596712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 828743701672427540) (lf 1597603) (lf 1597603))) (node (node (lf 83418980732527781374738436) (lf 3293509) (lf 93469494558756) (lf 83418980732527781374738436)) (node (lf 11289668611578869858322) (lf 12885426192) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858300559) (lf 15033172044) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441399468108) (lf 11946156082) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 10537361555) (lf 3260781) (lf 103365502009386) (lf 10537361555)) (node (lf 66524816023607) (lf 7084306412609045069848) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470319301) (lf 1008911876090298432) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 1098999268176199772) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 2617434119) (lf 2056431) (lf 7748515291257270468616) (lf 2617434119)) (node (lf 10805813401) (lf 13087653934) (lf 7674755362948341383224) (lf 10805813401)) (node (lf 1581121) (lf 963856087936204828) (lf 1581121) (lf 1581121)) (node (lf 1008927827197329564) (lf 666607518017028104) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 85771370446980) (lf 3211559) (lf 114358605185036) (lf 85771370446980)) (node (lf 101716168319113) (lf 123158389325900) (lf 134156257230956) (lf 101716168319113)) (node (lf 1477224663142137864) (lf 11677532206) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16443547845) (lf 765702102982148132) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537312389) (lf 3260747) (lf 9002893903664964468772) (lf 10537312389)) (node (lf 12685041813) (lf 954863182198259728) (lf 12685041813) (lf 12685041813)) (node (lf 44535523123217) (lf 138553095848026) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911023) (lf 945860937725395004) (lf 16040911023) (lf 16040911023))) (node (node (lf 51131384569869) (lf 3539321) (lf 846777889042399280) (lf 51131384569869)) (node (lf 106115288719513) (lf 6715398552731947221016) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 9298167925027583557696) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393785) (lf 6272559592575707807752) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 155659) (lf 16846315739) (lf 747672308155727880) (lf 155659)) (node (lf 121506572181645) (lf 1335312) (lf 13153894448) (lf 121506572181645)) (node (lf 32439015923739) (lf 927825091357147160) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 1008926169741606984) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 79790579942186610048679940) (lf 3326211) (lf 6051198665889813790732) (lf 79790579942186610048679940)) (node (lf 10773348921001831055364) (lf 13826023502) (lf 114361826410556) (lf 10773348921001831055364)) (node (lf 1630403) (lf 105564391079976) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 1098983321566609416) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 44533509398537) (lf 3227955) (lf 936830091722620948) (lf 44533509398537)) (node (lf 26941189349415) (lf 83567984181264) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 105565599039546) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876137) (lf 860290894329774122) (lf 1876137) (lf 1876137))) (node (node (lf 7896026202252887867526) (lf 3424599) (lf 6936777503711955402790) (lf 7896026202252887867526)) (node (lf 1098981675520786580) (lf 123151745384464) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 102158438020455122562727954) (lf 9297996782744185028662) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 1062958370959122502) (lf 16846315731) (lf 16846315731)))) (node (node (node (lf 7158066364012550996100) (lf 114852675792889672658288700) (lf 909801896485978120) (lf 7158066364012550996100)) (node (lf 188431) (lf 819744752580083736) (lf 1098992666072973360) (lf 188431)) (node (lf 35738222026781) (lf 9297915703657241051164) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 1135023662652096588) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 2885804043) (lf 3178773) (lf 828739301008605196) (lf 2885804043)) (node (lf 127005338443943) (lf 95668450951214) (lf 120959433146436) (lf 127005338443943)) (node (lf 1630279) (lf 819747496258879528) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 990896930777956364) (lf 1990885) (lf 1990885))) (node (node (lf 12013707411) (lf 3350935) (lf 8707773011286746021908) (lf 12013707411)) (node (lf 1071961176664227982) (lf 92363808899088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59929625468997) (lf 622664) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 111057050353712) (lf 15906726059) (lf 15906726059))) (node (node (lf 6789122479188201341064) (lf 3440993) (lf 801734195516145706) (lf 6789122479188201341064)) (node (lf 135802102669463) (lf 1008926169741606928) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158341) (lf 9298276005921082507318) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 990907379560972370) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 10000375941) (lf 1139544861982818492) (lf 8707691939896383438856) (lf 10000375941)) (node (lf 8191210140627507527822) (lf 1008913529384468508) (lf 115460666966066) (lf 8191210140627507527822)) (node (lf 139101174472861) (lf 9297942725255005323292) (lf 139101174472861) (lf 139101174472861)) (node (lf 105180088500219139439820828) (lf 9298276019115222040654) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 42333143932939) (lf 3408159) (lf 8707709956493916209164) (lf 42333143932939)) (node (lf 31338833174537) (lf 10939367496) (lf 129755928952906) (lf 31338833174537)) (node (lf 1035945575865442498) (lf 1008898681950765096) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693637) (lf 891817739512496148) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182981046451145187332) (lf 3227975) (lf 882795691481890852) (lf 10182981046451145187332)) (node (lf 12550856883) (lf 14227767312) (lf 12550856883) (lf 12550856883)) (node (lf 113813078204559) (lf 117661569302606) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 891817741928415288) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 3482023) (lf 114360618450986) (lf 12550627467)) (node (lf 35737953443865) (lf 100065759117336) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510330671253) (lf 954868679756578880) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 6272523563778688778248) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9597689991) (lf 1958079) (lf 7453376393276635529224) (lf 9597689991)) (node (lf 15100813465) (lf 13087719478) (lf 114361557975096) (lf 15100813465)) (node (lf 96716463925156082222497824) (lf 1134992876326420508) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1135030266232471708) (lf 860285394489851912) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 3154255887) (lf 3424553) (lf 120955675049996) (lf 3154255887)) (node (lf 828755251310133384) (lf 954876381639639118) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 58829979623499) (lf 117659421818926) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449927719) (lf 891817740586237988) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237015) (lf 3359055) (lf 115459727441956) (lf 1237015)) (node (lf 16443138197) (lf 927847081589604368) (lf 16443138197) (lf 16443138197)) (node (lf 53331750395921) (lf 7084369475098456277038) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958097) (lf 1098983325056270396) (lf 1958097) (lf 1958097))) (node (node (lf 85837127663781805736280076) (lf 3391869) (lf 936849882931986480) (lf 85837127663781805736280076)) (node (lf 136901614297241) (lf 819738700165857304) (lf 136901614297241) (lf 136901614297241)) (node (lf 1108007568553951430) (lf 123151745384520) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1693419988264583224) (lf 7231790284410349322248) (lf 1693419988264583224) (lf 1693419988264583224))))) (node (node (node (node (lf 1204357) (lf 16846119099) (lf 6567806576947399835656) (lf 1204357)) (node (lf 8117288054694580748428) (lf 10939334672) (lf 936857579513495600) (lf 8117288054694580748428)) (node (lf 94905178124557991190806554) (lf 7896134288639582126104) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 120410684874907) (lf 1135030259721961544) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 92919001325703) (lf 3211529) (lf 81373255860236) (lf 92919001325703)) (node (lf 1026913085091496068) (lf 14228676692) (lf 134153036005436) (lf 1026913085091496068)) (node (lf 46734412161093) (lf 116559507521576) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709957996704) (lf 105012756086796) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 82209907429036952849072140) (lf 3359031) (lf 1062930883168043028) (lf 82209907429036952849072140)) (node (lf 61026049810471) (lf 1134990677302771728) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132458688581) (lf 123157785346106) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925227) (lf 936853737262678058) (lf 1925227) (lf 1925227))) (node (node (lf 18143619751945) (lf 3359067) (lf 7305757421183091310630) (lf 18143619751945)) (node (lf 65424767508503) (lf 963883575726948368) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211795902611) (lf 7822284278442500816950) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 945866978798223434) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 139105067245757) (lf 990866690986606600) (lf 2483101701)) (node (lf 1319063) (lf 1116982327987077144) (lf 1098993765584617520) (lf 1319063)) (node (lf 1423172670715281436) (lf 105563585773596) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 68725718605853) (lf 1008926169741606988) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 9597722763) (lf 3326229) (lf 936825693676109836) (lf 9597722763)) (node (lf 127005875364007) (lf 954870335600754742) (lf 9003074065242245660740) (lf 127005875364007)) (node (lf 56630687899719) (lf 9297996775047603634216) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990887) (lf 860277698713649172) (lf 1990887) (lf 1990887))) (node (node (lf 12013756563) (lf 3473729) (lf 129752305074196) (lf 12013756563)) (node (lf 35737416622097) (lf 963862685005709328) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344237589254090412032012) (lf 14630469704) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 1564720) (lf 16846250155) (lf 16846250155))) (node (node (lf 828750302635278472) (lf 3539297) (lf 945849385739485226) (lf 828750302635278472)) (node (lf 7010591510958326464662) (lf 85772107743256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995510293) (lf 981886979388538938) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114389) (lf 1098993770618060882) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13221666949) (lf 1056863) (lf 7674692286165279014920) (lf 13221666949)) (node (lf 4362346525) (lf 11275624488) (lf 7231970454783723536440) (lf 4362346525)) (node (lf 532543) (lf 9150404801462079504412) (lf 532543) (lf 532543)) (node (lf 139103053766869) (lf 9150593986731289870426) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 9887797105876965343236) (lf 3522847) (lf 8117450174931155845132) (lf 9887797105876965343236)) (node (lf 31339370061833) (lf 138549404860488) (lf 129756331606096) (lf 31339370061833)) (node (lf 8486466157489704943750) (lf 963862685006004264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 936853735786283028) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537312403) (lf 3375433) (lf 990882084149395492) (lf 10537312403)) (node (lf 16308986035) (lf 16643981328) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092566125297806) (lf 138552290541646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 12819300408) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944730714125) (lf 3309941) (lf 134151828045866) (lf 15944730714125)) (node (lf 11511056563710617518104) (lf 10201169944) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 990909030104334484) (lf 7896134310629814681664) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130743) (lf 7231754255613330292744) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11208351879) (lf 8658067521) (lf 7674755336560062316552) (lf 11208351879)) (node (lf 303139) (lf 12886237248) (lf 115461069619256) (lf 303139)) (node (lf 96718788228421268019740704) (lf 7896134290838605381660) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 778327) (lf 882810539452432392) (lf 778327) (lf 778327))) (node (node (lf 5301985295) (lf 3260715) (lf 738671705970737172) (lf 5301985295)) (node (lf 10994736881380318601250) (lf 1135020368882270286) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99739700883462732043010058) (lf 138550143057966) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023655) (lf 12819136548) (lf 2023655) (lf 2023655))) (node (node (lf 5838675991) (lf 3490127) (lf 9003074047650059616292) (lf 5838675991)) (node (lf 12416491669) (lf 1008911876090232848) (lf 12416491669) (lf 12416491669)) (node (lf 15034097870) (lf 864786791067549742) (lf 15034097870) (lf 15034097870)) (node (lf 7986913395) (lf 13154902084) (lf 7986913395) (lf 7986913395))) (node (node (lf 103914386186389) (lf 3359103) (lf 1098979471933243440) (lf 103914386186389)) (node (lf 12416524441) (lf 9297996766251510611992) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 963883575726948424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 81372987424776) (lf 16712130745) (lf 16712130745))))) (node (node (node (node (lf 1204359) (lf 68727732084797) (lf 7674611221371986198536) (lf 1204359)) (node (lf 8117414157133615890572) (lf 119857706909712) (lf 13556596784) (lf 8117414157133615890572)) (node (lf 138001260109995) (lf 8043735262827291246616) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 981897974504865868) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 92368171745412) (lf 3260685) (lf 7231862344203410636812) (lf 92368171745412)) (node (lf 30239724199943) (lf 15033720928) (lf 7674755369545411149892) (lf 30239724199943)) (node (lf 97926681115943860034904130) (lf 136350717116456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 846753702135431180) (lf 876647) (lf 876647))) (node (node (lf 3422724115) (lf 3277113) (lf 101165002326036) (lf 3422724115)) (node (lf 91277957943849737030778894) (lf 864776894657298448) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132458688525) (lf 12885524544) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960523) (lf 1062954526829281322) (lf 7449960523) (lf 7449960523))) (node (node (lf 10330428900450345598996) (lf 3539291) (lf 108862791794726) (lf 10330428900450345598996)) (node (lf 93696104730989123407855638) (lf 1135020364117164048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8043744303020015894674) (lf 1116992771199664182) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250681444) (lf 1062960569982378058) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 4630618117) (lf 139104664527069) (lf 7453286321284087955464) (lf 4630618117)) (node (lf 1269911) (lf 878301993364799516) (lf 1062970465587003440) (lf 1269911)) (node (lf 12953559227) (lf 116558702215196) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057741) (lf 1135030259721961548) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 11476787339) (lf 3473689) (lf 6936777489418304241676) (lf 11476787339)) (node (lf 8486322021408760414342) (lf 864793393975787578) (lf 120959567364166) (lf 8486322021408760414342)) (node (lf 47834057990151) (lf 7822284270745919422504) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925315) (lf 105013292957716) (lf 1925315) (lf 1925315))) (node (node (lf 46731190509587) (lf 3178821) (lf 6936723459416915230756) (lf 46731190509587)) (node (lf 1369129474381430800) (lf 1134999473395925008) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 100949364644900102929465358) (lf 13825065036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441399517284) (lf 134153237332016) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3959660571) (lf 3309923) (lf 6936777505910978658346) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 702645109585575960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879316) (lf 927847081589669952) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298276040563618513108) (lf 15838576735) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2617319431) (lf 974959) (lf 8707709954294892953608) (lf 2617319431)) (node (lf 6509830169) (lf 927848736896958504) (lf 107764488110136) (lf 6509830169)) (node (lf 1581247) (lf 8265006121918684200988) (lf 1581247) (lf 1581247)) (node (lf 123709890928797) (lf 1564767) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 85771370446980) (lf 3260709) (lf 7674755338759085572108) (lf 85771370446980)) (node (lf 11342766245) (lf 117660831105100) (lf 129756465823826) (lf 11342766245)) (node (lf 44535120437257) (lf 8265096200508301541416) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876133) (lf 990896931314827284) (lf 1876133) (lf 1876133))) (node (node (lf 117108525703317) (lf 3539273) (lf 101166076067876) (lf 117108525703317)) (node (lf 12416606373) (lf 95662612267024) (lf 12416606373) (lf 12416606373)) (node (lf 44535523156041) (lf 119861129461846) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958063) (lf 1062954527768805432) (lf 1958063) (lf 1958063))) (node (node (lf 33537319477261) (lf 3424633) (lf 945853783786012720) (lf 33537319477261)) (node (lf 12416639145) (lf 119856968712216) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653250196) (lf 8043735284817523802176) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781943) (lf 76974940848136) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 115457848393736) (lf 13356032135)) (node (lf 1351843) (lf 1335368) (lf 8707854095871248138296) (lf 1351843)) (node (lf 106115624304800) (lf 8265096193911231774748) (lf 106115624304800) (lf 106115624304800)) (node (lf 1827031) (lf 945860934235734024) (lf 1827031) (lf 1827031))) (node (node (lf 13892706439) (lf 3457327) (lf 747678905225494548) (lf 13892706439)) (node (lf 129205167055019) (lf 1135023667417153620) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 12214435894) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 1062939679261450276) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893319) (lf 3195219) (lf 828753594659766310) (lf 10268893319)) (node (lf 16443220133) (lf 117653516124176) (lf 16443220133) (lf 16443220133)) (node (lf 47834460741651) (lf 8265006131814288850990) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986896947) (lf 1062957271447494724) (lf 7986896947) (lf 7986896947))) (node (node (lf 121508719730843) (lf 3473791) (lf 945859281344233520) (lf 121508719730843)) (node (lf 136902151184553) (lf 9298023787849274884120) (lf 136902151184553) (lf 136902151184553)) (node (lf 50033349713947) (lf 1135020364117164104) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 6272631650169745866760) (lf 8389615707) (lf 8389615707)))))) (node (node (node (node (node (lf 286725) (lf 16980599019) (lf 7453223270889304653832) (lf 286725)) (node (lf 121506840682637) (lf 89620398407696) (lf 909834881834975280) (lf 121506840682637)) (node (lf 33539064487963) (lf 981868287690866712) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825607806998102042) (lf 981902372551442504) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 40133852274697) (lf 3285391) (lf 134149546344456) (lf 40133852274697)) (node (lf 1315073083908046852) (lf 622659) (lf 7674737350748855124028) (lf 1315073083908046852)) (node (lf 614467) (lf 95668786282536) (lf 614467) (lf 614467)) (node (lf 12987084341976450695200) (lf 990896930509520904) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 26939175837705) (lf 3326257) (lf 801722100888240148) (lf 26939175837705)) (node (lf 1053944578863022218) (lf 10200743952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053955576127045770) (lf 123157516910646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1892521) (lf 105014769352746) (lf 1892521) (lf 1892521))) (node (node (lf 12282159239) (lf 3391829) (lf 945847186716229670) (lf 12282159239)) (node (lf 1098981675520901268) (lf 113254932774928) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 102158438020456222141603906) (lf 1008901980485648430) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 13288333382) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597579) (lf 68727329235005) (lf 846751500763267080) (lf 1597579)) (node (lf 221207) (lf 10939990040) (lf 13959299120) (lf 221207)) (node (lf 9224227824150619963546) (lf 6862945485923151052828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817037) (lf 981901273039798348) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 1006739467) (lf 3457297) (lf 91268860657676) (lf 1006739467)) (node (lf 88859811084653856798556166) (lf 16644595832) (lf 8117504248913009967172) (lf 88859811084653856798556166)) (node (lf 116561454579844) (lf 7822203205952626606120) (lf 116561454579844) (lf 116561454579844)) (node (lf 106994141370981130044981282) (lf 945860934504169484) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5570453523) (lf 3506491) (lf 8707745989688981749780) (lf 5570453523)) (node (lf 855780147877691534) (lf 11274616848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59929625501773) (lf 123158187999296) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040960235) (lf 107764957872176) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520954912905) (lf 3318163) (lf 120957419880486) (lf 88520954912905)) (node (lf 135802102669491) (lf 1135023662652096528) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995625029) (lf 9150512902146787754038) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 990906273606893648) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000343173) (lf 1139548161054703804) (lf 7674674271766769500168) (lf 10000343173)) (node (lf 1564823) (lf 927831143905607708) (lf 107764085456946) (lf 1564823)) (node (lf 139100906021021) (lf 138548935098396) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556701) (lf 8265123242996786741326) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1155085) (lf 3490077) (lf 7305757406889440149516) (lf 1155085)) (node (lf 22542605918217) (lf 1008911880586788928) (lf 8707800062571324244042) (lf 22542605918217)) (node (lf 98531217821735768159698950) (lf 927833887450136616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 860290892853379092) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10182981046451145187346) (lf 3342661) (lf 801730896981262372) (lf 10182981046451145187346)) (node (lf 11289920815357227327522) (lf 589840) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405666967751) (lf 16643981388) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484331) (lf 990896933328093234) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537361547) (lf 3309933) (lf 7674728333653995716650) (lf 10537361547)) (node (lf 31339772715033) (lf 756688305382555672) (lf 31339772715033) (lf 31339772715033)) (node (lf 117112149942421) (lf 1116998268757803072) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 1099008064269221996) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4764917767) (lf 2056383) (lf 107761266884616) (lf 4764917767)) (node (lf 12953329821) (lf 12214255651) (lf 111063023042616) (lf 12953329821)) (node (lf 35738222010417) (lf 981870486714122268) (lf 35738222010417) (lf 35738222010417)) (node (lf 9298167940976811344028) (lf 860277697908342792) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 10470137988) (lf 3227943) (lf 8117504218126684389388) (lf 10470137988)) (node (lf 12416524453) (lf 136352529055820) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 11677564974) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 105014366699556) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670533) (lf 3293515) (lf 108862657576996) (lf 117108525670533)) (node (lf 16443220147) (lf 981884780365135888) (lf 16443220147) (lf 16443220147)) (node (lf 53331750412305) (lf 136354475212896) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 12819333180) (lf 16040714415) (lf 16040714415))) (node (node (lf 85835946946058649289785356) (lf 3187075) (lf 882806686598234160) (lf 85835946946058649289785356)) (node (lf 136902151184567) (lf 7084333434206809341976) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 113254932774984) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122617) (lf 666607514862911496) (lf 70926621122617) (lf 70926621122617))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16846315707) (lf 7674593206973476683784) (lf 77978150488493595035746308)) (node (lf 121508719730837) (lf 548880) (lf 990899676335603760) (lf 121508719730837)) (node (lf 67623924949035) (lf 981868287690899480) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139083) (lf 1117012562409111624) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 666609713886167052) (lf 79791760605864921497911300)) (node (lf 1315106069256880132) (lf 14227767331) (lf 115461338054716) (lf 1315106069256880132)) (node (lf 1663171) (lf 11274879016) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 860268902083624972) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 82208726765350394861289480) (lf 3277107) (lf 945837291111579668) (lf 82208726765350394861289480)) (node (lf 26941189316623) (lf 954846689523597328) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140427) (lf 12482838586) (lf 51132727140427) (lf 51132727140427)) (node (lf 16711983273) (lf 882810541734133802) (lf 16711983273) (lf 16711983273))) (node (node (lf 1253401) (lf 3473751) (lf 6936804525309719674918) (lf 1253401)) (node (lf 1499191) (lf 136347495530512) (lf 1499191) (lf 1499191)) (node (lf 102158438020456222074355730) (lf 864791188845625398) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 1098987173548294214) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1089541) (lf 114852675792889672121417788) (lf 936823494652854280) (lf 1089541)) (node (lf 778263) (lf 864780748853870616) (lf 14093533232) (lf 778263)) (node (lf 68723839311931) (lf 95667980976156) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 981902372551442508) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 5033287691) (lf 3227925) (lf 846753699786522636) (lf 5033287691)) (node (lf 100616656707719) (lf 1008901984982138926) (lf 129755526299716) (lf 100616656707719)) (node (lf 47834058006599) (lf 9297978760649094119464) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 1062954524816015372) (lf 1876163) (lf 1876163))) (node (node (lf 14161191059) (lf 3375425) (lf 114359142055956) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 92364077334544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132458639373) (lf 13825065032) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 114362027737136) (lf 16040943819) (lf 16040943819))) (node (node (lf 720660063086346376) (lf 3473761) (lf 828755793683021866) (lf 720660063086346376)) (node (lf 135801968418983) (lf 1117012562409111568) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 864793387868880954) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 990907373118521426) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 11074117765) (lf 1056891) (lf 7231970428395444469768) (lf 11074117765)) (node (lf 1318945) (lf 1134996726765027356) (lf 120958225186866) (lf 1318945)) (node (lf 16980091037) (lf 6863008536317934354460) (lf 16980091037) (lf 16980091037)) (node (lf 123709890978005) (lf 9150566961834990714964) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 15944059559941) (lf 3440927) (lf 7453367388276404027404) (lf 15944059559941)) (node (lf 31339370061861) (lf 13086851144) (lf 134153975529546) (lf 31339370061861)) (node (lf 963883583311200390) (lf 1134999473396187176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693605) (lf 891794096455729172) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657363) (lf 3260743) (lf 936838887815643172) (lf 86321931657363)) (node (lf 12282388627) (lf 14362001424) (lf 12282388627) (lf 12282388627)) (node (lf 131405532684431) (lf 119860592590926) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449960495) (lf 909832140437930040) (lf 7449960495) (lf 7449960495))) (node (node (lf 14698373275) (lf 3178869) (lf 115460130095146) (lf 14698373275)) (node (lf 66524816023593) (lf 102264782405656) (lf 66524816023593) (lf 66524816023593)) (node (lf 134705007206549) (lf 981890277923455040) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 630578717843881992) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10134560903) (lf 1126035162746568894) (lf 7674737322161552801800) (lf 10134560903)) (node (lf 15101075617) (lf 12483584058) (lf 8117504242315940200504) (lf 15101075617)) (node (lf 96718788228421268288241712) (lf 954848888547278876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826911) (lf 846751500964691976) (lf 1826911) (lf 1826911))) (node (node (lf 5301739535) (lf 3162411) (lf 129751768203276) (lf 5301739535)) (node (lf 1400875) (lf 963883580894396494) (lf 1400875) (lf 1400875)) (node (lf 50032947060747) (lf 119858445107246) (lf 50032947060747) (lf 50032947060747)) (node (lf 7986798631) (lf 909817291058266148) (lf 7986798631) (lf 7986798631))) (node (node (lf 1677910035) (lf 3408207) (lf 120957285662756) (lf 1677910035)) (node (lf 12685090981) (lf 954868679756480528) (lf 12685090981) (lf 12685090981)) (node (lf 53331750363153) (lf 819750794793762862) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941713) (lf 909834883244310596) (lf 1941713) (lf 1941713))) (node (node (lf 85837127663780156267462668) (lf 3416479) (lf 945857082320945200) (lf 85837127663780156267462668)) (node (lf 12953526441) (lf 9297978751853001097240) (lf 12953526441) (lf 12953526441)) (node (lf 999917328870719638) (lf 136347495530568) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1693423836756623416) (lf 7305577260705321746440) (lf 1693423836756623416) (lf 1693423836756623416))))) (node (node (node (node (lf 1335429) (lf 9298289549712696230074) (lf 6936741458422261956616) (lf 1335429)) (node (lf 8117414157133615939732) (lf 116559171977232) (lf 13288128560) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 8043708241229526974488) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407790235) (lf 1135043453861691464) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 92919001325701) (lf 3293449) (lf 8707529812508821061644) (lf 92919001325701)) (node (lf 1368103) (lf 14362632278) (lf 8707854098070271393852) (lf 1368103)) (node (lf 42336097181701) (lf 117659019165736) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 860285394758287372) (lf 843877) (lf 843877))) (node (node (lf 82209907429036952849072136) (lf 3424567) (lf 1098959680723877908) (lf 82209907429036952849072136)) (node (lf 61026049810447) (lf 756690501989793808) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710789) (lf 136351925076026) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 945860936517435434) (lf 7449976939) (lf 7449976939))) (node (node (lf 31338296188949) (lf 3391835) (lf 7453331373773036159014) (lf 31338296188949)) (node (lf 30239992635415) (lf 981897974504865808) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605361361107) (lf 7896071254737473241142) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867109) (lf 13557555274) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 4630585349) (lf 139105067180253) (lf 1062924286098276360) (lf 4630585349)) (node (lf 1319055) (lf 878294296783290396) (lf 14764703792) (lf 1319055)) (node (lf 1423205656265465914) (lf 10469572636) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 53332555767885) (lf 1117012562409111628) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 10403029131) (lf 3375385) (lf 9395634188) (lf 10403029131)) (node (lf 6715398561535624495238) (lf 963877534855512118) (lf 111063962566726) (lf 6715398561535624495238)) (node (lf 47833655336967) (lf 864783492264230952) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892547) (lf 738671709124853780) (lf 1892547) (lf 1892547))) (node (node (lf 14161240211) (lf 3506497) (lf 134150351650836) (lf 14161240211)) (node (lf 35737416572945) (lf 981877083783626768) (lf 35737416572945) (lf 35737416572945)) (node (lf 1695823) (lf 15033172040) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 778288) (lf 15772246187) (lf 15772246187))) (node (node (lf 828750302635262088) (lf 3162467) (lf 11408900138) (lf 828750302635262088)) (node (lf 9076653869361651925158) (lf 6715317487938654404632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045589) (lf 1135009369000837178) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 14765514844) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221798021) (lf 1007735) (lf 7748479262460251439112) (lf 13221798021)) (node (lf 6509830173) (lf 11274838056) (lf 7674692312553558081592) (lf 6509830173)) (node (lf 516155) (lf 9297978754052024352796) (lf 516155) (lf 516155)) (node (lf 121510733455517) (lf 9298167939321234718810) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 9887797112474236461066) (lf 3178789) (lf 8707745985290935238668) (lf 9887797112474236461066)) (node (lf 10920724719606218145800) (lf 113260637044812) (lf 134154378182736) (lf 10920724719606218145800)) (node (lf 44535120453701) (lf 1008898681950797864) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 945837291984273428) (lf 1941733) (lf 1941733))) (node (node (lf 117108525670547) (lf 3408201) (lf 1062939679261065252) (lf 117108525670547)) (node (lf 133603213631667) (lf 16912449552) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 123159530176596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958123) (lf 12348809272) (lf 1958123) (lf 1958123))) (node (node (lf 33537051025429) (lf 3342709) (lf 828760191729549360) (lf 33537051025429)) (node (lf 11511308769138242404392) (lf 113259898847256) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1098999269653364884) (lf 8043708263219759530048) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880279) (lf 7453115184498247565320) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355835527) (lf 8658034785) (lf 111059801817096) (lf 13355835527)) (node (lf 319523) (lf 12885450816) (lf 120958627840056) (lf 319523)) (node (lf 869299194305118368) (lf 8043708243428550230044) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 778319) (lf 891817738707189768) (lf 778319) (lf 778319))) (node (node (lf 11745222795) (lf 3309867) (lf 7231862348601457147924) (lf 11745222795)) (node (lf 10994736874783047434250) (lf 981901280086278228) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99740291179273090748661770) (lf 102266795671606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892551) (lf 11006631972) (lf 1892551) (lf 1892551))) (node (node (lf 5838659591) (lf 3539279) (lf 765703199339659302) (lf 5838659591)) (node (lf 16443187365) (lf 5100863504) (lf 16443187365) (lf 16443187365)) (node (lf 1728595) (lf 7600923345159537033262) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 13154115652) (lf 8255348851) (lf 8255348851))) (node (node (lf 121506572230805) (lf 3383707) (lf 882808885621522480) (lf 121506572230805)) (node (lf 16711622825) (lf 864774696171208728) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 981897974504865864) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 8117233999950018412552) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 1335431) (lf 70926889558125) (lf 93467615510536) (lf 1335431)) (node (lf 270363) (lf 123156241842192) (lf 990902974870536240) (lf 270363)) (node (lf 138001260044443) (lf 8265123213309972791320) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029609626) (lf 1008919572671742028) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 756688309476966532) (lf 3293453) (lf 90169349013516) (lf 756688309476966532)) (node (lf 56628540203047) (lf 15033983072) (lf 111063828348996) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 138549740404776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 882810539720867852) (lf 942183) (lf 942183))) (node (node (lf 5570207763) (lf 3326265) (lf 103364025614356) (lf 5570207763)) (node (lf 96218744414351) (lf 85766739034128) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 113262583201856) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 1098983323848310826) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330428900450345598984) (lf 3178845) (lf 8707755006783841157158) (lf 10330428900450345598984)) (node (lf 93696104730989123407757334) (lf 963886874261880848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929188018558074372242) (lf 954863182198439990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724918087124272316500) (lf 945870283775557712) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 2483200005) (lf 139104664527037) (lf 97865662087176) (lf 2483200005)) (node (lf 1269903) (lf 864780749122306076) (lf 1098999263142838320) (lf 1269903)) (node (lf 106115557187741) (lf 117658213859356) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555702301) (lf 7896161339924160348238) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 13624270987) (lf 3490073) (lf 7231952416195958210572) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 107214866579514) (lf 129755660517446) (lf 8486322024707295297670)) (node (lf 56630687883271) (lf 7896071247040891846696) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925283) (lf 81370236190740) (lf 1925283) (lf 1925283))) (node (node (lf 46731190542357) (lf 3195205) (lf 7674593222366639472676) (lf 46731190542357)) (node (lf 1369129474381381648) (lf 11677319184) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 100949364644900102929432590) (lf 14227767372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639370194860933196) (lf 860288695843356722) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 6107144219) (lf 3342691) (lf 6936804527508742930474) (lf 6107144219)) (node (lf 1515577) (lf 9150287705672744402968) (lf 1515577) (lf 1515577)) (node (lf 121510330785989) (lf 954868679756546112) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 16376127604) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764803079) (lf 974943) (lf 9002857859474782650376) (lf 4764803079)) (node (lf 4362346513) (lf 963877533915988008) (lf 8117450199120411656248) (lf 4362346513)) (node (lf 1564859) (lf 85767007830044) (lf 1564859) (lf 1564859)) (node (lf 139103322218653) (lf 134153237332063) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 85771370446980) (lf 3309861) (lf 111060070252556) (lf 85771370446980)) (node (lf 101716168335497) (lf 119857706909772) (lf 134154512400466) (lf 101716168335497)) (node (lf 1477224663142154308) (lf 100067235512366) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16443613413) (lf 990873288258060308) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268876933) (lf 3162443) (lf 103365099356196) (lf 10268876933)) (node (lf 12416606357) (lf 954858784151683088) (lf 12416606357) (lf 12416606357)) (node (lf 53331750412365) (lf 123159664394326) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 1098983324787834936) (lf 16040943823) (lf 16040943823))) (node (node (lf 33537050976269) (lf 3449251) (lf 11945787440) (lf 33537050976269)) (node (lf 12416639129) (lf 123155503644696) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 9150539929242110165056) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 8117197971152999383048) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1122313) (lf 3187075) (lf 8707809033486695284744) (lf 1122313)) (node (lf 1368227) (lf 589891) (lf 7305793462074738245692) (lf 1368227)) (node (lf 106115624272032) (lf 9150539909450900865052) (lf 106115624272032) (lf 106115624272032)) (node (lf 1827023) (lf 945830694914506760) (lf 1827023) (lf 1827023))) (node (node (lf 13892968591) (lf 3506479) (lf 6567788569145960087572) (lf 13892968591)) (node (lf 129205167022219) (lf 1135024766928781398) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410416439435) (lf 113261912113206) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781959) (lf 1098983323445657636) (lf 16577781959) (lf 16577781959))) (node (node (lf 12282175639) (lf 3227987) (lf 846767993437683750) (lf 12282175639)) (node (lf 16443220117) (lf 119852807815184) (lf 16443220117) (lf 16443220117)) (node (lf 63228026200147) (lf 9150449847353957941294) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 1098986074036666436) (lf 7718199347) (lf 7718199347))) (node (node (lf 88521223348365) (lf 3506559) (lf 12616958000) (lf 88521223348365)) (node (lf 136902151184537) (lf 83567984574488) (lf 136902151184537) (lf 136902151184537)) (node (lf 67626072629275) (lf 963886874261880904) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 738665108900970504) (lf 8389615675) (lf 8389615675)))))))
set_option maxRecDepth 524288 in
private def p38653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x510e4318844a883120c020814927da12822cfc7910b3d50fe248848b0bb150f633e92f928461f6c2f9543ba426445c2d79234a87309b40d8459f8272167aa1bcc0b010a2e0aa1ac67110f61a1c9d48472a867123c39b86c6a8631adc01082bc884b117c212542f846608f40d6542d84da1a4247cc92d11f150ae02b84aa9b7336e4132823d042d50a609785a0a84f5084a115425a2da169c8b0542380e20af2a10c7010dfa21ba1a4c27b0691507e2d790669b7309940d64c7f98fe36e42168ddea83b1244097859ea837202c21254198922167aa0bc6e301cd225e4d38896a82b09fc37c82b888f71174135844b08f5504e076831a884f117c213541188be202c213540f8e6e0314183432d88c60cb2a06c45d04ce11daa05c27901520bcaa04c329280f1d943b086c6a80b09e405482f8a807430c0cc9094a8035004a0190d50a2e43caa01d4012806145486b54038a36500687190e10a5a433a950c5290a4a144c95053ffa7fe409408490aca7ff042c0868fd0a7fb06042f848f7890e1c9447b93f4a7f7147428c92b2a7f300f49f953f7846608f40d753f584f202cc17c53f38d9a128a4a2c9a712894fc6119823d03694fbe08f803f0b624d244c0d33f029122ce4d388b2851b1b4c13a898112f6272c4f388dd139e0a341e9879ea7db251c45ac92d11694fae02b80e6a5f31c0c97c53e98dae1be414a53e788ba09bc23d53e584de11f29f1c44d08f94f8643a8470a7bf120c29186cd093d4f7636588250e854f6e367871b04f202a49ba82f727b34c6446b53d7921222b295ac29510dd45963fa886ea2c702cc17b490993ce242234ac67904de1a520dbc1b70da61b3c95a41b7a2c61b2c8b241b3836608d40db53d582c6177249fc1390b450e7622c839c912b225449f53d38dba039a9d2c45527494f4601b849ea79f0e8c97c53cda54a14b496953cba54a14c487253c98dba4f1e02780e6a78b02ec28248fb93ee23ea9e1c6710d1207a49e0c9ab118727bc46153bf830206d214ac807100a1b1a073c27d0529038e071801301cd0aee13f82baa76b02ec28352f984fe4be2963d22b0a2e486a954c45d07ce11fa874d0e925524ed494e50e9a58e146428b90e8a58f4b1c29890dca77b1ccc2838503004a203436353bb88ba11fa9dcc22902294ede0df8604a76b147c28b90d08aab19fc07f8554a76702ec28453b1901a165c30e53af8e661b1a9d6d3ad255214bc87453ad8a5a14cc86852d9a1ce4b6429892a6a75719c413193a50d124ea649b89b1936626c29d3c45907824e961318474a7470134094802ca743200c0e18410a73f117c409939d8eae21ba9cdc6790cba1a42254c67b08be2054437421d80aa12a210dc21b046608729bcc6a726f21d0a9ccc5b9023a052a262c6f100d213129cbc28b011e4e5646c889593d222529c9c75d0ee14e4602280dea71f074c335538d83a617dc40c866aa717013410680e6a71309d446b828ca70f202c4375385842203929c1c9c311b54e064c489f7116d4dfe10680dea6fb208c29987429107220c4a0537b8e7e1a9c9bcc9c113ce26da9bbc8230b6e1e829bac27500760a3a9b9c1d302954dc638d873ea6df09940d8536d81ba07cc0ff824ca6d700440705369893e1d0c9b3c941138727644e1536583f203729b1c20501b94d8641287a0a6bf013406f4887910e274c3d0535d8fbe062c1dc5355816e4d529adc275051d257e4af89e712794d66824810723e14d5e013801309514d5600d8013016a4d4e04d9351834e068c126534f8da201042dc84a2a69b1da4437534b8b62047c0a553498da60a3a9a3c7df031617c29a2c25704621a1c46589f713514d0e2448779023e16329a0c14b267f2374458c9cb11614cf646d88839106270c39f533b8fe621ba99cc05109514cde0ba87c5266b067c999c7ef266322fc4d989e2a65f1d6c3b8532d846e08d4196886907754cae3ae832ca65311640b987c7073e4c9e3f79325922a27dc4ed532390121872051c0b901b90286051801101414c8633c86948257123c09547458df20b841d4807905791d063a286990e814c7e38c851b0e8504ae39b80c50a0d04a60958129049915563b38554a63b118c195531b8cfe1d9c2ac530d82fe0f7c0d649518cfe15524a5c9a712a123be98688ee9293279c4af487f90fe2522003c007000a252a2e8c48b0ba14c664f388ee92c322044b05317800e000c38d82f6a62b146c907491f83020932447c88f123d4c4e4438980a6231b6c4b3494b880a1dec1a5490f910e243a440c8811295239647289e9121523de27b888b11ed4c3e3a1895f261b279c4e0530b93d223924b3c48b0951174637285d109550c9e23183269117222c4b3530991ca27a447848e393ce238a983c90d11e727644795305935e229e4e688a6a60706140c4802ca603061c0c1802c82f705f40bd802c88fb117423e52ff9012072c30e52fd81da0cd408b52fb8dae1dc297cc07d057910fe21f826708f911ce22a8472a5ef49742d39274a5eb08d411e8218a5e70994978c17f036949a697892690a624962978c51f0a324982145c27505152b86570857915b92e662b4856b0aba2e62977c07500f20932976c05109554bae97592ed006200d484652eda5d63f8c01d8fc8a5d700cc01c803f1f954ba697490ef0a5e4b82974c5310a5a43b2973c26308e1) (ReplayFast.packedGroup 6 0xcaa9e8c27f29194f0e13f943ca77b1f14a2c53b788c650229d6c27f284d4eae12b93c28d0f21dc34353778d964dda9d3c6d326c14df6365937ca73311549d5532987964ca296cd3ad25b14d8e33c9464a69319cca27532d8a3e4fea97ec53127f14b9e403939c91ef02cc47b516388b6504a500c27f27d127fe22a93e093fb09d49f749fb89064fca4fcc48327a127de392916293df19cc9db49ed84724cb24f4c03f2691279e369935a93bf21ec9d349d9808a4d8a4e6c48f277926ce0209398934f011404e434584f60d12143c275050d11d622a847485eb09e417a42f984f20be217bc27905ed13ee24384fa9337097c97e46898ce21a221cfc459073d0aa613b82a8854b09dc15242a784ee0a9a18dc45b06350c6622d831889ef121c27b43a188b20e821cdc45907350c7622d831c851309d414442f384f20bca1a5c27b06950d1e13d834692771154973447188aa11c2237c45508dd11b622a846c893f120c24f449d89061272251c4830945162e244858a8983121426044c3890a130a263c485098d161e24485868b1f12242c7458989121622302c6730c0914f633b853c8c0319cc30048cb9276232a49cc93b1271246e49d891a920324ec48048ab927622aa118c9b30461231e4d988c692eb26cc4ba492d9366266a454c9b3115122fe4d988be801f24b40074907925a241a470c92d11c1228649688a0922724b44894889934e222244fc9a7113d260e4d38982911b27344464973939a25ca4adc9cd12b523f64e688fc931b277c4c6495993be25624e9c9ef13d9265e4f78996930f27bc4c3492393de248a4dcc9f7137122464fb8890932b27dc4ca498993ee26224b6c9f712d924864fb8920922b27dc48a49cb9396274a4d1c9cb134524ae4e5892a923b272c48e49a193b226824bcc9d912f1258e4ec8962920b2764482489b93b2226a481c9e9120523564f388d490fb279c43e497b93ce25ea430c9fd10c127d65008860937f27e443049bd93fe21824ddc9fb10c126e64fa88608d4f26ec35349b793721a9a46ac9b70d4d234e4df86a691a326f4353423191a608c2467c8d10461232e46a82309127233c1184891919608c2035c89100d52236449806a801f223400748899112003a442c885001d21f643e800e851f09d4365828ea93701542e684aa882b115c20a441188ae1042209c4570825181e33986068c0719cc30145e18cea17822f1c6750bc514ee33b853a8a7f19dc29f44f5890e13d227cc48709f113ce24384f28b1b12242c654998ce21a1a341c6710d051a163388684a8eb122ca3a546784c6519aa2ec2dd28b9513622f944ca64719ec991447f84de11faa16c6792859508e13f9422a5db122c976542b891650aa9fec67d27f950ce1409432a837117ca0d5429892250a223dc3f108f54f3e38193cea74b21ec9d253f58e4a4fd29e2c48f278924fe3c8893ea767123c9d9534f89064d3a9bac6cf26e9525e134939aa743115c9d053b5891e4ed2262c48509890876245821ca673122c99c53b18cf64ec2995c46326554bfe32c92fe8653118c194432f88c60cba2acc67f0ab10c061408300860b0a04182430385020c0aa4ac48f25d9186633d8618894f122c25344ab891612aa252c48b0949142e247850a8a0b123c2824503891e140a2a9c67f0aa5154633f85508aaf19fc2ab43b788c20eda1ddc46107750ef623083bc8b3712442cd442988be10a2211c45f0845108622f8420857b09fc15e42b984fe0ae215fc27f057d0c1e14083068b4712442d1459d8922167215bc27f056d134e24684d28beb19f42fa45f38cfa17ca2f8c67d0be10ed623083b4877311841dc443f88be10fa1acc28306b10c26140830889ab123426a44d1891a1342266c48d0999133e24684ce8a0f123c2834509891e14222d0c4910b4117b633e85ec8bdf19f42f7447988ba11e223bc45d08ed1a4633c86908c4319ec310461d8cf6187230dc67b0c35187e33d861e8d1f19e434746938cf21a4aa18c3ed28d14f1e37193c6a81f0a04a0746c58d8a50c29f1c26727c54d1e33e9346a6bb11849ae549380a24c423a2c27f0e89174602a85d0a9230674a47c9ad1177277c45d432b856e0af437e832aa91b1be415e48cd919a08c2a45c041094152260a593ed094123b64ef88eca87b0604a1e81aea90f24644c8c9b31321245e4ef8916a90b01d412654838f3e5206250947f928a2752a3ec11d288151ee133847ca8f309ac23e547791662752a3ac6e1095551ce3a387490d8d0c964378325049951c6141880b100a0d62a37c0fb01ee00b2250c483094151b600c86af01cd51ae35b8021057551a623087d502fe0ee2a33c67110f61a1aa32c65b0d21518e889920103be42e2a30d4610b6216b48925461a26216e4955545f90121964424459f8922167a880d19b0b724402a2ec27d0df24f4c00882bca8b7095421681bd03d5516643b8675289e15e44ca899713ee27bc4d4898b0d0e08842f054578dae1c4aa2ac8770c763f7c12b9453936a51460f588c992762322a1ac2632869513e0e188030af2180aa26c80b08451a2e338868aa8971be438954498eb21d5c363544788c205fc1da54458ce221dc3438ff78fd23fae4d689dd93be27727efc67104ae18ec3434fc99fd63f7c0f181e51f913f7e7fb81df1fbd3fae7f58fd303c2416a9f5c6e927d5)) (q (ReplayFast.packedGroup 6 0x12acac58055035958ce3c29428ac634c14b00562f87f2058c0d8562d88c2118cb15c071056d58a62b99320ac4f115c3ff89b8ac4b0a0413f83288f171e3c3c556238ffe20bab10c03f050d587e068825303d958763e287e8ac3708f4310555581ea5552b0cc5312249585e0c081aeac2b1f140ba85e2ab77098407795bb0d15263e077898f131225cc4d4853f10a65802b09c26b08ed584601a82d30da60244b07d39505151ebe3d787f8a93b21cca4e560da9aa11d20ddc0cd037607b2b05c1bd0ffe1042b04c26f0d25581e3ee83bcac0b21cc3148688ac0721ecb00c2610ade1a2aaffc7cd02f20e7aafec1750f8a1782afdc8e111a557e61a08795071557de1f993ba92371a2c996891b136957d6980802d069e0ee2aefd3030be54e8e05c8281274550061e595dea65b0f2c0b987c7073d4ba6a00932d25d24a7aae5c9db037a10c43ff95caabe7078c0f290949acb57cc6b2862b188d57ce3148641188157c60c585f4abdf09740cf55ed8f8a1faa681c17302ea340aaefc1732bbd57ae0e28212abd304dc099824cabcf4b348778519255d579697492acabc754040bf83650361578631e863f0c6e3202aefc8772a3b0974a8e55dd8392110c10955db84d21974349447f88c20f8c23f55d988be072412655d78392109aaeac80f10264bec363556b810e55aaae9c15d035d5746155832eab9f1d9c07f8556ab5305e4ad455cd817250463968304888f111ca0854d184c65342ae5c92108252de62af856d0ad22de29dcc2531152231c9dc55c981de094c2b3953b260a04520b0c0fb05660cb20a9c15302c200b2467c8cf022954561309515022d571e2c885f0ab8b19c40ba94590d1556b63b395acab8709141de55c1810e067aadfc735060d246645f8918ab7b011c04d55bb8a7a56e64b989aeab6f05d411855b58c720974a4e55b3831617caa4ed499293a20b2ad8d46f065956be248848f0c3556b607f832cab57072410b55a98f9a0e72ad3c555281e52b2a41d483036a06cc0b0817aa907025404b817b290600b2ad2d59f033d548ea918970ab47187c11f8950ab430f8c9dd559f9176224aacec8c91059566e22b8921112210440b683410771565e1558329064e21a4acb559985560cb4acbc245077556562c89346a95b03fca56559384d21a4aa3ac05128e9554e22f9552ab23011ca1e802cab1f4a5488f85b9250556360d48047287a0262ac5c04b094d562637f84d2917315dc2ec41a184a204fc0d088b903d1559612b813f2aca3f7aac3c1cb0ca60862a67c263299d56160e78424a58f4b1c9045583931a26b2ac0c997135555fe23981ed2afb231c49b557b81de0452abcd517094155de3ab8304aaeb26244d4868aaae71b74389557182e205bc1a4890f110954d60de9534aadf07140e3802caadb06042f95535886254d2ab5c173033d233e45388ceaad3265c4b7541183925042ab3c68b2acb523c0d0556390c6212aab0c8a11391557e405884aaabb42e485885152165556e28c9210aab31f5c437555789d255563aa853caaa7203c212878b8f1621baaa8c93713621a2aaa7d54f0a5e1474903554fa41e146490f554d9026109aaa5c8090ca2212aaa4c87d2a8f235c9ad5545886621d4239554392b2138aaa0c2532a7654fe21887caaa7b03b419a8114aa7719044398688aa7321942135537837a54d63ff8412aa671cb4181491f8cfa247aa98c8752a5f11cc417952d93a624c2a95c92d0c0554a64ad89aeaa4f05640a7802caa4b25d44de5523931a178aa90c59127f9547e13080872a3b1a2ca47819eaa3701442535519864e0cb43b08306aa2f23844a35515a60a1a2aa89c245035954463288690aa1f200c2748604a97b11c4a5e819eaa1b4c041dd550b81ea14faa84c55b0d1d541e40a862087f709ac1fd93baaa0b188430f85910cd9540e25787cd27c305e42f147cb8ffe06f422b864110e6095c33889a91356248446189d3082610440f581ed105e20b49f080a90e361dec08e80d10e7e270498c890911aa0bdc1a487cb0ea626e2a80c17f077153fe19a80ed08e6535408a48cd91862332464c8c913e553f6163810ea9f7070c30254f9846e09140d754f782fe0eeaa7ac07105754ee69dc81eca9e71be415d54f18dc21292a77c175033d53b6134865f0d2553ae1349320a9d3072c30f54e78b221862a72c089022d538e38184d2a9c306fc31a87fd0c09537e36794dda6ea536e9c18742a9b304fc0f554d790d217caa6ac8a9126d534e32f94baa9a321ec23954cf90f611cca66d3a90d11532e0bf81b0a993229c08b54c7808a531605d80e4a987148c85853c183da4f0434454c190fa24f245cc8c3117152fe1e6833708d952f645f8936a97709a434854b9895e138aa5bd43d013952d60df87fd0af2180aa59c8ab133952c64b688a2a95f1d7498e54ad8ece4c72a55c755063552a637c9422a8775184a1d54a78db61292a52d3131285528e3fe8602a943274c4df549f848a06d2a4ec9d31355523622e847e91f323e4469548382a606c2a32c0ed022d516644889a8a89f099c9dd543d80da01bc126542791122342a09c26b2775502611889bca7f7006c04c53f98da2520a4f7c7fd13dd4fce0778116a7df21cc3209498a7d31d7419453e1905a1b2c417432588c60c929b6c04d26d94d163389344a6d3120c9b4432b84fe) (q (ReplayFast.packedGroup 6 0x36540de85db0c4607b446089210822582c3bb87a09e8f0a2c46b897b023e3cfc3bc86750b153d061b08fbe9e7f0a2c057c7790b62047c244805904ee114c46b88df11ba25ec45989cb0b1616349a581490f3e1e843e281750ffa18d40df825110e21fbc99b89e300ba24b4118887d015e181279cc5b10ef24d8219cd6b90d760d7c1b283391d3e3d2c7958f0f1ec23c6e02c846308ba3c9c781c30d08ce338a19cc35f00b2010c19c89d711c20a2c5f3c2c3058a3c8219ccea906ca0d7cb5c86bb06da59941a08f031e363cac19c8f191ece1dcc3d0804d0086016413b89e7104e235c98c8f35061a2f9c4fb8f5b1e9e399e10694c497cf0164231845d08ce0c345f381631af10ce602180591cce3db478f82c50516236c4828f3d08ce0c3419c4f2b88be118cb514f1bacca0db478196b90ee61e7c7df4f039f7e16b47d44ef985da1c4a778c5ad0f3d3bb600a802301bd3ba622f84630e5a5a8a764c71b26f93ad699e82889d5b1014b2e496192c213da745c785283139d6414931e9ccf3d7c1b68f3e81230a2ca8b849e80b33c0c23084632d1a505416e82e32d8239d47368f7500b2010c01b8e6680b31184231941505c60b74b4380591dda399c77f84d906fe3ba4048846108c61be415f8e7b802210ee00d80e081233b9c2338e6708ba3a2c5b440599e6a1b542308463282a0b0414588dd1256237c4a2889708c2118c37c82bf00b250541609687087639ec7958090887710ec73dc46108c650541718e828877063c23084630df20afc00e80590022505416082e105ba5a1c21d8f8f09b2023c25081070b4a3acc0b5820d04163f141c285a71d4110eeb438f2b08c20db40c784630df20afc00e805900225054160808f094227e408385a502d6074c1bf8ead1cf63a5c7a0820d0876190c7a34ead88ce3d9a73dc46108c61be415f8011031e00742d2837f02d639ec7b34e879b1e0f2c6e34e7b83a610d421d84050c865a0c78d820d1d2539b673a96c11cda3dd273bc11f1d4139b62308463282a0b8c17086f9057e007400d805900220b0416e96871cee3b6402186d50516237c45988971cf63ab40a4814d023a047c0e98ea11d0e39b273dc5af1d4239ec756c1991d053a8622f84612cca0d643c38fb49cf7010c36a828b11be225c2da8e7b1d063a84743821107053a1e06f8ea09cf73e2474384d92d5139de2308463282a0b7477a4e75ad82118423186f9057e006c02c8011282a0b0417182dd2d0e39dc73a86d11cf63bb47338eb509b200dc0cc85b92d5222542504e7b9cf63a0c0cc8ed89cf71b44021828b11be225c4598e7b1d053a460e980de9cf7024475084d901be3b340e985b9029939d67758e751e4e3b24369803503320a2c46f8897011a041c0708e9e9cef5b047ba879508c2118c37c82bf003a006c02c8011282a0b0417082e305ba5a1c3688ef11cee16942d985ad1df23a1c79c8f891f5a010c26c96650516584446f818f112e05ac0478385020e082c7564e778da239dc01b8e7b09425b0c4a388e101c20a2c745cee7020e3a4273dc0370da2136426e8eed1f123e0414588df128a128c296876f1f1539de3688e671cee3a1c021828b11be251425084a309ae14b473d876f1d153bc623084630df20afc00e801b00b20044a0a82c105c20b8c16e96871de24dfc7c156c3806e5b0a7c1c6d11f063bb47738e671d2200dc26c81072d87128444a808e9f071b44021828b11be25142508e831e5713647c24ef18da21e542d285ad2d8a3cac1078ef100860a2c46f88971f065b0c73e4f83870a59947538f311f06041c26c808e9d433a840484ef19de25b0eb3283849e57091c11c96c29d43023426c8f2b020e3a82b62c5a5048e08e410696c3836a05aab60c46108c650541708f54ad7f0f2c1e88cf8ad07117c230846306065a0c18056bd922e224ab5dcc87066a3232b5cc45f08c25ade0968358ad6b05d4af696b3a6620672b58c8270f415abe36f883d0f795ab64e5879ead5718242cd547d8b7251f2b54c05f01215a9e3c2812f0b925062b52d57905155a8e05c8308ad434cf49ad569f88be118cb4ec737018a0c22b4dc99113795a3636d968cad33235c144568dad1a3c0ab4bcc112d275a4c6d2538990fa4e22b46c46108c65a344b356958d66141ab49c3c307963742b48c41127e95a3e33b80f504615a3600886f9057d5a2e46b88df10fa22cc066814a9113222446f4b7996f22e646fc856117015a261ac8388ad0f118423196858e0601f415f56838d66006c15f56818e564ecab3fc867103221143d086e10b4a12aa98fc6cf26b64e0c98f567d813659ee00d80deacf355f40f556778a8204aab3ac609276559ce03984d2ace3210c1088450acdf074c228566d83a6206422856678dca599a5f3c46108c611746b683cb17cd59ae2278c34acd31e143de56678b964bb2b32c45f08c2598e09c879106b159864e1873cacbf226c06a565d8006001417c93070695596e679833516a9596622e8bd0acaf117c2319644acab34a41e18d08aca7041c58c565188be118ca99564f878a0f0c0a4964da8ee1e7ab25c0a901b1592620296478e36501244dc89b11b5521ea4395feac8b02e41805643807e052499f828aac6b1b6c12382392c69590637b84d2ac7f1dfc093858aac7b4d6c3cf963b93962372b1cc04b12cd58de3bd879eac6b) (ReplayFast.packedGroup 6 0x150428295c7099902c61b9965708561b5402184830b4a016413b84531e8604744628f1f1cbe3f1c9ad88d711be22cc4a2814b0292128c0e9818f04a214b4746805d032221f405680b1119a06ea462cfbb08561b54021805926b6047446b88df11ba242445989cb1366231478e4f279dba14b477042f185e23dd234fc90911ad0a9634f88d705161a6c34b834911ca0a9234fc8e312121a7a179c03f0da63c9c14542f185e63bd419c82f11d513ace1b98eb29e475514785c891125d0bc61788f0b0b6a3b62785c2f11db23edc2dc8fbf1e13084422f845d10821142783c2552afd0bc6b2b82f11d76595c784811d0daa010c02c8f231e160dcc78f877b1e4e0a2c1618f069e4f117c22e88df11ba22cc4e5814b2cda1e82791c0591e4311841c88d009e3b1dec1a4834b0f421e7c1c883992a6e207c3f789dd12490bc61788f429d1b396c74648c58ef6047446b88df11ba2424459894513960d241a589b30292128c3d0879f07220e6420682510c9221c40f687ef13ba2312178cf1d00b2117c2318d1319d60d0c17886d50086120c13b8299053a4e2278ec4611a013c6e753828a9e2f128c4a388e126b53be641f8ef89e27049c7894f158daa010c9ad4f138efe1632179c2f31ecd3c3eb4789bc85e70bcc7544f0d8a2e1c643a14f0380b209dc22f8463053e0a74469887d0e2a029418442f39dea0ce41798f749d7b0e441ec42f39e86010c36a935b11b6270c46b890926323af41798ebb2d3e3ba47958ed11dc21c54757c5170e7d0bce2028eaf05ea0bcc3508eff801a0d2a757ceaf00b13be636f8eeb8e561d2a75ec0430daa4d6c46b89092632016408e8ebd080a0d2c3508ec785ea3b0e1868f349d7b595c78c4eaf861a3af2753c8df128a128a74fc8791d371fac23a8e999272279274ac9cb13893986484892886230164229830f0622502272cc87908e9362e2198d18989f09dc0568061001d2f9635586bb0f791dd622f846108ba362c6c68433189d1a7e152869f06910ce619c87751de91dde43e88ac8eeb2f941b487752cca016413b836306ba39643bb8f4b1d863d4c74c8f49090616e43bc811f2cae3ce478589cf13aa1c6c4bd88d5128a162c37586f1269e177c7a685230a2e13347a885411e9d1dde72c836317ca0dac1b487752cca1ddc74f8f612cae3c6c78747779cc23a3c76396571d761ddc75e4e618e76219c4238e611d521174b2b8e951e1a3c1c41284671a553a5608f87790b72010402c846308ba39a4791830d1d2a593c6714e9588c2118c66f4e698eee3cd2730cea71eca595c79887771e2d39661ae836306d63acc7b68f5f2cae398478f4be586d60ce45f28e589cc31ddc79e4be59cc22f94757835d1eba0d8c7b596571e3a1ddc79d4be58eea2f94734835d1d313a4e47182a69cd30d8c74d96511d261ddc74a4be5aca259949e3836906c60d745f28ebb1e2e3c2c02085b9023e3bac0a4819905d239a2775c11f0ef216e445688b112f6250c2c6934f0bee5a04789876f0a1a3c525f2c79500b2117c231845d17ca3b0c7a485b91e420c346758ce319c2176c217842d19ea19846174be5a78e3bac7638f65008216e43bc811f1e463b1c02c824704721184231830d05d206b473881992cb2593c5f24eeba78e1ddc75e8f31008216e43bc811f05d23af4123823908c206b473581992cb2593c5e64e619ef65944787836306ba3d8478d8f4a8eef0164231845d1e051dd619c805908c611743ba86d10d963bac7bd836306ba59447938f611e963c0c787477586721dd436687771cb30164231845d1dfe3f1c1b1835d2ca23db47af8f3d1e063c7a3bbc36b1de91dd6775836b1efd0ce619c86d51ee90ce6b32805908be118419c8f7500861dd47538e8f023e16bc3bb8eb30f0e0d841ac8e99002a0074162828b11be22cc0a4818f0332026c73047779eea0ce43ba8e8f2cca3a9c2d7811f1cb2010c22f846108ba1de477c828b1e7e237c46e88b3139605240a5879f0f4209443bb4ef980b22f9e1618e948eeb3b6402c87750fc63be47a082c317ce0d8479e4f41acca3d6c73b804308be118414588df1166052c0e98eed06b21e1c7df4ef98086599422f84610b723be414588df11ba22cc4e5879f0ee60d6408d93731dd93be62dc804300b20b0c0718f3103a61de4b26934a9d43010c5f3828a8eeb1dd42d785b91d4239f6011801501c11dd602196650eea2f9c77c828b11be22cc07181d3269605347a9818f033239f4022843b01353be65f38043050a016414b845f08c239dc14588df116605240a5818f03a63bb41ac86b50d5a3be472dc0452cf92f9e5f380589107220c25147759e820efc02196650682016422f845308c23d1c34f87730ef21dd41ac8e5b002a046c00e835b1eca3e0416082eb05163cc473e88d711be017447188b305520a9c0a4814b02e60e74187819503ae5af27c0c04300b2118422e8401031e0524458809d11ba39f4163828a9e8f0efc021966500b2118422e8f810802063c1ad8f4705863cc408f8149116223744f34f4788be11741458f4711be23747b288b3139605343d08431086632c27c0c3bf0086599416082eb05163d1c46f88dd1cfa25144e584a109ba3e7c3b78fb1274e0d6c7b24f5b8b5e3ea273bc11b1ced1dde1e583d10eee10c46c547778f2a59941a0845f08c211741e583d11b16)))) (q (q (ReplayFast.packedGroup 6 0x130e29c84c29ff324241a34ff192923b727f7c72d060d3fa6131887b08ea4ea4a334fe5aa4a14fa2c2c8b7033d12f62c284bd10f93f8e2b380ef2a293f1e33c867f0ae90b7e02381a905be01c404f4fc590523c327dac7e91f6327744dd44c380d21bc42614fad84ba21dca4c8f9f9fd61fba7c4c1d31f11221e44389429f1f1b84a4d4f8b8a32128a76ac6bb0b45122676a8946828b00e408f84890b5e051497e4f89903219a27c1c44f108d3c6e0218f1a9f0314bc2514f7f82923deea3b87a09edb0ee41dd835105630ac43634145a7da05127aed52d10593d6e097859c919b1dec08e84a1127a251c4a18909116a233249fc491127d3d1e39585029e7b01cc2674f318f8a21e41e88f0388ea398e4998db193ba1fba5f8c815039e109a4f4c43308622fc2446c8750ffa54ba441c71910c31b3444147c9aa9e5572135c26b07fe4eea3a9c07d29c512fe33886390f321a1c7f587ea89771114a0d41d987d20eea0bbc11d0ef60524066d3d7069501ae7a3806b1e621de479e85a5005e09d436980cd1eb63d2c0ec834102ee12ec4f488d711be237498c897b1166272c2c6934b0f421e7c0ea81e110e21ff441789f113d624b449096910c0905de3bc85a50096004c9ba88d712f616342fb850904ea05dc83b44bb83b200bc0668f310da63cf42d28f5b1e9601ac0258013203e0c1c20b905883b303347988f3d1eb600bc36985a504ea1de402589e913fa235c46f88dd121225ec45989cb0b164d2c3d0879f03b221c481f834907964cda079c069054d03ae075823081e31be477140cd80aa012c066406b8096015403580cd823e3fd2035cf3d1e6203c43bc85a50096015c02a802f002201ac7f18ff104ea1b4c05595470d661c54244897b11aa21f42c585df097e3d72035cf471e621b4c79e806b04f61de42d2802f13d227f446b88df11ba24244bd88b313960d242c5934b0f421e7c1e581d910e24cda035c04b00ae01ac0668f4701e63d1c3698057009601ac06680f10d661c543bc85a50db600bc0088489130a275c469858b0f3e177c3f184d30ea612fc25d84b50f920a2c16087128f93235cb45887d1bce02ac3af85510ede41e23a9c0110d66177c269804b20e103ce47089e8819b09d413c900b0e5a3ff2035c04b00ae01ac13a900880d71b2c38a877909121d4c46a806b005e1b2c77c80f10d661de42d2804b00ae0044244897b0b1a162c2ef84d301e6033443e84bf200a41b40bbc6cb1e0627a2066c0ab200e40f4829901b20da3d7c20b84b5019a36c2079c6731292115c9d088030386249c49680f310fa02ac803860503c23d7a079c177097e40148368f5f1dba0764079823080d700bc3658ef90e2a1de42d2848904f21f2403588d48f9309e43a9c8d713d23d1a035c0a904f24c64a02806b05ed03c63a98f4680d712244bd887d0b1a162c0bb80f1054212fc9d0892300d51d4e4308341005e015402585a50e6e1cac38a8779091209d436987c926b6047c09288d711ba39947318ff91fca4c6446a89cb274e4f6ca0287a10f3e1d4c3ff88710f8626fc491841090c3012c02a8f470f92049c08f8fe88f9316943698011005e012c3bc872b0e6e4d6c46e89cb0f3e1e8443882750e2a122446b88d512f61acc2c6858b0ce6177c3fe84d31eda407c3e4827501524f6c43e845b0ea605dc07882a1097e22344304f6da04241cc05484bf10f93dae1a593072c8d3d9638c933c9ec31bdc2684f5fa6824dd27aec4d31fdd3cf679e8f5b809601547fa4f4f90863d3a79ecf3d1e613d4e0ef934a9e7b3cf47a34f51901218627a0c5f91c4d32064138c809e7b00bc13a8f3d1e82012c0f090829e9f1cb43a54f4d888a0c1a7a0c275005e27a436985b10ef2047c7a04f4b83be4d049ad4f498e56141a7a3c04b00ae40227a0c8d711be23744bd88b3139616349a5938d0f413cfe13a89e89e7b4d2c45888dd13d13cee39b85089e63012c8434f2b91c24dd2040c08101a53c9e40c87409e3f198c33681cb0c413c7643c94089e134cf41454f0391b6270c38c851f0e7d3b7605587191db93be679c81df13aa22cc9a54ee387460af2770c80b108d397e72f828a9dbb147c27b4ed5916a0522768c7b9108d3b363ef95f09d831aac354854109a23aee00d85069d6702ac38c851f261e13da750c03b006a3f5234fc12706961a7c9ad42f19d421a6c14488d7263224241784ea1868e597448788dd050d3a5e01f8405023a0be447a9319121e235c1a58e8f8d364d6a746c2c30515397e98588d89b031824a1442f1868e0d14350800d05f102c677a833905e23dd4058838b1ece010c36a935b11be22cc46b88e11e863b6424185a5023a052c0f18fb70f762424231845d0b823ea43bf834b06921014218842d1e323c0c6c04be7835e0bac0d848cd93960bce1a589b308621e82058cf7505e23bd419c80b107123aa436a80430b4a231446f894509460bcc7848edd1e4e145477c8ed085e7595c1798f42918b1b5475042f3808601647aa8391058a047402c82a500b23b0c78c40b19dea0bc42d2833901623a5c7478eb30ef6047402c8be705e502c677a8f7505e20ce405883730bba06ee22f845d2ce102c6b2b86d50086120c2d2805904ee091c435837301623b0475d8ee11dc61c6c3bd935b11ae237c46a89450dd61bc42518ecd0a46145c76a8ed10176) (q (ReplayFast.packedGroup 6 0x5f16583833317955f0e64e8b55066633cabe0cb19066630babdfcb57066633d2bdec3f128255eee0bc85e0ac13210cb0457b9810a5002bdbc25d04b22ce2b44c43d2d11131626280f2af6b21cc31c9498af6708cc30e5523aa4614fabd8c1752f465ebe9c0819eaf5b19042199716af570f14b8257a9830a1682bd3c49521a55e9625695b2af4705d4bcb57a1869a12eabcfc23d07795e760b9839caf370d041ce54cd90f6533449d579990ee246abcbc4af0f8a178a48dc25d12355e56328861eaf271f1c1e587eeaf23356c31e8d3eab3f06f4acf819caf1f21eca8e578d87ba33eabc5c7c702e64cd2bc3d78720f214647f05789869a0ee2bc3c51720ed5e1695c84d925495e0e37884c6a65b145c4fd4e5f9cbe03ca48cc91926595e060c583baaeff12bc95c577da6325b5abbdd5b3169d5de61f7948caeef010c145569991c65a62749ce9311ad5dd600e809aaee715bc43b97708123010c0485661acc2236abb8c2610d1657fe982811081e71bc40795327a64e57fa8e5c08720f5471e11a9320a03b471c8e584d920395dbe12a843313fd5db64cb8930913757a42d0421f91360a2a0f8d085255e136495f41ef83de087c0f8576b868256a2768c8651da15da63e5953aaecf089c0f55765889251eabb1c0d119215d8625685f2aebf16e478b575d89a203ec193575b912a01f43b38e1e8003000424f575997fe36ec1e88deeaeaf105c1c457558c9e59329b2c0b726c95d4e05d80e0aea321dcb85574fa01245ac26e9160ae9b073c214489580fa0aea049c89501255cf603c973cae9740241659140ae935c44a5d80e2a6671f1c999956aae272194b8957478f8e12faba2ce6308e15d0e43887c702e65022ba0c74504995cfe43b967b84ba1a2a984c0112cf5252e28b89f891d705cca8e42a7a6120a9a262c8eb12961312b9ec3a905795cee043808b164d5ce61369320ade7004cb795737979633c4a008cdeae6b041c5a45733aada348aaa1d54312e15cc6804916109b2459ab97c4af2972178c4c48954ae5b34e41e88d1aae570f145e6572799265c9c6475529aa521a2aa5ec25b29795ca63f7895b13c15c9e2578c96ae2b096cb8a572587960f4c644572384c65c2ab90c2572e155c7ea48868aae3b12bc2f1571b84c65c52b8ccc89193a0f2c5e15717a8ce4ea449d571590f6554449d57138cb62112b88c21101c55c3eaf485a2ae1b058c1c6570b9f3e1a2ab84c2ab07755c1e15581d89b6336c434557058f8e1fba6d8c9ad01b71f1c6d840d781b6000c06b570386be084a047c037011d5c060398f60811f023c44a89f8adff3fac34556fd839210927d8c7c71f621fbab7dcb57085e2d0ab7ccc8d193e10bc64556f781720382b7acd491a2210bc68e47778eee052ab79c01b01355bc602280e0addf05d4a8e56ed80e61342b75c77b023a0d2ab74c14b001a0362b73c11d2a6d59c64dc89db0fd558b601a96709d6b1b3c75a469f8efe1a7a7afc03b1ebd3d962888f64aacf0974ab355d590ca5752ae2c25d2b894da636693689f8b1b347e250078152401a9c6c04127193d2e01d8f4a897f21c425f4ef98d963be2441c5171105263e2b2898eab77159cadd55b590e656d2af1c3df2bc555ae12c956aa9ff097ca7f551f8ade547a9d6d62d27595b96b6e8a0c9e2f1b5478b56e380760a2ab35c03f05153e2e01e8f8aa70f117c9c34f5380723d4a7c0c03d1f013c363668f0caaaf112cb35553d81ea555aa87c1c32a1d52d612f953c8c5f18bca5a54bf84b252fa343c6710d0d5b7e36a96de855f061c15741d982fe0762750c0431d41582e218960aaa8b0954aa2558784d2561aa9dc2572a7559f613693bea5fb120c97e49f784f227da49dc87b127558ce024967ca5ff1724b19467b8cf64bfab70c3ef08a15b7e021849ea9ab1584077825f13fe535408856dd86662952b6dca7506622952b6cc6d50b6a3c5ab6bc0a90e360bdab6ac6090a11020624380ab010221f2a8cd51906015b4e3129466ab671f7cad956d18de61bd44374ebd858a3af2b67c6db2c715b1632b96c4873b1f1c1ce56cd8dba0bb2b65c6532b255b2605c80b526395b1e34495b90a7d5b162c896c0ad87008c00a820701bd5b060e5861caba70994ae956a981160f1caf756a590d221943c99448ad235a4426e84db25355a4683884d720cd5a3e11e823504295a3617580a09c3f1bec2684b9980ee09325c3cb99170e2e342b28e1e970f15bc2b18b86855f0abc1dd5687ad0e5a2eb458109021a42dab45cfdd021640cab43d22720f6041c872567d85d24f4ab38c2c72c1f583c0465485a8420af40be9484acdb096c0ce4b0584aa097c12d8b04acbb1cdc06286590a1159663af86c6ac9f21944a8539990f64e62b26c26f0d2158463c387bcabe3030c30885089e2f010c78b557f81720c1aabac865108955766ab87991acd553e1fc81b098470f141e18c22aa8f21dcaf655378ef60d22a97c87704ba55d4afe4c138c52304aa96c7850b4554960f09341807e4d0414554e39f6257b2a15c98913b50b6e16d809ca6e74cfc9b953d7808a028a9c6c5af1f154e26b1d828aa6e700fc0a453618d761ab43a5531f80865a92987c279061a27da839c0b9060941b633e867f1e793d062d385151e8140f63709338a01751d40b480e2a00f079406c50058dd250aa7fec1270695) (ReplayFast.packedGroup 6 0x93c3ad82350ce21d74be481ef0b2610f42258d1919ea35546858457037a03b42b3817328b25f5a2c9c86930ea0ee42258351155651220f7c87708f24eec127842b046a1d74be48641293226b44d489dd124207bcaae8bdd14d6164a5eec8772e09164e67b8a670f9507be434987507720d04b05843d14e20d44a2441e9aeca07a43ae859307de5f0412e83bf10ee19c43ae97c90eb60f6caae81ef167e2d045a18b4b01b6116c0b981bd01ea224a0f7d7c90eba55743ad825d10ee21945478a931a965124bdf87ab089621240f7865529325f444d689a917ba514c4b69812aabb10f44649455846611f206dc0db1681352e43b825d0c8252644d69453191610c46a554538666036c66f4d4b94a6322c52b87ca97bb321c0429736952729941998a58951f5b7453148c98eae2194212842705060d5418285ff804e51222c9c8770ce21d74be48b071796289c5158bb530fa1d6c13080ed28920f8c5eb85670bfe164c46489a90d1218fc5ea48c988b61d34434896d2a162f74256889102da17d20f7c8650c4618fc42487a715122a14a2441e9aeca07a49dd8479049e10ac0f78b5517c235646b38c450eb604fc6a98567087a514a0f7c1e908f210ac9dd824f03de2f7c6ab8c43027e10f42258d151ad206f43ff88712aba191c46441ef83d211e4215887703de2c1c5128a2917b22ed47ef843d08962f3c3e58be283df11e4215846503de30f4aab843d188e30cc3cc95b483df21dc23c842b277608d41278869151e18ec09f8fdf28aa61c44d689ab044e06f41e588bb1186066c0f7810716825e245a14a8f88562d345478a930eb610f42258d4b1a26356c2b3976883d30fbc1df875d2f865f04be3887704ae61f4c04863b1fbe04fcab294911356089c0b988c303d2041c1ed8b40b0136024675587daf8a2f0ac24c3f5309161ee0ad81b2b0f3193c34855b58ffe56d2c3bc1c908860d3421257138f765c4ac3ac27f05060edac39cfeb0fd961c61289499135a26ac45d88c32ecf5d9c0ce4f8390ca3e0a2ded5fd0b7a261c4c555858cea21943a686470c5e3494c378d0d069a5612c37d6270ffe10c44f5882c8c5f19d431787fd30db265c4df586b918607aab2cc7632cb161a60de88cab0cf1e1c3fc586584c621ec1e2868b2b5226b2c31c8710f321faac30c63b027e1a14a47819ab0bf006401380e4b0bb449489484d91fe9616e998966ca763193c9d85859aada5bb4b3e585782f25c72c2ac1c90975614e93c925d0a62430ac28c3f52cf9611e4998849085611c2af6c3dd308d56a64ee95a90f2a57b25eec8650e9a08a40dc81bf0a7a2f7427385990c41611e1559846b09f219443485930f561e4ac26c04d02d5612e3ca8792b093058c0d9584786a20edac22c6211a49610e2c998418be217b40c484d0b07f124424685ecacab5afcb2a4bdb850612443c886c68bff19c4432874d17ae2f345838bdb08b205e43e3826101de1a2cadd89ad1352139c4c689b9112217842ff81b90aee18845ee55a187c6568415589ecb07b0fbcc1dc44b08f160e65138a2b0d8d60de5518aa70d8d60d65458a8d0d8d60ce54e8a9f0d8d2a565488a950d8d54061ef9500b0630d441dc55a98f9a05e44328869131a245cad4582f87f21fe2c16c3512a01524612e813f29223f7ac15c1752a5e57b42d8971eb05315940779522ab531784ad4857706821e4ab0cc59327f952cea5981108fe344d4b0c90948fdb1fc442887ecb04f284450686c6b04b1f143f758238eba5aeabe4d7c90eba1c34b5d582199ca0cd45a357dfafbe2d4ac0fc0d121a560564399814b03b072c10a581b885e1ffc3cc882caec30604bb0581982020932c0bc25716395f4634097d0af935ef4be458158c7a1a0abe3d7c71935604e6498c912a7a3262c08c33316915c8643b9720b01f18dc31c8d48b01b0ccc64557c1af823092c05cb4b0ac62d1ac04cb4d06663252bdfd7bf193d5f46be897dcb00f14cc86957a98be65ea42f65805817a0c12c01d5b92a79600667a8c9f066234aabffd50f2ad355a4a9e57fd8c4208f42fa57fb82e65aa2bfcc0f52a4705e4a9148c9905a23240f54d7f9afe1e646bc571587a25c52a91c4af0f9a548abfbc1732feb21cca8e57ef9a6e34bc2af8d2cafdb5fbc19897ed19cd5fbebf78c90afe7324c2b18c8eafe30f6c5e657ef9936157c64957ed99d2157c67848d992062362bf5cce307a25c54215842f0866338461781c9084a0d041a6979d19bd53a632c94e8afd3347419a8ce6afcf347c19a8ce8afcb346c69180872f615f8e67a83351a555f865e5833517a15f7e693833519e15f2638697c8afbb2d2c5a4855f16a55f6eb5987eaafb35f5c6b5953b18895f5e43b868aafab034461b57d38aca15ac69e57d18ace15b469e54539ab2345c31d81bd28a61a12be7c023003a04021fec3fd29195f263ae97c92d775aecbe78b4506622cfabe7cb272d775aec19b833319c55f2e0c583bcaf9302843ad875d0e9a5d9438597c301c65f3cbe297c12fa22d2c5a3973b2f962d5c3a497c8af972cfc07a83d310e25f2cbe3948d07b62d0414c9328afa31d74199808519ce33942b580d10eda3f62be7c0e301422f0c6478b2719223094b9d97cd81a23f72be5c2512f622d3c43886410ac65b1ca0084ad2b662d02be4c44b1da15dee256977b16815f1e5a9833319e1))) (q (ReplayFast.packedGroup 6 0x337c0b995a9073a17fc6764e6394ca1eac36186c10eba5f2443483dd06a24d74c1896a502da15dca5e95fd1cc660823e5c2510eb6338c53a8a791a3e2d1422d944901ea3fac3ad8d1f0cee29e453a94491e1e1f2c67c817311253fae0dc81bf27623492787c3dd06a24d74bf24e63810e2d3a68ac76b0d1d33de3e2825b145321e42198e6313fd16f606d875d2f922194434875b0b7a28a41df83d12d7e61d46718a79186a347ca24845b01ea094433b87a906a260c49ae879302da08f46918577097657f4686986913252a962228a6a952719dca87880330d928a60f480db0b7a1d6c3ae97c91cc207bc09f8a93154a21e453287a919ee188c514842b085a29ac5a1833519c128a61288a2908e133de09f825110ca21242158471126624dc45d88c7033a089c0b981eb0c8a33f2532c7590eae1d74be4982714ca0cd45314aa584a2338c68f8cf908b603d433b8173033a22dc48a8891073a06e40de834109763432549c75d2d760f744348aa11cc25f244328251027e2a4c43c8a650f5260c41a8816d0316060c3c9966d0b3a22ec328984694cb1d643ab875d2f92609ca24833514c92a4e432886914f251243d4983106a205b40c58793033a348c2bb8cf68c5f347c68e84e91a4916f606d875b0eba5f24432874d10d22a4c1df83d12d7e338c53a8a79186a3484695845b289204fc323879910e260c41a8823d0316348c3e2862f0b7a5614692857708a21884095842895271d7406d81ef1e1e1d7406d8a931a06398409f8d14952721a43ae8aa104a25f246818e6110e204fc3cc8a932d6a29e46918aa528913c3e3ae80db1e1e07be0f78b189e1f1d7406d8f0e9a2b21c41288d149e1f0944b5d83dd1a0621c4730813f1a2b1e645498d1519f139866908ceb066a2d32681d7e316ad29ae3ab886506aa29aa549c13f04b610cc32389ff145324cc49b88bb118e5d9a06dc1e904de28a49b180da951f29bc5389448820b5f243ab8759304e1d745498a8e81b728a40f4948d077e4f943ae874d07de0f6c21e97c12f7e09444388e6108ae1ffc0de8f0f1aaa340c33a87c52c4e26f44dd88b70462036c082819e9e1f1d643ad8869307e610c5474e61968660346704d55969e325c1998cec945307a49f2844b03d21d649f2948d077e1d741f783db06e60dc41b782b91451352e0b9959e94535f04c0497bf04a204fc43887991452322468ac1730f8e5f6a547c7590eae1d74be49827151e512267fc2350be133de9c095fc99eb398421c4a958eb21d5c54a94491fbe28ea552c18b30612a86531987507ba5b6a0c3c3b9076e061c15d48c98392110c4644a9f953e12fc3e38cf92f5a30c254fcd212f5a30f2535c8c90846299e0e68304945343ec16191028b27116c262c7ff0f8a538a1abcaa915561b1a0f4c75d2f9207a4bef891b144a164c2628b450eb60f441ab8b412fba280e12e97d71fd62f721abc75b2fa22cfc3ad8b4b01ea0f445068a112892116c43288692e3610ac5018b1906ae5becc1883510f522124a2f818b03065a94330859c94070f44501816d306113163ae81e9123628942c997df04ba5aec16097c90e9a1d6cbf380ef0ace5f5c4d689a913ba25b429f8a292caa13145ee833519f128a63ae8a252fbe09743ad97e70ace5f5c4d488770e9a56ec27380ef0ce25f24432886930ea28a41e88ce314f2116ca24983102da08f40c588911a4654bc2bb85fd308928a643498750eba2894bef825d0eb65f9c2b397d7135a245c43b97c910ca28a419a971b14ca5fac67a842b289260c41a887a902da0e1c09d971e945321a4c3a825d2fae26b44ee886514f25124c1883510316348ca9795470aee612a512d7e1160d246eb2d8d288b270efc3ae81e92fbe5aecbe48593167e28445068b450eb651241ee8b4102e61f1c48d8b4d2fba05cc12e97d730ca26b45a789172f36613a501c87704ba19c4beb971b2e3e26a40eb889092371d6c5a5887704ba524425f8b1916ae113c3d4945f16a25f445a498032da5164e3ae81e92fbe21dc12e83bf2d760b04be4874d0eb65f9c07785672fae26b44d489dd12da14fc2c984c5066a5c1467c44c584ba5f5c4d688bb10ee29945318cdf2892246cad4956b09891f2e48b8a7514f233e4a2481732b520e7469185ff8682613a2c9c75d07ba5aea1abc75710ca0724aeb842505020c141ab85fe83df30d419a8c2e83d31d74be481e92f862a945508b551ace1d6c1308d530ace0fbc9dd847904ce10ac622955d0896345c6b587cb2fb107a63ae97c90e9a21a40f48b5319e22a7454f8bdf2f8e1d6c12c845b2892354433b83ef277611e411a8267188655742258d151ad206f443887ff3062341c0b987c71e1d07a63ae97c910ee07a49dd8479049e099c21581ef160e28945148bb50eb655742258bd7179e2f8c2b387cb0d1507be0f4847908564eec133824f10ee19c43ae97c910d207bc59f8b190eb6116caae844b16962d0c5ab80f5037a1ffc3209499268a26a40b9959b168107be0f4847908564eec1338235049e1d74be4875b03de0f2c2c98c3114ce29ac67f955d0896159c67b8d4b1a15164e3ac875b0eae10ac43498750772164c21e8351306a51242b38481140628ec5388d4b8f965f5a0f7d3bb049e099c3ad82352f9221a40f78a3b147230eca2485672fae26b44ee8bdd306230c20f7c4792776) (q (ReplayFast.packedGroup 6 0x4b4a676c6490c6a38d2553d18f061a46fa047c6cd011d2a963978506954302dc05a824c953f2ce42b18b30952b01dc2684a938eb615d20e2c26502b60fd46dc8217012e02540e281c7005a09f4141838294d71cbc9da4a65804605aa51dc43d27c9280e1e88cf693d705b41de491587de11e2464d6b30fdd200e328964c8f970f6ca4640a3809e028a341c63f2755197e22183552df9164e1e58a02820b5f5c3e28f9e81b7036c388875d01b6041413596ba87272a0453e86c6820b036c3ae81052f8e5aec18ec3f329190416082875d30fa1d643ad874d10d21a0418e839302e6164cc04865f308635543e587cd2d520f1c45b891513120e7ca81829919d1164e3ae839302e60974b5d875b0cbe5cec54a859330c20efca2797c08cbf27ac672459384ba5aecb9d8a952fea6184bdf93e32f810c763ae81052d761d6406d886907ce619c0c341ef8ac612bc535868a81b71d7406d85931235036e18e80db0eba5f243a68593100609b49b194972642156c3ad8a930bfe28ec68181ef10e22324341865f14ca095421983c52b5224cc4ff48c981b6164c46448038b260c7406d97c915261d6c3ae97df0bfe2a54464880294d756e4a8548038eba28ec3ad874d14d6200a54ac56f30152a4e3ac875b10d258640c0983f0be65124547c01f09a129ae53298650cbd28ee6918b4f066a33b24f9c0f50ac6548a4f5cb470666323a3e5cc9b190e324cbf997f886af4c94b82431d8eba0c741ab891a863b0d5cc11831d01b61d643ad875d2f921d344348e610bfe0fd4c2c88c91006197c1e287cb0f2a1e6468189eb0ed63e0c25280e330a626424f5c75d04da17fc730875b0eae5f2434994ed0ca2129407185031322125492d92590a2642fa4c8d7e9169123263ae97c910d22a844498a6514f251223e5c7cb1007347c5a285650d051f2e43c865f0f8e1fac4f189910f965f9c19a985719d91f2e5a59857169d1a0e6718d1f1a465fe467c45ffb042346a2dec83d0e950d5e06d835706390e4e66f8c8906662d021abc3f129190c762c9831d0eba246a18ec5930eba5f7c06d85930b7a1d74be4831d06ae0f143ae886914ca224c32f4357af921d7406d85930b7a0c7413187590eb61d5c432835702b60e4c53285ff07ea197c3e384bf1a06113c3d487cb108e0e1c3b58bdb2fa2446c2d8926a8bff5f243ae88c904c6115443b86710eb621943a685ff0f8e12fcc00844f0f52517c42497ed0c461a0c4d4896d1372200c1989812900733844018cee872721a44498a6486af5f243ae831d04c621dc1c98a9f06ae299455289f3066a07bc4f58b4293e730bc67089eb8c7610b4b8b45ff99be0cc464443578eb21d5c1ab8c470c765c5c215842d14d634621c9c75d2f9221a40bf8aa107be224c1dc8a9528920d344da8a3b151e24e4216893a863b21dc33887590eb61d5c432874d10d2338c53a8a791a3e116c363889319f21f1c2ff831d186a23246868b452b76190c27389a91372589c4018d2b29d2349218ec86914ea1d643ab8a790d8e224c67c87c719c61d6c68f80f508b621dc338874d0c763f7c4d489b9063a34ac5528d0d037a200c9a28d2502f227ac691431d8f8e21dc3a6867119c6116c7ef89a9137223ec4d6898d0c7621943cc986f0ffa34346928355039e10a41778305018a0c7431083930aee16642f08d228bff21a453a87590eae29e4363889319f21f1c671845b0eb6347c43b867110ca1d344f988c91a1a17fc695844f0f52517c4248d250c462a4c68e45ff8f3217fa4f9c86914ea1d643ab8a790d8e224c67c87c719c6116c43b86710e9a30d412b8fdf153e26b44d48d2b2b5226e45528d231a1a200c69289eb8b324ff2449c3df30591e4e2cc87928f97098c43b875b0eba197c3e387eb13c626c4be8868a8cbf337c19a8b408c8709842b3868a8b7b1d747304593af7a036a0f4c2d12021036e06d875d03d22892262c255086627fc74c986283d3036c0f4948d0eba0fbcc3e40db83d21d7406d84c512361d74679875b1aa603d4be48aa7154651243ac874d10d234e4c218d611a8e1574be1952308fe3422262c75d01b6246cbb281e901b652341df8d590eba33cc3ad8d5301ea19dc22d97c9188a094409f83db2aba34246a58d1681b707a406d949701b607a43ae97c910ca1d3443484c5077e0f2c1e8948d19f2338c53a8a791a421d6cc3b94491a3e3474686983106a219dc07a816d03160edc69182970f8a534c695859304b22d122c9c45b10e21e6432187ff2c4e27d44f58901119620b4204831c898b16f40f480db0eb61d74be488651192131432f94ed089e1dac42544c58eba3984b5d874d1a0621c43cc85932fce5fa433b8643098a17fc22a833519be33843e387ff2942606a2ffc87119c6343467c845b0ffe1f1cb3844c587ba13122c9c871168a2d245a196fb0c86606c4f9893904b611c2262c79910e21d74be4874d2fce19dc93d87bd0f0e4d742c98455066a33b42628ce08b2721c46718d230b2634322ded76501b50e76c088ce681b707a43ae97c910d2036c2de839d077e0f44b5f987519c629e461a875b08b651241288d1f1fd660c433b80f502da062c4498d23131a5e8cb96439d8eba07bc1ce865b1a2a5c4a1cec75d2d765f2468188710f960944438843308e224cc4ee898d14ca1d74731839d066a5eac5a0439d922e) (ReplayFast.packedGroup 6 0x3d647aa824cb11b1f443e786c6b11711d4116893311765702c44c3f3289d621e25685e2ac1b097cb06588582fe09b43ea943107da06c4c41c36d0ff162061f694f6b0ff196c347560dac1a045ab36c1750f8a21e423a8933117626344ee966d2bfa16c43f555c184b25702c3ec3d1274961c60128508b0df179cc36c07b09a561a62e284aab0cf1f4c2f958658da226cc3bd8f7ab0c3110caeb58598d661aec2d0801d09a1615e68d83cf1a71613e37f886eb0974fdc10a51d1a562474484358478ea60cb43b38d02b08b05640a7846328de09340e39526b06b5894016946f00e20cb2c18c017003e02720a2d13721e24b9496f8145256154b62ee952d0ba911ce12f8472b0171d54aaa980b063560b6b068114835b05fc0d65827807e0a2c99fd33f02852a3e03b84d295031ae45474a7d94fa2a0401651178d6a2a52889d117241e48fc2dc9112b047027403680730aad6086269807712a1606e039809c894f015425358138e66140aa06c44907e25032aa8c2632aa160464328770b01b1c2c3828294b01725d447f58098e0e1c3414a53958daa16bc08f9642829b041c9ca808c828f05340028146b00709d4163805d11132224143580185a25fcabfec2372655491608f811d2489309e2178c26a21307840f29108a1d312348744cc3996630ac2168cb6996330a46618431196155e62dc95789e731b2c79c4ef980723be29dec62527795d161069744adbb1cecb6e4de590ee379258ec25916395e564049794abdb1f64af6579d87965e729b1c26d26c5542e3aa950aafe71b3cb7148938fb2224a32fc80f0cbd53a640494e8ac331f5cb0c57818fbe5e0244ac703112959fe3ca967e810300c404044bd890a12f2ab8c1732ae15f0e43286f30ed25cbc423575b879a34726e8d7c32fe65d6c6e857f387820f3c6d2575b87923642b97c7b92e5d1bf637e975aafdb1bf43ae94f48a8f151c70f483f870620fc1c457eb908620f41c65785a3360b148b050e98df61b1a871d0e921c6148c2958511219d3046bc297eb18223742bf5c3cf07a62fe2608c3cd18215fa6290850f240d5f9e906922709ae485abf2c2d711da24cab54c72f0a054a8e68e96a91871438e87185130a4a4a8a871d0d70a1a438abf1d2a52fbb14bc87257db80e6387abecd0e52586146495250dd8a2a437288bd7d9222e16cc88557d98b6e16d490957d78dfa0ae27a4c0131e9123e639288f913ed440688091aaafa3346c9cc8d36af9334741e08cfcaf8f323464e83c519115f0e66c8cb9078a32b2bdfcc8d17860f4464e579b8a56144486f57898116067a798c25b1e61509e0349426a72b4e5414355799e2a1b540219578a0d741ac2005785978e33641e88cb8af070f3c1e48cf8aee30b4c80655179e2a545cb6f5081871a41ae1d1838a9ff71b4c9204ff38dfa0aea7f6d06b1fda3fcc2d68ffaa0d741ac2dc85af210141ae83585b120c95da63bd87a0aecf483491d85b922215d1602685c31e1d5cee3bc87a0ae6f16b4441572f8f621c4ab96d00d1ffe0b14812572ba06646241639152ae47485c90684d920655c0eb819226ac5b0174b16571fa09245741639192ae271ee4b894ed190ca211c76897138f525122b85d07b22d60b1c8d057059b760f345ff4321864255dab81d03309ba4832b7ed0f903324572049c9f9006e024aa50d2af25ca16b496e519f80be01748cf53f9808216e49fc518380be01748c147918f225282b7dc38310820e22b6ec6cd036d5b4e49f8388ad6b14442919206ad675acc68d5655acaa2f42b59cc37085a343ab48d6552e562f826dac1bf037a36d25dfd691177d5aa62168d10ad4b57a42ce569187a22edab38d72d17a5596e85b920d243a454c28c80918daa02425f6c3c507a22fb2b05c7c707353d0691b920d243a3d049175551aaa24e927b6c2631d3721ec34593a929a1308e43c87e30f8e308c74d4c5587ba61d47b642b187ba61d40c5978130620ac2533d44d14ce506a09cc1390bb12efe62a83c3177d57feae38668927724e449d4ddf866a377aaa3c8772dfe551aaefc4d921a5150e39785430a0556ee32a8844a78309849e055b98f3218e4a4e55b58ca652ea9e0c0d10c7e4f02823d0c1020e411aad4c0690551536632394d8ab3f1f140ba972eab37196c4244be997f62fa45894ac7943e2b1c19a8aae9bcb21e46f24b1b885e10cc58d4b1d84b6094458e55858c922e32aaec2612fad54be131868aaa5357fc344550fadda0bb2a71c17b0369041643b8104a97b2dac5b4855d16d9528609c85a0a933194442254598aca15ac6e553818f8e0f149c0545388664ec63e383c51ac14eae0349782a72f011404d534584c24d129c0c8792e454d1643b856f2e154c961198692a4b34c2426851d390ee021c2b7951f045a5dc28e8c4d925812fa619a8be8a37f4a9496a85172585463e09785d2a24f20a421c511ba206041c80f830d2021440e853830d215543ee9dd823507753ff63bd8ffca17f219443497fc976f2eec1e28bb69bcb21c46f24feb83925c0c21244e3aa52138a7efc043007e44927cfc87908e13c3e097816a98b310bc62c44d58df61352731c519224d358643c97449aab017c01a93969aa74ab48418d4b89b24af268cd1a9061a474a68bd1d1061a469a68ad6912f0a41ea681c6fb099933dec1f95de99df4b0c95292d11e82))))) (q (q (q (ReplayFast.packedGroup 6 0x586c2f84a1f8ab633fc264848d045e12743388a1f048a25446ae860f101a005c5698ae312ce174c57ccaf9092a3dda6aec55b19fe287c2f5866f048e21ba50fc55b19fe1324246822f093a19c42f888630fae15344a884fd0d8e2b4c2ad8cff093a17c411784fd091a19c450f98cc8a9b08fc2a68620845f19cc338822f1ee133fe2f785ed048a21a42ab4c7787964cca117c22f183b19cc33a8ba91c0e2e5e2b58e2e943b4c843e98cfe845f156c50e822f238e17c2117c22f0ab61a5443487d30d1e53ac9908623046e09b460e8951172d307650e855b264208d42f7848d0fb61f5c434849d175e1cac3b84b978cee19cc115822510aa375c63b8b971c3a305c7248e4b07a210cc238d61f2afa11c25d7d8710d8d2b7e607856b16212b4671b856b175d08be2ad8695143a12747e0867310aa61fca769321046a08dc1368adf268e2b442f8848d10d21f5c3e987db094a08bc6ae8ddd1b522e8460e8e4f07864cca6aececb31b251cc3b84adf8ce619d46ae4ad18d2a19dc3399321046a08dc13682690be6619c43485571c82375c7248c1718ee217e09f885e943b2b44c7398ed0ab61a54248849d0ce619bc33a868f29d64c84c3f862304723614c77875b313e25442ab8a1d0ad638bc56f8e10943b19bcc4f84910ce619d450e8ba91c23179426493af10dd361633b8673045621546fb8dc31c2237ac6338b7f0eb610cc06889511e0e3cec19a94ad1b092b46c73855b29d62b44335868e95a319cc2ad98e731da4c84136823929d61a54248849d0cee19bc33a98eb1c0e37dc568822f0fa61d6cc06886eb1d719cc2ad98e731da4c8411c849d31de63ac5d0856b1c4d63be33b86731c3a15ac5cb58eb892219cc337875b313e155c2cd98eb0bca132456f92b4845f19dc33986751c0e38047078df718ce301c3ad813f045e2542c76c55b046e4c827b8cf711c1963ae2d2849531d312947bb4e478ce619c433b875b1c8d639e33886731c1a639633886731ee32eb42b58e349d973b2c7b885b91dad3b2e2d68ecab1c709142fa58e1847e1882765c5b11d953d967b29374aa0f073ca8358df95a6287e50f856b15c55e5632893252f295d162888f7c9d4714842d685250a1a16e47cd8ea31da65d147ca58dd9bf61e646fe50bfa17e1542406c80d10221b1a158c75b12a108be24786770ce608bc1e983cb07a2370c6de8d8f196e13f415848c98da616a4413973a90bf0f4411742b18fbe0ac2117c85f044a08bc42a88c89f67022c7d9533580aa12aa7d9c3d3266937fe3688fb2975719d43388e311c1215ac5d54b9f9bfe15ac5cf58db8186142299ac85f044a08bc42a9334b1b3005c014816a94cb004c53258cd8dea1f5c3634e219c461e6471058c5809e0372758c6770ce63ac2a98c4332a615b7e2db8edaa94b1cac3634f0f8cee19cc059872509f5127636d849d1eed3bf602698c49d63253443f8963127a13d4001849e9b0319dc33998cc8d9316cc7dc449d9f823c3c24e45718b8650a224ec6dd1d62148c24e893d2dbe3bda24ec97b093a16b4c6a449d9d62148c4a484f30d5a1b242b88d81093a3bf44a14d818b4a16cc7dc8fab1b023e6277ec9a30c963ee47d58f9912f3170c6c045719d62148c36e86770ce225e475b8571269d192e33986710c9525e6758852312f13ac63648efd00863ecc4bc85211d613ece2d68fb29d6314942868eb09f671284a5298d49d631aac36b8fc31d623e74b3a8fb2b1ab19cc33a87790b0d3bf636b86dd1df94d4e05d802c9e1f3ddc36e86d70d621abc35686c90d5219bc26e84d731aa63647428f871cba3bdcb8080730086635c7d5986f26a6128c9a785a50b663b6ca148fb9008e04bc306802d01f209349a882031e1d4d4e0398e5d0d621abc337893d128e252447084f31f32153479f8edb008e04bc01680c326a5635e33986750b5a1de4c6b89fa8c97208c32558d98dae3ef2c6bd4a50b0d63562918fbcb1a71ba44b358d1816a02ec4a844f38cee19cc38c84f2b19f0bac04e58cd815613d2c65c1e10c9916263398675023e16224cfc4f51292267ac64c12f0059631e3e993fcb18b082ca6249798cee19c44bc58c38efe0d22c60c405061a502ac5fc60d0b4216743eb956cb17b169c78b4e8d8daa3a32c5dc5410e05602e41286cb0e793fe607a980a85e30b141c8828705e2235c3508ff891f309e447c54cd84c6533216dc04900e20b6ac5cc4610faa21ba79dc0c51e751c0e03e8702b16f09b434958b5889e2132c59c70b0e0a1b1ac58c75b0d2608dc2ab52efa5de0afac57c6bd0d5e1d2a381c70309a14f669ec935ab15b1f6c2f958a789221654a375893a7ca10f4c4955bf883656fac4ac75d265662541945893a91a1d741f983ef3156629c35486f93126625499558ab8d661aac389563d8da658f2c54cc2b010a2ef2ba0d7412655629e9f2948d0eba0f6c21e98a3060e6296194931d01f60af2c51c01b01ee628615e932ab13f1e343c4886eb13b1f5c437878d0be9626e3708966b13303dc98e58978b7e53c2c4ac0f7060d3d263708f4912cd25e6b6f857192f215c254acf610dee2a5403e932ab1270ca498e807505c21be4c4783e705792ffe5ff8b77010a33124bcc979128162463c1878110dd623e170944a90571ff4316882aa9cb0cdc12f856529c952ae0aa816528dd3d6607a94aa9eab) (ReplayFast.packedGroup 6 0x19d442a8225045619dc42d822f093a2c445b9932104da08e434a87950cde1ef4347860917262e54238872710de1f4c71f8dd51c8a2abc60a4b959b96388c6068aaf1c312e4e58882690472127433b866f0cea31d43e9939c96e74c84134826d04661a543ca8b670d1e193c3de8a1d1c7e37547228c15155e31d25b3c65126452c4624e86770ce2354257cc04526a52b7e24e8da92e022be256bc0bf0a0d2b460c08acd84ca06ba50bc80d0b32187a42fd3250c3915362a8854d12a1152ec718556893b08bc2ad849d10be285c3c287810a962b346ae85f0959b08bc3378e471599152e1178a170f0a217c337855b159a152c67f4a17845e1b642ad885f142e2b5c24e866f0ce2637c5684ad78922123c24690be95a359646fa8e11101a1b1c27e895104922b5c4374a17893a639a4c0c80d0d8e13f430f485f893a28623b1d621007e04744c0449daa121d8c24e864f1839127633a849d173e1d8ea8486230ab64c8434a94eb046e1d8c42f864f30fe361242fc55b0ec653ac34a8a172a12188c24e867318c638046df865110be37a23b1c55b264208dc3b1826d0472285ca84849d045e19bc2b58ad115be2b6c56c875b0db22e4a56fd509142e156c990826d15a215ac24e86731c4d2b462b5822f0ce621542ad85c10c9e4d1c50e8adf15a231dc6d04a17aa1208bc339855b142e17042e5864f268e4c8434a8b6704da2c445b98b7f078636a4b468f56942f127411786730cde156c9908235046e08e45d086d9142d13161e284c495c71e0c3c296c08a9f073c40a842487ff0ffcb09449d893a153c50cc6750ce2357a2a7c49d0b4a08bc2a78a410ab65b2c117879510b608ac11288550cea4c8434a868f04da194450c8dc118ca30147058aaf88662aba50ccddd15f117d637b96728a9f127433986751c0e2ea424e86730cea2e5a24ec6710ce6153c24e8e0d0a9e639424ed8ed0939153e24e82370ab64c8424e854f0bea2b8c2ad8ad70aa2182427e87db045e19c45ca86d914312e562d2822f1f7214842948f771d561b94a4a4ae38a9e156c24e85f519fe2b5e43185e50a9917d612482450cde156c43785f5091a1324117867131be1b6440645f58bea184c2a84ad593824dc22a7c49d048a21a42a785f295831ac436187bc955b2ab47bc85231f852abe323959d29b12ab629085271ef9287e36c87bc8ec71d8c2648556893b1d6c24e822f0cde156c4a88557159a132450f873b0ab64cba520c6e50949287e247822f1f7a1b7c3958bae8b33123c36f94a4893b1694117866f0ce2156c3ad89510aae123c27e84c9093a129450f85991f7a2b34363943304fe0cbc5208f111e022ab4557830d1e512ab63478609143a5aba520c85b044a19c42ad84950a422b4c34a868f29d619445568ac1142a290456a83352a612b36c488785159916663ad849d0b4a129450f85230b31287e2ad8557099613244a884fd091e08bc33786711432287c3638b93159b1e0412385f0943f19c400b8ae3159a58a4136809b1b51286624787850c121b1c3478ae28b331694c74449d8db208ba238cb9d1f3a14347be422f8ab63f0424e822f143e4c8411b84710b323904158459988e2287c2ad9321047208dc11a822f0d1e193c5ca849d0cde285c56b8adb15b2166250bca19142e16666fa8b9310d259642cc85f09727203443789510fae13f43634ad788e2287c2ad822f0d1e193c328862329d61a542b58c631b7e217e702885b04562154219961f118e27c4417873b265d11c650f822f0ab61a3c327867708e22e4c70c856b1be511c650f855b264209b411a822f0d1e194431194eb172a1a547e0867715ae56ccc338b9b1c4211c46ed8e4d18f6217c60d44718cee08ac11288550f32376463c8c191b4e10cc1e1847095af3f0424e822f143e156c3478651172a19dc2468ad71c4a2e6c2b598dc9c4b287c2ad9321047208bc347864f172a127433787d3143a182c252934d1c492b5e99082390d1e194433b866f1c422b5c3e98a1d0c161664a24886e9c4b3f0424e822f143e156c3478e25264209b47514e258c12375ca4d8e36973b14442918f6e97372e743cc8b9a9beb1ad435c84c91c212e5633b86751c4a2e5470d856b1be9389650f822f0ab61a3c32786751d962e7e5cf8e249d97287c2ad9321046e08bc347864f093a3f042528dd705613a8e75197451edd39067208dd69c9f38fc725c64f0d1d39263ad85509c83169425580552dbe3ee43048e379db616c47d54e2fadbe3ee26ebcf770b5a16cc7d586091f712b1e1fc81b2943f127433b8671143e37e45638af92c723e1c26d8e84975716645d54ac78dee2b1a5d5c7d730812b1e3388677143e37e424e84d12dda375a50fc22f093a19bc338855b143e12445d58599158e2b4cb2c8e110bca132440686c709fa2544124886e9c2359642a8855709fa0914c5686c6958f287c1178bab0b22127456384a515f33ddc26b8f86958f287c1178bab0b321644248849d0ce2132456384fd094a1b1c57c8ae2958f2eac50f822f0b221274252855b0aaa2eac2648a1f0bca08bc248849d0cde19c472e8f7709ba3a143ad8951046e384438982eb27763cdc563880d10dd3846388886f306220326eec6f72ce636a250fca1f1755375e00889671b533ddc26e8e849abb08f4122964f0c41287e117855b19fe287c43488650a96)) (q (ReplayFast.packedGroup 6 0x252446a889f1dba1bc437786ed01aa03bc7f2428f851e3d9c25e8ef5008607042dc8ed90b5a3ea4b328f430d9a016438d935b11ae4c64484829f2a6e003476182f6853f01641238249047209041c883711ea90a3e25e8ef5008607042d68fa92cca3d0c3bd87950d9a1cec241805904ee219c22f846308562094147884711ae236c48489c31e1a3e5cb4f8f190e3610146ee88d5053e35c225ec1c10b5a3ea4b328f430b723b642d98fb70f2a1cec02c824710ce092411c824106f6211c7b384bd1d52595c1068f1906ea10147aa83910ee912f60e085b91db216b47d4837b1ece2094b328f430d9a14c425e8f972d3e3c645cb88ef2c9112f60e085b91db216b47d4837b1ece00f4298882510ce1cec3ca88472cca3d0c3bd86cd0906016413b8247049208e412084610e3202ac7868eb326f24da44e3853706ea1bac378889f1eaa3e14b7680d507223a0c0da808717dd0706366848308be118c6278f192d3a3e5c38c85172cae3aa401e92fd015624f44a38943129222d44e584f91dba14dc0e08ed912f61c6402c82771cba114c6b08f432cca3ea43bc811f0b165cec2fd84bd11aa1e7c0a487c52c2a207c376969a9ac3242413b877b023a235443e82a32a6d0706470805904ee397422993751dea0da47a1877b11aa1bc437786ed1f0a5c04741805d001e049c0e0879f0f4221c440d88232a5626f2627cc4f1afe3ea46b085310a2e14b47548f971f6e399e0268e66989f1c6c3668e5d00b2114c76c8e910a624bf478b8c4f1dea3a8c7a14e919db21c6c36684930906397402c84531d5202c419c804f1e861dec08e8c4f269e145c2968e911f2e3ea476588ad1366074ca624ecb84ee24244bd88d531860d2c789963f0de21bbc20794fb10b64f82627c11d0ef601042418277127a251c4a1890911aa22d462789cb2a6e0d2c37689b302921e7c3d081bd081e0944ba14e918ef6013c38d86cd0906016413b85230a2e14b47d08f971f6e02ec30485050a823e1437888d5115a3a444d94d7f825e35fc29885170a5a3aa47cb8fb70c12170cb3a86bb0b4135fe78b8ef50d9a35fc02c4d619e2e3bd436680591ac235fe76584a31e6a0c3498b9319138235fa765c941138635fe38d93dd06f63d9a6b0cf171dea3a8c7a181270aee1dec38d87950d9a124c241805904ee118c22e8ed90bb201049a7893d128e250c48488d5116a272cc6186ef1366052479c879f2e760a7c1c882510fc635846bf4ea38e361b34249848300b209dc1b4966506723b647d4803d01524bf408f8779127a21f498c88d505425b5a749c5ad0b663ea43048fb69c9f1ad435687128cfb19f4aac4e4d8f160d62723c2450bdd39162ee96d50bb139062e586e50955106620c83589c7f15047a442238b4e088a71bd1af23ae10148f242238daa3e0208cc0473191044e08982230231389e22c81731195389611e84249c4721d40df86351e0d388634495810c09384628b93149c1715b49e04e0587b611da44dc0ff313e226a700c337079e4e926fec3db2f0137d616282c7204937cebb8917c9bbb1dec20283469bb71b3c7b24dd98a52149c86b4dd5824e630a6e5c72b0a1136a612d966c97370cc45cd470f8e121c3c3634da78a4a14647c84da18d7e1ac43a54d85879636543cc8d98975f148c5d74c05980a59526afd25d24ea16bc88e4d5da79614ac29190d29aa33544bcd92c30a3e43926a8d2d521de144c9664ac395864a6a67fd5b3112a5e0263dc4630eba21ba63cc34f076931d636d86f70e2531be43c817530b6609221ac5732b250f5e43a887107ad034e21c80d3086a208412f940898c7016413b846308ba29dc6718c1d853a21f260dc5412e01306601c81df01b13056367933d2fe5303667e8d1d078a351a602c4652d212ebe24992d90a4a14848794baba26a4abc2d792dc9753096c12f8b1297430f7ca7b4b9f8eaa5fe25cec7b1305d2e6e1e0829922f92e5e38d8742972b442484781e3215d2e4e6378e2d0c8238a25b9c05327a52c4602b98d284f309e4054887c95df09dca134697861a1a5a576c5ad1f1651fcb9d4adf8da64e24b9d4ac3a58216b495d4aaf823e16c43bc858c955b624c2ba469781522ab434c8697054f0a9c17b4aad8516291c46b869d26320bda523ce93051528c644a80ff0e05285e32082572939265e0e582690ca6085a316c62d2691262e11a93ba90bf1f4c2f6485b932e262a3b2c4630eca21ba117c3ef27cd08ae37b84cc844b0894117822b093b172c52044718f0a4ff2112c49d0cee19cc56f82251bed08ae2ad868f1621089611786d90ab62c44b658adf093a08bc42d86770456089442a867508e21ad49908b7304da31842ad8b110cde1a5424e822f0f2a216c33b822b044a215442f85911be637f46de8aaf1801217e2ad8b110cde1a5424e822f0f2a216c33b822b044a215433a8dd51c8a30545578e4e88e3156c58896cb0cde1a5424e822f10b619dc115822510aa19d423887830f0a285c6ea8c751462193c42f4a319c8a38fc3ca8aaf2e72305250bc49d175511c62ad8b110cde1a5424e822f0f2a216c33b822b044a215433a932104da09a45b9847115de2bcc5238a31158616445578aec88e3156c33a8855044a08ac33b885b045e12745888b7309224c84119866f101a1b1c238864f0b22285c5568e1a8cdf194434744718ab6) (q (ReplayFast.packedGroup 6 0x3e5c38a8013014a121c0698d6106e63efa08dc0651dea039475480591d864f6a072c0611eea014476c811d00ca3bd401f845f08ba034c1b98fbf0ef63cfc36988d711be237445989cb01ca3eeca3a81bb0b4a59fcb37814a81cb1decb2b8f1900c23dd4028805926ee1c6c7db8211298a03947cb80a5090e3582069c34100c23dd4123824904720904230845d1eaa06c41c48c050dca1ed42554065848e092411c824108c221ac22e837d06f6034a030c247049208e4120846110d61174032811b00c20df4069c36f053901860ee8f4302363b6406980c700c23eecb288f1908be08e41208f670426077c2028c3283bb046c76c80d3018e0194249824708be092411c824108c221ac22e836b2cca0d741b18fbf0bb251847aa81b10ff23d9c1098c7f03be5afc5db411b80c23eec03296511e320dec7b38247049208e412081dc81a701847dd80652ca23c641238249047209040698f67023607761ba8122823701847dd80652ca23c640698f67048e092411c824102360ddc091ce691ea9046e249833900c23eec03280d31d524f1c173838681a7124c19c8f4300ca01847dd8ea900b2091c124823904820df41bd836f03763efc76c85dd1eaa16e479040659dea01847dd811b0086034c0328f4306fe3b6408e96511e32016412382490472090479a82c3061a0a941c883731ea9046e0698ef500ca3d0c02186d500c23eec22f84631ece0774091935b11be227c08d8f192d3a1cb41848f97014a3cd428c80d502160a7a08dd35b11ae242498c80a9080a0be434f93f50d423ea47cb834b0f0a1704304811b0b41077677a80651e863d9c0308fbb01a6010c2498059048e092411c824108c63aa405895cd1e32101417883791ea9048e7db8ef501a6010c36a8867048214bc9ad98bd2db2237c7d48ed9113e4bfc803861f2d3e3c62069cef500ca3d0c02186d500c23eec72e805908a63efc3bd82f705423d9c1c2838b13ce235c46e93191212272c49580d310321e7409196511e31048e3bd84051bba5014a05834b087210dc1cb83990e3e1c8c189812303ba3c72069c04313ce237c4a288d7263201947a186d500b2034c7c58f972d3e0a8c78c40d38086279c46f889f00c23eec22f84630b4a034c78c969d0e5a0c247cb80a51e6a146406c80d503a6041c53281a91d05034e2d286d50086279c46f894507ae3edc46e892b113e235c484931900ca3d0c3bd8e5d00b2114c05484051bba5014a0593f506960e5c1cc871f0e460c4c7cb812301a63a4c9c742a180ca3d0c7df80430daa01847dd8059048e092411c82412ca23c649ad88d712120a842dc8ed906e23d541c882c52a6e3cd4005869687af16cc7c042f79dea010c36a80611f76124c75480b105ee3d9c0dd8efd06e23edc7cb88c50b66145475342f780c23eec23195cd1e3201947a1877b00861b544f3840511ae237434f931913963ea49fa8f970e565a04b3a8e932d623eda151d8c11e690196b328fa900ca3efc2d6849306720a860308fbb1e2e149414fc76f1f410a767aa81b10ff230120e0c3d11b090196b328fa909260ce436a879506da3b6473b85af06ce3d2c7b34061892607047df80611e860dacb32833906da3bd47d485311db216bc78b406183823efc0308f1900ca23d4487829d1dea0df47b3840500b2091c124823904820e041bb8ed91eaa04741c88344853b019498c88d71e2901960308f1903823efc0328ef505360df47b3429b8e3601642028ec680cb019406380611e321b342498285008602c49ad88dd12560a6c0e9820b041a3d9c7db8405224d0a6e0308f190d9a010c9ad88db138601940638493050a02c402681c11f7e0a6c78694c51f2d0a6e1bf8f67080a20a434f93f51f6e3ea47cb860925fd01960308f191d52019477a85310e361b3499e937480cb3aa401e853100c23c640e08fbf00ca0df47b381df07023b62147c30d2ef9019602c964b11324c6476196d680c307047df86cd08be08e412084632d3a3e5c28b80611ece0a6c03296571d520a3c109429b807a595c754406580c23d9c231845f2d3a3e5c28b81c11f7e1b3403296571d520a3e14783811de90a3e055871926ea537446b88df1292227c27c80d90bee10c497f869f1f5101960308f6708c6117cb4e8f971db20474b2b85170e323aa405581df01b2226444e88a1129222c44e484f902963c347e285f70b4a20643358fb680c3118c22f969d1f2e145c0e08fbf0d9a120c02c827708c2595c754803d01560a3c76c811d00c20a7c4208fb703c216d46258c531f160a74a60406183823efc231845f2d3a3e5c02c96571d520a3c76c82a10a2e3974123824908a608e412081d306e63d541c882f707220474055803d0a2e1c64366848304ee036444c889d114224244a488d510fa22c448e89c9068a13e476e88010efa0194030829b02863c340e18755032e0f5ca0442a188c6117cb4e828f1db20474b2b8ea91f2e145c02c86f11f0a12f415182a105ed12f6231845f2d3a3e5c055803d0a2e1c64366848300b209dc007894712d2128c9c684f91dba16947d485f70a6e616418142f788c2118c6b7429f88be1174228428f83820dfc7df41c18d9a120c02c82771cba117c2298463038216b47d496651e861dec25e8ef500860a3c78c969d2cae3e5c75487190a2e02ac6ed937529ba235c46f881b103e) (ReplayFast.packedGroup 6 0x6072748c42f2b713a0e3a995ad1e7939de009981a9ceb20dc4374d75abfe19b2464c8c91aea0ccc5b54e6981425ef4b5d4e5db13e1682720ccb7066a328a657ccaf165d38fe33495210cd937763b886f728ad376eb1496ec9b5b1bfc3ef96729b334a9496b85b9225d3636aa1950a9b0b10bcb114d7f8dfe1f4cb394d798c16205a309c49509c1176e30985da9ae31d6cbed47278e4e1ca443747e58fca5f8c29490d29adf05cc1e595ee995f32e419a8ca499032a84c0c4c7f8f0a0e2a462c8c508f9318e1ef941298af501c363872d2639314e1a68450989f1f543d74c4d9936323461297ad193d312ead68aa502560ca2624d16122da16bc87c4c1d8f0a16823d6c0bd017e1ce2376c0f90dd91e8e3d187ad0d8d2fbe132984503612efe11b81b0976f56b40954b978b2a17625afd0eb0b5a43c224fc525007a127a5aed4810f412996304866893932724199833116dd27266bc833716bd240e336866911e718242ec46ef8e5a1bba478c0ab01a923be368947c91930cdc1988b5c918b08dc196434f869e4d7244cc15b26dd219eb0883828fcf464c18691c08eeb324468e833716911c8e3ba87228fcb1484bee477d8efa1f9489b837b25291f961c0837d223d1df68b9915f06fe43e23bac50d0a324392391d2c30a4a437a38fc4051dfe0be2377cfef060602f419646ed8a022542374c4671a411a5e36a931e8bf705d4bd7961489ab1d6c26a44cb8fa617c225ec72d2afd114eb148573046e2544395932e886f10dc2298b2701162c1a229c089010e2f0a21bcc8f168e02145e943d78fbe5f2a19cc6090f210c46bea8b4685ef23c4481833a81cf1b9c07342f1849a0ee40d580a085cb1ccc307850885bf1c2cc4642a59e7652b428242a3817e151428242a18c1e604a14fc2bd282a01d498e429d808e01c416f82e32952027ca3487128537173425341dd9d8215044b3801100265a5426841c18a8213420ddc6090b41065e155832c83271f54c404123869a50c208dc1732d7a5e72072c75b0996155a069c2eb24d902be28a851b255d019618696d680c301641238249047209040328f432cca3ea40308fb7015e3d9c0698ed906d20d7c1b68ef51eaa3efc16288c90da6275c470828881a702bc7b380611f6e01947a196651f52219c11c82410276078c2d5821701a63bd41b58fbf1092175c64040d380ca3d0cb328fa900c23edc2d580af1ece078c08f8059048e092411c8241007e052c45888b311ba27544648fbf06c23d541629620815f09040328f432cca219c030861d1f6e08e43488fa900b2091c124846110d611741b1836706ca0d6c77a8fbf1db2175c7aa87f90da600fc2d4811f058a2b7cb219341103218d432081c11ca901860328f432cca3ea472e8059048e092411c824108c2118c22e81231f7e1de40308f6706c60d941ad8ef51db23d54369803f0b62047c162828b15be590c9a088dd0326065c14689cb0b1a1e7c3fe81bf0fce1f941e583d11ada0c4479a406182463efc0328f432cca3ea40308f75048e092411c824108c221ac22e80af1f7620940dd8ed901a63bd41ae829c81a71de42d880e4815f048c06980611eea10ac0328f432cca3ea47df8e5d1f1e3b6408d8ef5071a1b4c01f89e7077e02ba08dcee91e3201947a18247049208e4120811a81a7034c21581231f7e01947a196651f5201847ba8247049208e4120846110d6117475481dd1f763e3c76c8213023e00e40ef8f53115a22c446e89e71dea0d74b288f550ff206c478c8bbf0152318a0eec1231f7e01947a196651f5201847ba8ef91db206eeb5c86ad2935048e0328f4300c23dd422f84610f0e0d6400a8e4082370d7409140e58da600fc3d0963b26b5034e0328f432cca3ea472e8247049208e412080d31eaa0d841ae835f1f7e3bd476c86d3007e02bc9ad40d388c2117467c84671e6901960308f7501a63bd437480e52936016411c8241048e09240698ef501ca0dd47aa839110d60e043fc8fbf00ca3d9c0308f750916219c22f846108ba3edc42488271b5a36646c683d1079e10b45f78caf038a315a072c0651ece016413b886708be08e4120846108c63b6408e811b1f6e085c0f181bb1e325a74b2896571f2e3eec4258ea9090e02ac414803901ca315c6268c1d113106ee02c845f08c606ea08dced9023a01847ba80d31dea1ba40328f6700b2046cb2b966725da3c647df85a50b7e10143bd8fa906962444486898311e63c4c14d85f71f765a047cb930f1e69046e76c80d31dea01947b3834100c23dd411c82411d52084c0ef811b070e4fac1728f352ca63a0a0ddcf35080a0c34624411b9db201947b38ea903be08e4120821301a63bd402c8247049211841bb8f55072230c2072c0ab03ca147406c40d380ca3d9c0308f7508be118c0698f192ca25a74181965706023eec7cb87151d52004c367851f0076537473a88251f6e39047df40d380ca3d9c02c845f08c610147618ce080cb08e41208247049201941b88f5506fe01847ba886b0ff2118422e8c0502c658d2032c0611eea039475480d31f761b840328485090e3e147cb872b0e9638fc54388431f4214a47db406581ca3aa40328ef501a63eecb288f19015201847ba86e11db2047401f8059300658e474140d381ca3aa40328ef51db200fc02c845f08c64dd436788d702363c64b4e83030602)))) (q (q (ReplayFast.packedGroup 6 0x34543b792af0e32296e3678f0894b31c44165c48b0476419c54686af0d6e296416882d50596458492e919b1e6a0f843894a5994b602be0578a590d6e12342458a7d0d5e02bc389823b20ce2a3416882d505965cc492e919b07c23cd2057c23b0916123c94f848d14fa34543b781f10a3e434c0138019015e4a0c561947b01bd02be11d848b091e4a7c2468a7d1a2a1dbc0f8851f21a602bc6a9821130bd2b0e53c848d091629f4160848f04764a7c68a876f03e21c64833929b09224aac546848108ce497417382e12e62466c13a80350d9e1bc414588d711aa1de43bf92b106c2491a52fc6f1148d29762d78b5f06fe425211dc23b14f928ce29890de8477122c246848f09223454519823b09b200dc95b92bb0ede07c44418ac30b5e0e0489448e788563d0a11dca3304760b04a36423b891a41c4519849104760b7479a946b1d9a3c8452f84af14b908ee2479077091a41c411d848b1a2a404452488e713861dbc0f88a9b8d9a3892519c23b091a122c5469731153628cc0f48eaf09b2404452488e311ae3a32757ca3309161234771973094672a6c245848d1a2a1abc24784911466623c3fb876f03e23abc26c92b71586220a757c48f092241f483b9737210d28ce245848d2e621b5454d8d15151a123c519907720920b3c14588db13861dbc0f88e258e323aba519c48b091a5cc468a8a8d091e28ca11dc48d09163454546848f1e925cc411d8a3389b20b4471292b68477122c2468f492e621b5454d8a33071e2a3401086b7092241f481f877f1ea20af415f82c105c208ec145904908ce0f141e188dd20b24e544e58ff506fe3bc48434f51892241f4093877f091e41dc246907104ea2a3435e848103d24044145806911ae21f44718909016602ac079834b203e3f7418584032d453d26519838f1e6a3d24173946c9e9312347a484d92492498c1c8919c9e9340fc824839120213cd601086b705ba0af2519ca8d0916123451984d91e6a5cc41b1835d20b241247a1c46708f229e279ac48f1466136483b8491091a122c68a8f3506c20d7c7f68f170a2e3d0a79ac0430daa124451984d920fa12342458d15151a4124167828b11ba272c79a836d06ca421c82c85ad0ef24e9c7a1c76f03e13cd602186d5151a28cc26c9049059e0a2c46f894511660a142479077092241f41c7802b0d820d64a83848b091a3fd4a0f9395023e128c1e1814b0a2a145c53c81d31aa607c4a4697eb0cd128ce246848b1a2a2a342479071256e28ccb9882d11c4928ce2469071091612441b5835d06d250fc5619263036644a40cc8a329dc72a342469071233a0b2c24792b709163454712c76f257e1c6428b8eb495570d341db83b510c6389254dc03700864022546c48b091a5c8c53ec0270056008400c8a7c92971b344a541e9ae960b0c0f44a898daa0a2a538c7bf0f8a60fc56e4a6d8916123c248929f0b5a4b22528d20d0a2e4872526c8630ff1292637895a89487122c2488a37a8c24ac489b85af25bd28ae43188469447189cbff4a118f762132362c6511e9508ee53c8ee304761b141c78a110c463c8401086b71456624cbb28a4914a22934130856710e61a244d688bb1e6a0af451b932b148608dc51183f12775290ebfd8a429457112c01086b708fa60f411b98a08d8b08ec53c8a2b0d8928f645389af0d1128ae1ed80270d7a1d7423c93bb087a08dc7a446c5aeca28f2125c3ab057908ee53c8ee3047628441298f210d821abc35e86b7151a2aac33b80ef0496568453697793066159ca9d89b50d8a389c1fd8a2a8d8b123c24881bf037a2a6ca838a70849728440e9802700320374311824b01a22a22125ca5928da3c8454680ef1556094c36086af0d7a1adc12598933066159c4399529010a0b2c1688a2b2132318c362424b9e422a3455586c10d5e1af435b95c9312660ca11dc1d314f23b8c01386bd04764eec23c823708820c1ca57423bb07a009c35e848f092208ec23e844110760c1c12598e1295d08ee3ae8463046e08ec7a8932b10de0eac3624e05846611da133c26708923812771ca791e863b8a226c267089a11da7a1d3e30d5e009c35e848b0032123c070874b1e853b8e53c80270032037c7714f51804e1af4432880b1e930c1c98e4ee39e923cd4c578f4b00421adc7a8824b08822bec23c847d1dc65ff2125c02b0042009c35e86b7312a0c1c0e882bd295e08dc125824527760eac1924f51804e1af44058839060e3ce423e4f4b891e12447a84f498916123c7a1d2e915113cd67908f350d5e1af4c1e874a9e7308dca574f358eba2ab43b84afb88825154a0d4a4b9496191c3208afa9497292c31c8a4c9e431d9c790498f895e263ca814f21891a123c07f85589e3b08f411a82169e331f4cc1f4f15a5b64ab42d692e29e0f12342488eff830217ba77ec1cb2b5d3bd607f931a9dd309940ad821695db1b445764ed987ce11e2765c3e70faa0ee411a92a89d8f1f141e895fd28561faa761c2670892085a626d7bf18993a0e97c95ac9cd35d5c1c642f19cd20bc47414ec187be0282178cd711cd2118c83692f91b5a0bc44374a3184ca5762178d2f91b5a35c4518873505e13a0ead697009cef2d1c19b8d1a85e335c45188e8308c641b41784a31a7d228c498e42f194624be40c58e77060e107420f82f09d4f30d419b8b189d470114c0d4e9384ca) (q (ReplayFast.packedGroup 6 0xcd4015d41314f1003e33a86730b1d002622c845507a90016111862314fa00ac240848b0032123424784911eee3dcc94d929f2556458411d85a50bf204ec00285fd0af215fc2c0800921a600ec055829d1226239c9ad800f24ba019c03188df09da227c06c80d503a6094c0b58891118248340f5830988562a3214ec0af0d821abc24586b70d9e1b4c95792b106da5abc1bc9247053a3c643f9925d23360edc1c88ab6801f00ec13a88e726b612e4afd40098bf2296411140058bf2088c24591610476169413a84912556123c94f848d253629f4057802b090212dc95786cf0e32001400480030076434c106984d034617bc24c800f11a2260c445858f095e13ea007c7790efe131a004c48b14fa458425b92af0d9e17e4111823b0902123494d848f253e124495580050e321694057802b001e4d6c00480ab11ae434c106984d034617bc24c830909361de4263d24706da4ac2002c7190d9e0034002858326b60c2446b84b1129213ea25bc5f90446122c8b0823b0b4a1244955848f253e123494d802b00321af425b8a5921a600ec2bd86990d3a1a849ad88d711be21fc4bd889f0b1e002c26384eb01b2074c56e8f0702d515ee2459161044608ec2fc8a5921a600ec35e827509224aac247929f091a4a6c53e8481001e049c2c1924706da4ac4369935b11ae252446a84b109f512de11185f90d7a122c8b0823b0b4a09d424892ab091e4a7c246929b14fa02bc360802b0d5e120435b84b5095e12dc2be857b11a613ec0078969111600ec44788d121a61b4c10692b1309a0db41bc829d2d5e063c923925d23361f8c75e46bd8916123c94f8027003202ac35e48d38916123c94f80270902006434c88e70d7b4dfc86945f98446122c11d8a430bf24abc41e98ae801f09d435e84b3095e003c43e898511ae234a35ec27509f61af44b48965096e238498988d39d1e163a35ec00f12d213ea2fcc23b1486122c8b08fdf0b4a123c94f86c10d5e1b3c38c935b11b6270c2fc87bd10321cf22fcca7d0916123c94f84912556458411d8fdf1486120478c849906121dfc923836106ce357c2fc92828933122c246929b015e12c425a86f115e2466c7908a5a8477122c46992b104760d048b0822314fa02bc36086af0d6e126436792af0d7a173c14e96af23360de43f9925d076e0e4455a46bd8922122c955812704ea02bc01080191fbe449435e88ad11ae0524b10818f0582027a35ec49109164aac093877f091e4a7c246929b004e1af4240890912f60d2c2c58403096e21f4059830723911266248848b255608ec093877f22c209d4247929f091a4a6c53e848109323f7c9ad88d712f63c4c2c584b5096e23a446a44998916234c958823b0682123494d80af0d5e1adc489925d053a45848cd97852d321262469c49109164aac11d834122c2123c94f848d253629f405786af09021adc36988d3224a244c92e8a4b05120a74bc24a4b8922122c9558341015e1abc35b88d7121237541c8829d2335244e0578021003206a404d48e784ea244a11dc48b090229f4246929b091e4a7c24892ab22c2491c47392b111a608ec8924913807602acaa4423b89160d941af823a91a71de43698275007e3cfc08f88d711c225ec2c5858d096a12dc46988e989e221f2473c48b06c20d9c11dd25d091608ec90645f991ce4832184c2750d9e1c64afd935a844702bc010848b0032123c2488309013a0b04111929f255645842fc89130922122c955848d2536006401080af013a0b0404d85a90b564ac489281a925ee0db492382e3233612641c888e9121e375224dc90904ea124424592ab091e4a7c240877f024e23541a5887d0e321c9420180ab15ed126603486f105520e441b692468447006453e8021015e0274160809b0612122c2468491044650942d385b30b6a126424d92bb25be44c4561828b11ae238c17191a500d21bc4154839106da4932111c019004202bc04e82c10612123c2488223259245b428a8ace8447006401080af013a0b041848027091e292c8b486d500860a2c46f894504465bc486f4a4b94960c22567c6d51e35292e0108019015e026c2fc8a4b0922122c56749139496174c2ea836d06fe491c9418f130efe049c4c2891311c20d2c14382890806101401d86cf15ef472486984bd255d292e57b8f4b2b5e3bf457e82330d22292a567c1630ba90c268b7848b255a010c36a848d257a02bc01080270d7a006404d809d05820bac171828b24ee48dc8d388d700d21bc452388e30616345c15483090722493c20b8a8d25212afe39197d9253e144c86942cbabce0b2c94f851f21a529165728795148a10ac247849110822bac3348a172a0e1ffc55f4ac3815e124493a81a922612a36233961314f1296e171946a94b3009c00c937e9467123c24892c90b5e44aa165c517146508ee1df848b1e864a0a057c0af159e122c247823b253e123468a876f255e1c6416582c1015e419c24892ab2536120452d916105ba466c13b86f114b24ac43bc86cb26f5296611d848b091a0b2c83380af058234543b792af091e4a7c38c8a5b22c20b748cd8a8d2536296440c87411382238c524839106d6491a52cca8d14b20b2c245823b20ce1b0435786bd0d6e1ef41c09849307206648924a5b806a296a546c2cb058202bc245823b20ce123c94f848d24ba0b9c8b0803514fa) (ReplayFast.packedGroup 6 0xffc1c183850f6a6362447d447013e28d2445c18130cd216e11b93ba87330a0c14091db080a46ca1cbc40f072e0e64a04482f88563ba2416c0ef2c1920ae0ad838290031904a6747eb885e29ba3e4ca39085a29ba3bec0ef0d6d1d86044808b140d186635880170ca22024974861930d221123a8c42f08e51c86531871d84fe0a049f444818f9a1202090c673037e094c09046c5804a1afc00b85733136141c3e441258c6a0492360c98b076911363dd844d08f663622afc1cf0abd1af61418281088a5132197c761065d1ade43c960c8d5f218c21e8e0508491a96257896d131214fc42e971c8937126cb0146a38f8e05cc45d891713ba0674bce87eb027657e234ec6f905c6508a34dc42508421cd48394699b04a50acb0a462d9e7e00fc99f4603a44a48b488689fd229d17f625381ae8bf3012c04e458f90ea3d7423745878b0e5fa490f850d241d161e90d92290a2a48222c1cdbb0ade2daa2c0c005101e204cc59457f8de22bba2becb9528c515ee2b997388ac7095c12a825316e9157e1418281102a10a227dc25504a6284a27cc2570c7e15b4068952889ef001412280f901fa06d408c81b089eb42cc9038531244113c60cc903289d71b4425044c78eaa27ca25cc637273112de43d955088d31f3423444b39bea37ca258d50b2962266a24fc8651091126e982899a88ab11540df8f2289331f1c1e287ea892348f4708921e891f218c424448d877e5232245c7ff04c63a42240c46910b618b2235c26310ee0f44c1544698af25eea1ecc55f14450f5606890d087430f249a24395a91e1a1a1a5c34d070507be3aa81ee861f158ca5c411191460442184c4432b550aa61a6838680c71dfc031429d84ca084c121c23d036108ee43a960c844712bca8541ebacf211ca09ec4e913dd04963fe88751059048606888ce81d7090c43740d996be434a06ac0d5059e0b248a040d5a2a60b148c440af8daa5dda04fc7d5076d019e1c88dd512164c2c5244005800a58cc0574063824e00ae202834b260e4fd2010c4d70a72127c4af8edc80331b4436592ae801327dc28b931915a9001605780210032124411180050012018c01582c10136063c033927522ba430c52c939501b1019e17580ae80c7002400280af00421abc24586b70032123c248806322d2457428c82eb013e1c4c0d487f7189250fc56d4063815e008400c809b001202bc0108019091e018cc67926680c702bc010801900c60b0404e40638156001428c8067007a02bc01080191512235c46f88e3113e035404e83f500320084057809d00120b8c8f8919300c603ca06cc2eb2239019e00480af0042006424698cf24c5002605780210032002404d400d823e609a004c005001200340c78223015e12342489153245e485c36a804300560b04171828b2312235c46f80690de2238c4a282a90722477c9ca911106da296491d90b70b5a3e2a015c0af0042006404e4027808600aa006c48f243900261df830901d60024006869b01d6001402182cf0516235c46f889f128a1a6c0028a7d091a12440139289251e135c3bc877f251a4a549218067094616bc1b6911e80cf145c3b79292804f1a6c0028223004e0484251402792921a9435080050446188c53e8027090200642468491092a019c95d938521d602ac27b84f901b2035425981bf1002180c129887d133a04f4a284067892a1a8401380190afe13e4055806681d700141118a7d004e0064246848f256e45a494584d70daa010c16792c305164e1446f894501d6128c5368a3306fe4b3a075c48b091e0492015c5ad15bd002600483bf0612001411180af00421204246800d04ea1b5402182cf0516235c46f894911aa227c4a2802b01d64a2486586f123320b8c4d340eb81d60486013848b0032123c0909385024b1dbc1654121804e006424793850e4503ae01380190946019e9c2849114ba43aa015c0050446188c53e848d0922146405580d901aa13e427b82530aca040c0df84b10ea214fc95d896f271a61aa006c005044629f40138019091a459c8af84d722d600ac9c2909f001a1dbc8b8402b892245b42d785ad0ef9003601e888280130efc18482230d5e1c64392800922be45c47a791448013088c1df83090e321c9400486af09224a3c96e8f4f239d00260c782cf000a010c34c828b11ba247400489cb11ae25ec38e87210e321a7403383bf0612088c3118a7d01d6002c09381250242003424a84ed0b0e19d4015846903d626ec4df89f5122e274c465882f2e763ed41ec83a1061e291a0f5c7cd0f8a0f62006c00d031e001416780430d320a2c46e891d0012235c4a48067077e0c241118f170b0213d433b802b07aa07aa075c18f000a0b3c9ca80430d320a2c46b897b077e0c241118a7d015e08ec78b80eb04da069c1328a43148a447a075c00514fa010c34c82cf0516235c4bd823b1e2e16942d6822311ba2474007802b08d2063c0048067077e0c2436086af03d61efcc1f829d01d60f643f187c50f7a2adcaf1929481d725ec00787190d4612043e683950b1e2bfc2fe84f1105621f44f880eb14350f563df983f15ba29c43e683d8853b1efc5388b9d15cd07ae38e87210e32188c4df89bd13a626c4417946703d62b943628f0715c108ee24a84ed0b1907ae510833515623c8457a84eb15d500ae1df802a80cf0efc235802a80c7))) (q (ReplayFast.packedGroup 6 0xe66002830b0e4251ba1cbc27b2ae10c5e2218fea862b1ad4c214313879655aa0e1c8792f5506e643183bc82370dcc0034029889229d2003c0290236001c39081b907322a745428a0d04c215b4a3d8a75066a3a6a0dcc00702361afc012850729d200a4390827f05022a145458a9909d2470c8cb830d23f1027e54b89b507ae389c5344029872e283404f81b9005219cc0e1825f0e4203b422d828304fe29541898315144e2a8c43c83d1081624dc118817302ea29a41eb8a96805306e4506825f0e420cd404f800702361b0c1418029004a1afc13f8a9928be53a433d865903961e54283882f14aa2a1451383150f762a8c548941907a20c5c21a8c23119d0c5e2b684b883730c5c53a409f941a0c5c1cb8721066606e404f844d15650e662b994ec813f0e64141827f07ae0f7c0dc8317158a19d404f82c10e422834076839708b6007c00b8a2f0132096404281752b4a0a0c1408409080e40521ccc3170372027c506872106660e5c14182811c6d027e08d828304fa0efc04f882b145d027e1df828304fe0f1c1e98ab3013e2b220dcc28304fe0e641df83cd079e223c1df811b050609f40dc838287330e5c50687210666103c9d28933126e24bc48b88a911f60e6c2c79399296a188c063839902364bd4003828304fe1dbcab183bd14d10e66506872106660e641cb458f941a15b4542439b866603b414c831922c6101442e839a889b0a64474442184be228c45388fb126a458c429840a881f046c00394d31539102e19a8474862f001c9f1811a862b001c141827d0f620fdc1c2431382360a0c13e815b1239046e51c8a0d02364f941418281000e5134537831714ea0c4c08d81bf0ce61c8419a825301da001c22d83e3112208c418a892f11fe249c534847308da4e84429839122c50f8e2fb828304fe05b41f18a6907ae0ed454b817507be289a1f1c16d0d8600a40b98179144e2a5c9b1826d0b4258a454085ee862f1c8453a8335000e046c0128017062e03741cb840b14d22a640b9865107c6552a205ca75037a0c5c39083350626094c076845b0506009413f801701ba29a454280d1217a428c74e839108410c5e53a831304a6046c141802504fe005c1eb80dd062e102c18a8675152d102e3908335000e2a6454b86512a9605d41f1ca27150a1b14c5b4397800e0a0c140944d14dd0c5e0038283050251340de8a6e862b1c8419a80ed08b60a0c13f8891125e11cc2368879077e027c551431386260c542168a74862b0a0c1408007289a0c4c3e48abc86274f9408dc7eb05060a04003944d0e4209fc4c18a6f14722a740de82570236244c8bf840f062a0c4c18b8a690b1e29d41f188cb14a90c5e3908313062a19c422d8299072e295443d896e823719c451c825705060a04003944d14de06f4390845b04fa1f24202840b14ea11ec4608a27154621dc22683bf07b629a43e386a302360c5c4dd444d800e0a0c13e8385089a0e0a2c7c6710e42116c141827f10f6534449b892f0462163c4dc4983941a001c39083352dca25bec1e8a748fd7001c3908025002e1fac50680dd12de60f4b72496f94720a04854896581a22a123f5c2830502001ca268a750f9247123b0c93708d91086785846c872721d423995451411001e3b082830502259455480070fd610cc21081c91471001e1c98aa912ca001c36186b10d7e1ae44b783f5307125be1ee83bf04b627fc49983f7154621d413e86a314d10e4e00387110726289c5548965050609f455183d112de0e0c1c28433158205a451c4393800e09fc13e82ed00fe259439086c305061ac435f86b9288e29a4506839301da0cd43888aa3078a1f1c9a286b7153a156cb9c496f8e4209fc1408aa723c925963b08a74923b0fd41c143eb850609fc1f5809e92271c84141827f050246f48ec830d2319242e1128f62800f1d840038a7491d30a0c13f828122ee10148bd40078e42295419880070ec21b0c141827d0d621afc13f86b905022aa453787eb10ea45fc792914b23620a6418a82c514d211bc1eb8937125e2a5c474962704b61f14c1c8193306d23f62748a8a8fd71fac53a48e98e42116c141827f050245fc8d891d905320c54189840d14d2589c118858f8f7e27aa0dcc3cd0782056c51640078ec21c8414182810abe108c21088e90ff606e411981c90b1e2b2c5308abb1602293c19883c10532001c47e86050c662ba247ec7211332267447e89391eb24e9457996291605001e2c78a6111d22aec201872105321d845658331050609f413f8281173645fc89d917722f64fd439280b31d2e23d498c90fd121e235c1bc80072315163e1418281084207242c78a38800f001c4f3458f8ec2163c2198a748d3f1dfc756869e8b1f1c84485858f05322952485c8e914d1163e13f827d227a0a0c14091790842072421187fb0abe100c3b087212db629d452a8a9914720f0431a82551c46163c446803b0da64f64b2348e9850609fc14084230842218cbcf4761922a1d821f1c28304fe0f8c1da8477846a11da3b0c6c30d621afc35c88e90ec2295404483928ec31ac435c8a0b142a1d841ff871291d34f9454e8aa910e61c84b7287210d861ac435f86b9141a0e4c07682610ade234eb18811691a321cc34548cf87ae2ae2465c01f04fa09fc00b9479229645fc04c82c7204d0b36166914091836224141827d07e6) (q (ReplayFast.packedGroup 6 0x221c4fd4017802e043c3908a0d066603b4012809f0a6e001c2158283050228145548a6f0892110c21e8673147228fc53a888f0c6a06fc43a839308aa034406480cf03d624dc498892d13a65384a51812511ee16c43bc91ad072e05da00bc10f0e42283419980250582001c13e827f080600a40e98451002e01fc04283e311d20fc414c84b32275005e390810f141a0ccc014801703a6001c012840308a20b0400f827f01ba0a64806809907e209ac8be83c915450376390810f141a0ccc014801703a6001c012840308a20b0400f827d04fe23a4534818f07b60264b96402981ba00a451c40dd821e28340c88721066601fc04280dd053223a206ec007050609f413f917b227637cc08d837101ba23a20c8c007004a100c2328451021e1c84506833305820a0c00f827d04fe005c0c8917b2276403404c818f02b623a487e8b9b0686046c316918a8323043c3908a0d06660b0400f827d002e0a640f38fff032202620f3c10f0e420a64506825f06660b04003842b0506007c1408017058a11b449b81910132404c811840d03d906460c788e881bb462c87e83430c5900960128007089e28e2012c007089613ec5068819032222a401281d3002e037408782c10b1e1c8413e827f01da25940f341ed8e4203b4454845b050609fc14c82c711d229a408b83d7044a56dc54b41e7a13653f48504191821e0b042c78937141a001c2158913297e11b41e088e8821f28340038a8b089e28e452a88fd000e2a2c22586bd089e244c51f8a890e4203b421586c30d621afc35c8a6f037a043c47f8927126e11cc236884f10a621e4208831b306e0e441f58a68821f1af453781bd000e112c2278a3f004a005c06e809f000e10ac36186b10d7e1ae4087983310f6382c542410f8ae6259445488c70e4203b4003842b08b607b40f3810f081e188c1188693032209b45134a3f84be094c51f4a8b91fa2aa2544c721066a244e003891314e923f652a87211512283419a88fd14e900a601480069513295454488191b424cbc04f4a89813e28342b988fd000e10ac36186b10d7e1ae454298330c3229d247ec01f04fa09fc00b83fb07de026c17648c18a66484230cc56d0c7a533a2afc7d30ff10f8e513808514a90456130811484e718d4546409f9516283404f8561150904862c885ee813f283404f83e3024209cc54e8a390892001c21587210c5629d419a94ce84e7027c139444994de157c54c4273800e10f4537409f87c60484139858f141a1c8422d828304fe03b419a8a3915162a7453a8253037a19dc38883fb1546289c43b973f2b8a027a139c3e3024228342248a9d04e628e450295408893048454e86191226001a1f1c00708920f8c0908a9d0c33001c2158f6d14e90f8e3908ac115862832090c8c111fa0f8c0128a890d7e141cbca872108b6283451c8a85153203b409043e38ede005c3588967004a0374544861882430f8c09046198d7e00942838a8509ea2a2c30c84e915312a2635880250d7e005c06e8a890a0e259c3b782cb15092a260038721141a036c19a87712c1229d247eca0d15121c8447e8ac3866a29d247ec8c11512001c35880250d7e005c06e84510abe142c4b38da1150a13d447e8a98951309bcafb9779151125d6ab4813c91832b045068a85151629d446094d3155123063908335000e10ac43a94ff08e624dc498897513a654f4aaa8a990a3e14742af88c114dd2b062248006957b01ec5cc4abb81a24ee22cbc7a70b2e174a55cc7bb0896212255bca3504290c160628737060906e6c3b834d131606e255ac265285e084a559c0fd00592ac61ef94ca954f113c0e586591dd12a46132815b035d0aa622182a8951b06fca51976d2edd0bde17b96d68b1b047c2c64a898d721ac43894a81a342404426e919a94fb1c2c2c0880d03a129e6441916894e320244234a6d8b865072531d2e70d8d222613a8888822303bc0ba80870d4a0442530c64f0d2208d4ae34a5d8df209fc36c933b3122296e39a86c68df71becc274a5990ee097404584e2800b00145f74a4f800a315a3d1c0050f45292e00295b085bf001416f4119800a0462387c0050e1d291e0028af8930300144c0480d800a2032522c0053199290e0029834946b0014ab74a33800a6022517c005301928b6002988c94470014a554a21800a543250dc0053165285600294e294270014b894a0b800a3b42504c00518a9071600281c4940f0014b2c4a01800a57d24ffc0052a4d054e002815293eb00149d149f3800a501a4f8c0052ba927be002959093d70014a4149e7800a51ca4dec005289126ee00293b693730014500499d800a4ad214ac0050529262e002930082f700140bd4983800a4c0a016c00500591b1e00286c692df04ac15296a9313124be4118740923b1decb1e491388962aa2474c6c30d621afc35c8a693072233e141827f07be511a465c24502b606c2075c24101d5102e12f840a8ea321d43a841258866049209ec6310279230643a8d8480431b3401043a18f8e0e82447c4331c4521762ad8bae905f2024add482b970e5fba3f5c0ef29c90c563eb83148f9321eca9740e581fa03920cbc75d032d106609a84188ddb098c5d446c58cf231ea0c1c18318f11a8e2b998b08b1f5b9439044b9817256fa226c75f0dd910d61128fa6881f08947524409844a3e4a1cdc2251f45) (ReplayFast.packedGroup 6 0x368600d8da09e471bec26987d713cd3c8620d83029e3727bca0c4f198b62134a164c2d505924042262c7c709893c2e41d86ae9e1308dc564930c9e0f1f743574efd88c60ca498e80751dc5290e00d8a429de3021c7ee4ee390a60af2768d5832bf909c61388401075209320dfc633037d3b0e1ad84289d7b1ca4757c80f0d8d290e0088a429d5b19f43ed86c69d4b08a427c4e9b8b7243c274bc25d16113a4640986c69d1f500c7ee4793901a1e4a746c04f2ded364647b941895d72bac6c84e639cc644b273ad091212e145c8494d918796364272ec5b90b6e4ab2726c6fb09a11f763ee87d90d8d28c639986ae8e431aec3f042fb86161c8418f82fb146138e637783289c6f1cb43634da180460632578caf12505014e9e980530dba001ca25945d0df238dc52e87d512ca36841c385810e6a20343c788169997007404e44db9996136c82884d7209d136e26d84dd24fd38dea2583e128b93896519884a9b43001c14a8da09c47495c82084dd24a92bce03d8af29c0b1c9c3a54df584ca084a6f9cf7b02953756030824c9ba71d2c40286c6944f1c9c513874a9b9f373c864469b81721a6c1804dcf8216041c82a4701800e08fc11b8a230425092e380824a9b4b0a5c02c878b075e1c9c3634da18f62211a521c01d14853616c5583069adf08fc11b82169aa7081c0fd824c9a2f02e468b935e9a3327a43c5838a8b072da46e2856d0b05345e05c886f03fe01e447e45bd8dbe16f266dc265123d332e943905509b24a02659ca2d0d8528c60bd8a30995306ac0d289f2994706ac0d2824c990351ec0714c6d8ed231b263dc0452ded31e64f980e098db001c38386d711361b1a51aca3504993166096802c98af208c414920498ab0a544224c2382f64dba609d3732c41303e5a28b41078a2d525f7c8690ee12ee601c88b3113e5ba25b0d1ff216e48ec91c8ef9245d0cc65b0833116e924be06d877081e7346407948f1a70624ba10fc10b0076087c4784baf930617ba478c03b11e12ea638c8c14973b030c05f894095cf1f1c5734b99a82255dc3b84b87a3e24574161919296bf456c8f682c323212d7616482cf227d2d6e5ad8b6906622cb253ed4f703261bd4389401f803a007c00d870514f9142e399850a9637064c38986f517412c0e20f830696034b4492591cd251a018c9614aff82c60e1a57ed7e508e9108621087ea8c3f203430f4af986660cdc6bd458188be160435745db8156176a57bd0a5058a430257ac6410c52319a54fca9f0aca15bc66d4af38bd65622578d05909b24a22554c04d0346069c4f98aa901be07cc4474aef8b8a2902575c3c307a23692574d2c72d6a4884286921095cf0a641e4932688430f0414c842095cb15bc25b47ef8f8a21e4a8183c51312276c3f74ae1846e544a56ec46102fe093256dd73f275261f256acbf10f212b2e43b82610112138a564c15102be0e62562c1630f6a2b1c561d63307192b065228cf6957b13f440898e10ab106461a6843d0321073617d81cd2a724c72554c01713e601344ff80de8c1b1794305860d154517f6ac585fc95471abc2d88546954309b454ec18103612a6603c807504992a5e2e18f5a81331de404c4a8daf02167a073c04901cd2a2e368948a951316e44d993ed09d52a160f9824c94eb21dcbc993311add285e060824c8fff1ffc2188a1694df141c28287330c39296e22e8ecb12ca1e2c52d4a69adfa40223c1c7bd0f021e0c3b686ae85131b3c14445b18b622af252ec5b114b91bee2d886fa94c716c45314a558b623202393c5b10e4d28fe2d88e5c946316c45184a278b6239d2002c5b1000928362d88e4c8ecb16c43b24a058b625a924fdc5b1313927d62d8974093e716c455049ef8b62627a4f4c5b1312126762d892ee92d716c4a5b49658b6262e24a0c5b126a124c62d89484922716c4b6848ff8b624e1a3c5c5b10f1523f62d889f491ef16c4af448e98b6227ba463c5b12b19226e2d89552911f16c4a1e43258b620c92437c5b126d921662d892e690a716c4a10484f8b624eb23b3c5b122c91b0e2d8899c8d7f16c499d46bd8b624d3235cc5b1273d1ac62d89354825316c409446af8b6221ba126c5b104991a7e2d8989f2e1d19fe1e78fe88cf328b43fc43d9998e33146518ccd19660f6466546358b622af4268462d9282270c9b8460f80e20b8ca79460585323fe22edd3750076597a014c779005116c67e386790cfe20ac7d2458f802614122c5c6d109b251f229bcb6916362e1229ac531012103c617080f089f74d3c49e8909023a1decb7386d1269e11544a183cb2d5912ce202869e89130bac23bc1a9014111ce369976883db07b46364455a69e0104244444982d23b0a21dcb910c522e2a208d72909bd103e022843b013910366e786291ba50fae00d809c87c7304c60743978c56190471c41bf837e13a429a896b12da265429e88590c09044612c8110872718f49cc43438ece19fc231889a8637183c2ed42c784b64ec213fc1250ff10896439951e83db316462d41eb93d22ee42178bba83cf27cc525419187b61abc23b83b882ef18f4a6641258f661e94363411b84b621e4bc5410f866a0cdc65440dd912a56ca067c77b0d96209438d87a1139e4c64484871e819303e407e8152813f0b9c9f54099823e16bc2c540298daa010c2d68b5c804b1b442d9852d1046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc1cb449990f212622cbc6550b2d3b1e43c8ec69497589452544538eae114a637c3d118dd49fe2dc986493771c744dd4abd84ae4fba3afc75f1579073607b81cca4fb18242df86ab0a12008c35685a0a4e31d243a380170d8d214e14b885291cf121c473526f90ee138a4fac46313e9053601a814c80131b3400448f9890e23e209bc137317d4986132984a940361d45004a0b800e282a63ec337096d31ce6908c95066e2d3206ac0d519211916639864518f932be33492d291932324657525f80264fea92bc101049935766ae92af21de149496a50a5a14a5efa2dbd2ad256216dc8924ff7a3fe48e48ef923b019e46da6c1cff71b05008685691ed23ce47a48f9802123d51ce600b8738a4ab02f40608940a49b4abc9528527255948a634e921fa656329e5648bbe9393272465351f98bb2177432b85a2a3cb16bc917449b8ade126a653ccbd16660cd4653513da27a47b25adcb5b06660cdc6b951db959e4a9220cc38908320e321f5c01307d54766ad395cf2b5a410497c4b9b9b3e2e6c6e6518da3d2479c8a4918d23d9439e296922893ff001c4ff8df49ea3143c96290e70a324a9a287c50f1ea13a5674a873ca3af475c85d94c32169475e8eb92090a6248aa8ebc52b0a4a48428adc2cf20653fde7fb85210a4e4982310d15b0d2e496a30fc62114da187a510d8751441473e9b3873c9fef49c492d852d24dd39464f785f09b0749f492f852324dd333e09a824c99731d5c13fc70504fd32d66568cb91fee0f0c4458bc684ff0b7c13f4c2b9856333c2198cb69963360c6dd4c29830230a4ab64c2da3da479c29290ac985321ac4fd4c27984e32c4219842d1969309e6168c271851191632286491ca10bde18682f6a3874a2c949851725051f963f290ed25a6149495651bd816234628d9c7b7137946c620e838aa35b260c2f84db7885a36da39cc9bd0e71176e28f85daa34f32dc6b982991b1d4696517884698e71a04af08c72a33b23dc51f4c73972618e431d8c72a11f01843b34f51a11e4a847a851999a72465e68d83c519f546563ef956c93cf1d244f382950cf945ee5e9917b1a6d464e38191918dee5e04266518d89ae02428c5c80d137a1aba8bfcbdf1ace0f44693517b9a72164c67d435186a226f2756cead0d5d45e65178766a2ef0cec46c8286a24f001c3b78a33224e1fb28bac569192145a62308e870ee112ee222880b108e212c1b087bb0976073c33251679a6e12dc68d51658eba5f5a8afc389088a0d627a1c0c30a092d7e6808d21173633aa5aecb5f16ba3d0a8a2ca990575450689d91f083d307a4b95513fa2963c5c8fb5093a41a3c5c8a94b87a126355a06ac0d5170d09060e58240a27b479c26b91e8a2774124168915ca26310ccb8d512d879a0f045e65129886234326c5c42d1b152b161fc8ac4958f056c56351278f2a211a886c0610d7d442640486aea1c312dc6b350df90ca212a86bc15502ca00b279ac87910ea35aa120c24101d6072479a419f82ea067a837c4af20dd433e69d8433186d1a96370874b12ce20240098dca833f067c35288b6a193346c1e68bd29ebb218c7ae50bf82be054401650bd8f0e26f2854d7831a520f0468450a5a14a34a41e68be0a14b0f3c1e98bd0a14732345e183c31911404616982c52021428614b82b910a7016442950999a363fa469b40dd81ba0f5a849d80f2f21423e95392a121a942366599456a0e7333c66686411855167e2cf8a368a530e2caee83588a1f14a42878521219d41b62289041869a54026d4c3d11b51366e4f487bc93f727ecc5686c68b2b01048464185830a1652516ca2d0b01360e6c18cc51736366a7a1d14f230a0b148f64961800e1e8c4234725806a583a094c12911ee1762214c451069a10a2286d01f09ba4722261c50d0e4a130a29cc45106b63d0a261c0b30a7225842615015998a36ecb8283c10326366a803c05f00ba46527fdc50721c5061e23086c70fba1e2c0c3457f890a15fa7fcc7350d5d3a669d28e9917b93fde6568cd719a232942638cd49fdb335c7b68cb89fd71ed4520441788be105c35f876707113f96538866c883f11840c587df049a107c3574fc787ae1c0cad94fc586060c0435593569f7f37b46f88c5f0c8237b4a678dba99b32f1c66b8cd915b632e27ddc6f50fc13c1ec518302978307ac5e04d9dadaa50ea047c4dd011d302e291809097d736746058beb078a2fda3c7c78f07093a1e3a38749052a3c1a391c7232419367674383c307a236727dbd8ad057d3ed602090f497f30474a924bed8d9e3fea575d69715d62fb45fc4aeb95d65a4a5dfc245177d3ea636b874a9f4f09143a2832c9f4b0bc4ad9869c9f47570c9954fa185c206ca22ac5b908a93e5ea2780e29f2721dc7fb96009f2308740d94f8f8bca1aba39cc7390d8d3dce7b982ec9d873b0c2284f8581820c1a2cac5950bdd3e0603086ae9efb1b4436a96dd22e93a46214880f901e3a427bdc0bb0ab13dce37c899c9ee327a44f785d89ecf3f74aef90d89ecb14549664813901e204c3874eaf8dee62b235cc45f0d5e1ae47574f6390d6091c2f94f5d8e7229127add25d24da13748244f5980c218d27abc0bb1eab0edc7a4c8631e913d4e8b084d722cd3c8e79186ae9ea314348704f4b86c61b02790c7351e413d2639c87dc9e872054ba64f358e4e205a792c0611e0d) (ReplayFast.packedGroup 6 0x1b8486e48c39f9e01ac81845158a2a4882429c853228921be2f48d9089971dbcb9c447183023ab4289886908e243a215ec4d503650ae60c095b3315a0af206ac28122b60492010c8c3059206cc97789c70e161c1426590d500421dbc3b49307009a5d4c4a892f280430b240d988c321aa4bbc01094af04d65aec382870b16e60ae426a80d5043a47aa123c239048e06d226ac15b01c5132e00b81b303024efc3e984cb0abe08e43c2918b25fd008600b88c30e160b240108461032650c43ea87f9217a2972010c2c911864bdc0d992ef10de09ac00b89c727e200843b684d504ca05640da8a15048e03146ee900889ab0b240d989c7118609ac977886f25ee0084385821d164e30946478c9101a247ac1658f67317639d2010c70b27262e643b8932f060a5aec00d84d50a2208740108cb519894bde00b8181277e132c2af823922b61e1450d52f39936322464b8b27191e263c6494cb190c61f3c39c48c38592230c3b781b3138e056c07193069187230c98182c903662dcc97789c7295e5aec65892f326022c9c61291b72472454c97b90b6a6030b2465892f301c532c698188c305924bbca5796bb138e32c297bc0d10e363052658cc9d191a32241e291f091870b240d992ef138e21bc461876f260d230e16481b325de21bc98189c702764fc465892f325ee4c2c2ad8c9b193a32346478c97164e30943e487c513563e4c4618163192a18ec3cc945b193e5e8464552f7938e5e04ad98c75164e5a1cc5d92f699630b240d992ef10de4c0c4e3930103023abc38986db1962156c64d8c9d191a4e046444cb197de17cc97c932b1cea0c1427a970319614c0698189c72616326c64e8c8d1912325c593855b04be4c02437c281009a02e4b2b817b10dd4c2e4e39307ad0e2c9a981d41305914c061e28104a5ef0b2c64852ef846e527a8a0c72d04fd4356a1887d5310540262ac85749bbb1bdc78c4a8fa95e53ca4e3c2c903662dcc169485b886e40ca39fc27911ad1cf6a9f8abc8593018416486d70ede1da400b873d0e0a09fc97786bb0e561c9c4a88dd90fa62a3a39ec2c90ed21dbc21b92ef1bba41242ab885b21490b260308017086e40cc84280db0e7a4fac9e493d316e6419c7ee80151fea1b3429882c904fe1c5439f89c7128a4bf49a785a50b6a507c843908320fa1afc3058a3e85931cf436e843720664124a2582c921aa323a39ec437210a005c1699009191e326c59386cf051215bc46d89c321aa09fc38a8eb50e7a605431e89ad2106256427284950a62145c64a8fdd20ee1ed4b888e670719435664d8b270ade2f0cbdb90d5193a12b493744f1a3e213c488850d594a6326c52b8bc3164e5edc64e955d10ee26b44ee9793191256cc64b8105214a513cc1d8191184a327ca9f8c8a85a7450486a914105aa0b4a97acf1b20f94bbe21b882b20f54ba627e8668a5cf155c07e94f2a5bf142427a5047a7fe411c8f643c9a2462f841e48bcca5bb244c36342cd859a5c7a27dd23b2ece13ec8ef52db998a2cb42b68ccca5b31f7435c52cd89a6006c96652cb8a2e4b2a966d36b09a54b1eaa686c69aeb17642ee85e51ae94ace21e8478853f1be414f52a7ae221772197c2fd065d4a7636e83630fba0eda8adc7310e6a1afa808c13106b10b4e81982d322a50b3680882cca1bb172c25250d5a2b64022166c2cd20113d4629990849bb3281c2a84c5f9be236ec2198c5e977337246e286291b852176a3888488ecb07845dc452ba5b221746ec92b30a56435226bc4d71ea243743b2432f87320cba940cd212732355a120c2410425437629790dc9a2f08f468b4209841207f4126521b840a07e41265123ae4a0f1c68450d180825222667d239241a148c91341318262333a85dc0e7070539d699596ba9cc739d4731851f0a62448a85cd6d50d7606ea76ac5d90bba39143048ed494631cbc28448c1946242c4460920e946328c4296852f217528c691e8531217113d695384f491e723cc2ee472f8e5e28c2771cee32225273655289cc9dc71824a1d4765a1a2147494e43258eca5cf4192413992ca3b8a096c12d027116762ce8a36a16b1f5494050b3a2a6024490649fb88c21f543934513a9ae27ea288d0b50a22144c85d45118a56144485950b5a16a486c28f922a8a27144c910509180864242867d0cf1a354b1611b8558a5833d8c75652bd8a9e3cea953d2a72ab642ea95dc54f15f610fc33449cd939a1aba953c517254d3a0e74195cea56f43b40ef9132a56b506451b52a78a3e42c28f5d20d216e14c491c51e997aa5d6c648512da95a503c77a50a3a25a428a8f2d20d23ca44427a9cf5322d544b68968cf9078e2f42629c38d18a60e228d8c7352b7e46c41834595807a1652848c03b007e424256dcd4717aa347456d8d448aff44bc87281df251902a63bd811d01521c6c2bf51878b4e4b7a8c0c4331b5d43f687e91810b5e461a8d7d23b241a16cc91b517da296545c8fb44c3a3da479c8be91e9235e130c8f552a18bba176432785a2a51f48ec91b920d0b66424a2cfc5a50b3d4a2643a882ca50f45842989170a5030f9c87d4d17846a084a527d6831a2d087e289821e88430cdc210411b87a2046a088c565022113de11b84f68a1f1c74527414d85a2053226bc55b0a1d130e26b84c28d4b1cac3524fa585c63e92565c56f15952a260208a88872f)) (q (ReplayFast.packedGroup 6 0x282c3b84a33838630c2084d0af23f604248134a1799c60f1466f44d5801206cc26a8008925f06cc004489b9eea3cbc73584dd1eea024477348619a0235641e28d208f1f02f450b46e98ad215ac5a944cd91364b1a1e4c74127060a22188c3111a590dae26684cf0d663aea18ac3c92e31040e9ac90c280130dac004802105da1c1c3888103291a1b5c3b4876f002e0c543749671180a42a4148818308c25e04743915f17ea1d2c9b097e10e56021c2b3822b2fa64074831900f1fb241d4186851919cd1ba6081800900421c44383831506d6523436b87690ede005c3748d15180a1184bc08e8723220a4c3a5936109fa159a374c01717d65d642308e871dd61c8a1b5c0090ede040c18a90471eb62d1a18ac76f29d6038a149c22b09a6006c07e8dcb12a100261b18008811f005c71240098f1e040c0048293011e35742b98c05232647acb388a652151023e1498009011e1e3c0819145009e038405d83150eda1b7474680e3002e5d24a5d820d180a5e047aa836b0b3e294437491c2862b24bc574429380121e3c081829315d60c54bac818305da0a4465a8bf50ae6464cb9197e11a3a0f446a3429380121e3c608411194662112047c08f02061e3c01082ed0526218437394970ae647ac602967121520a44bc0818317ea5f84088833507a233ca088cd231a3e0d440884a6583e23d9c298917490c30a4c04781030f1e15cc2ad86e715d65d64bc0831517aa021c6a08d472b3e34f218acb8f16d60f44586429395ba040a047c8610f1e00843868a65002e2fbc3b8932f05da036c4de91d7062a0a4c68191ed23ce40948f990472306023a532c1032bb6038a430c2c100411f9e78b90008f1f523408146c18a8a09322b3c9511bb203f426943c3976a0f0c61844fb8fa232c2278cc9b096e3232203cc431632159c61d43b7a40a480c411920086fb1cbc9d9410382060d8e388802085931e3c7f542af8e3641120dcc0b51ef5040e27d82c90e0e3d2c3f390a922fe3014081876f0ed2345485e968682070bb41488c0503062fd485496cd002e32d43b6810306f60d8c1be929d076a0edc38a898b15e65c8c0f881b91ece45d48e7853110c106e600b81b91ead040e6028cb50eda0bb4148818317ea5e04854856f0e0e5b3400b8aab0d820abc7b381f115e213c4b9181070206119c1b48e8117a234a46918d0d207e21dc20395c489e31db4030801720e21b1c38a84f122ea041c29888611fea16942d792f4855f5e048c984d30a92150400d82af2a323d22360d0a9018e4b34b918af108ce2f446718d29010e364227dc4fb0ed21dbc16482ed08f2513c3838f4b0fce0d8c3608f971a2a2994b434f9796aa2c1c1e58b4094cb631498498d109a113c68f584f117a913ee16482ed08f20deca2787e730760d8c1be86c11f2e13ec06d87710ab645048ba91cf22f617742ec8a65059643528e7ce9b020e462e7fa85b9210d3a6e74d9094a2f734046ac83cb17b145d6833810721a513ee8f5920d09f644427a5c7e72ce23d2c3b78f9721d1457e00b872d25b21bba87dc091213543a6b438b469e97008417687e721d2156cb38917b1e9611e2874c7e717de59c45e98d39079643ec67d47e780121dbc7ad87e6a097479c87490248fcf00243b787e7208e2d1a3f3c0090ede457c7ad876920964fa43f38ce4a0971b5c00b95cd097a56b4825882b22f5457e00487690ede479c81291ed09ba20acc6880e1009e5c7c1768b2d199a15b45ff514585da0082004c0090dcf412437391f0a2832c1c5aa8b530b262d02004c02100120bb27fcd6571ff255fa004c04f24ba49e48f88e8d01c247043f380bb001143a626e91eca1bb45d464d50d59a8e35145ea859319f91b9e86198532e690dae373836b1ea906e602780170172028c0dc9644a1932d1425b8b5290c300f443050bdaf02464426998d126d542a65a290a396aa0f4458340bf817e0932838c78b13d20e1a826c84714e2604a1a8cc3501a22d12149c01715d60a4c1a883b6a0970bf479287dd083a0eda66eccbd1fd23372589c253162539068af838c8f6f1e9c3db86c69aeb17642f38d749423196c5084b5b96b63902728ceaf0d8e291472850458d9e5a82804c9e9143d3fae1c296b707193e4628b9266801300249334e419c822cb26c8c0ed2ee532d6bc08bef1a2a0eec37b986c94a3294491c4bfd8d9a473c2504bf58eba292a478c6cf11e20a2a5e0d821045527ee96a90e50a664b4a169d661051507ae92e809122b9061e0f58bc117fa10b45fa4021996a005c01082d30dae1c143b4876f291a5ce49908437046e450498e96bb204a428c4fd8186996b008416986d70ede512ca4697392642429421b82371cea4092627d0a92f8d2b76a4b80e285a70b4c36d8f9100420b4c36d93eb291a10dca4994a7043a259ca4b801315ba42948518c4f1fd6314a56ed48d204a41347e896bb0eea14cc28f904b208a193c15242d38042523465a857305a659f49f881b325de091c13681b515ba37745b9817d27a239d41668b99ae4e485a169c021196a15cc00b948d086e2e6485290a308c21f548c995b304fe1cbc6c893c905a65c9c8384b99a91a4094821904d0eea14c428b852d1fa241148258b9901c532d6010948d2e721dc421b80db204a5c0c65a4d91859647a265ad0c9191d2e6632993c4938f50cc44d940e8dc3) (q (ReplayFast.packedGroup 6 0x2d7c64a47e985962e7a37dcf612e45134e37d84d28c2f5e1c87d452b8cca1fa429540eb8ab2030c30b80ea8c8f191c31d8639188d3296b44838c836f3df40db46479ad2191c6214b9f994a33146688cad173e335230bc6170a1145b61b38e90a2cf46648b3515f8f7e5d428aed6411a29453eb59941b219d4526b209722a03f407c4fb90769ecb14b47b2514589fa1b1a8a0c6111e85221e368888689671c6c2594e979a5a34d43188d3a8ddb1bb474b4bfb8dda2fec12c8b7496270944589511785463d0c48f498b810a40ba34fc69f2f9e168a1d4c01713160ea41de4fad9a9230e468e82731a8534465a08b550f8e2a1e5438b0697f71bb474b8bfa8a4314849084a8796a63eb45aa4a839a9230e45a48a83150e344439e8d44a2135aec1cc89f4a1f741a4830851f1fa943b6071820718f143569f48e60a1870aacad650c1aece32d2641d0fb21611036206863d19052c3e12d825f161d3a5e1308e96a17b29547308f40a11b17541bc85d2a0fb29bc30d5075991a327c0bb8c9aa0c716cc2d39234a09730bc1998c24a08f03b407a8b4aa0532d0c5a98b4516ae122c5aa501d846a3942807c6df1b350e761ce8c90a00332446438c8b19265ffc64c421fa4da087c8f84bbb8906121494c4b05960a2eea10fd0c322ba499c10f927a80d701ac83e4ea580c227a2048c7230121378e7528e0a964b01844f746418c8218fc5c84b2196462c8431e8b24990b01848044c83881a189c6f14c7180c2366a085c10b1aca31c4642863119052ec68ba920c975b1f1c13184be887710ec5d69001171910ee5d8843aa00318c45d94fbf818a0a927cbd083020e43b25d8c63d0c4e2ec2743d2310b5a48fa0a9d25502a5219e433838c945b1c2c516439788c23a1a085c3970215376e1368dda8f1b1ca43c64ec188ba4422398c4411dc10c8e398832298b30f7476042838506316271bc2811c6d014eb4180529f1f1da4846461f901a187a7aec8691eb936961418da48f071b643c14f7b8fae50a278acb8f1e293af675e95d69c730cb471c823f2835338e67184b719e1059eb8482452ba1055e0b38157005900a6014914e9b9703445a64a678e5a299ca994da18bd60932294d5eb0a512ede73e80e3088e0d62576d26b24e6499492d8aed218102fe05f8da11b9529f65db830486470c8cc0240bf94fa02fc6e54ced85565e02610c6271841303e13098169413260c60747dd82fe1f745044b6b8b862daa085cced02153d6e32794e69eaf09244368950856f4be477a82b6843f1b4c10f4f55a38e17ba064c0c90aad3d2e38185551961018e8db91ff243a477c031922e975f04bc5d7420180c2244a0fac20103ea223a56ac0152ee90fde1fb8ad49e932acc2ab4f2fa4122b3c8a74f15a3b645aa775c82d18c13b9e030860c8b3b0054023859c948f2acc52385529d7740fc740d24709b24922735c3272d09395e87a8f172215246648c83129c47174c71185a2864f52b419346a9b08e03ec07f84ce864f0c9c38186a92eb938f62e09668805348b4904802924493896522956c821738f43198e568213042c0844cbd83d232f2564cac90659388e8c785dc9bb3421c2d6907c9b9f2edcb4e4db784ae1a2a6c8c15702ce0f526bcc327112935662cd8a36825304a48fc4b6b93de2daa564cac929f1340e899957925c516a690592130b52483a680d4ad1e763bd265ad20d0d2e454a658c753268e5a121d4ca990752495a193d4ad0e0626ec88b83268123453c048920898ff3f9c8149023151240e2616c23f046e084a29bc399263907b60f685372302100c21881ec856f225415b97d700ea1562613c4610e4d2ace07c8ab2962f155c07c8dca826304c45064aeb95d62c5a360d5f10d81303e52285f0835f2e4c0d74c03a2da16b48b94b93840607dc126478d906e1e346bc4b6b8ae2182c7c78b6a971f4b4c96b85b325492dae4f7941c94ab295478a45379b6e37220c3c187184e022c042853694ab2dac2d98a5496d7461c9584b29980633240428b7a8c8b19145c94b0390c621a47564aeb967a10c45944add81a2044a56ac3f9014129f639598da94ab16a4955492f95aa598a430c79118fe16823f4cdcb0cca135a3cdcc5f1f7d108e1a6904110c6108a373c0e302ca07fc63c4635840e07ec52a4535887a0ffa060c0c116050e0638c904486c712544e4400986c600221b4cb5301a2310a123c8772dfe21dc3f44093a3e6479c8a4853521590026049987b0011024e497809306f64512049c6350012504c04986a90e0e29f46274093925e024c3b782470042005c38682ed07021352123c79b01c624bc00481630c6a024ca09876f0042091c38682ed0f060da4a239199181e1b9c7b38af103e2041c2339087104a34aa3cdc0930ede24bc00481630c6a504c01082ed06d2511c4308c0f2332005c38686f70702135407186e722ea125460646e7a3fe48e48ef918924760e444128d0a8c6b024c3b780e30dcd135614a884687ab16c4126863501f200b2049c4d500420b048a2800928260a44497816302b60e041b4815106f6511c5fa80930bfe1e6c60788610216119c61a8c0d0ad612541ea479ba08e388c5a28b19086610b45ab879b1685024e0b19413031e024cb8191988f3729943a38a668127411c8fa8c2d2096479c8128b8316f61e6c049410b9b9e042c0868fd294cb) (ReplayFast.packedGroup 6 0x8e60ba97888443088462287d303b22c6412c8c37010e08e42ad8573187612c42f1964d0d2230d411a823730ce12b4381860d114625b4a85860a8c1b07644cd860b865a30ba258cb1903b21abc362845d1ec630bc61a84ad0961178e11c85730fa6178c38298408bc71fec3118b19047215cc61d8c390ab615dc3058c4109d218044cc88a712e64fcca9e8c2f3126170e3888ea6847328e40ec87d326421a3c50e82390d5e16043c68770844330dc1108b190b8630d47538335185e178c07d80ff0c1a30c47b095b28c1b2c64043811a8bc72c640ec8197065a30c414b89188b872c6411098932ef2412a29fc8ff3129114eb1492fb08a64072110c22106272c64111c56b187108861108b1903de30d41379893185e1d54b148c3a84432c64043825903de30d41108c31062622f4c4988a728ca30ba110c1ef186a088414b8dfc844307bc61a822101da624c617422183de30d412c8087022e228cc4988fb184d07be12c808710f20f44c45960c83b3036c61b81ef188a14fc3ad875d163230ec61781d9176a021c12c93f3114a228c45d898d12da0c4cbd1950b18625e9461f41d98eba30bc3ad8c3b163214fc0f78c45186e036c3a688690c8e310c2e18c3f0f8a12bc111982912e225dc618898d120222ac2f1916304420a5c9f981d9011230922e1c26d0eb21d6c06d886d10ca21a40c0956d2e721a44c208ddb1546038c3b784cf0c1a170c7a18c390bfa13d2323c75d185e1d6c61d8b1903de311461b80db0e9a21a443b96011fc626b44d4808913ba23ec612916307f60a5c61a81d9146514fe29f8c3683df30dc0f7853f880e1d6c61d44078aca2c620f7c1ef188630dc06d874d0eb61d7458c8c3b185e03bc2038bb5010e09649f988a312da088c29f8c3f095a619c11a876d2641101e3b6973883df30dc51c8681080e2ed458c82611b4e188c3ad87570eba30ec6178e6d188e191c4398c3d03de30fcb0c8a1a9cdb1d643ab88650f461da44224da78d02101c5da8da710f609ac61a4da78d02101c5da8b190eb630ec077875d185e098461b874d10d207bcb639761187d14f64458c3e880f310c3ad84070a79309e8b18c2e8a7b063c58c8c3b01de098434080db0e9a30dc0438fe327e621dc45188a7188a25b44d7853d0d0a1c4461c80e30aea14740508fd8880f1d6c2034b6b9886274e5b58c3893570fbcc1e8c4708f221dc31e8b1904c22dac34489ab13a6309c43b8b1904c22dac34489ad13ba2564bde8bb52f2630c41ed93bb046e369c61780ed186e021c27285312ee5369e0cb886a984f10acb11843d18652dae2b68b18872b21dc4398d6a833b09741ca819c8d7f1afc8044595a1221652297c52f2bc91bc6030915a80d31bc40344a618b4a424a297c52f300e4aba4ffd3cd25a9044e9828112922b0efc010489ba82621ae05080208f7b59dc165452f8a5e14b487741c18dee070236fc0db0a6e5aea09ac489241a454c03086df159e42cc09a972306f248ec8d785ad245e1db45b546dfa41a454c03082c103d21b7c91d928f1e2e545c2d69723245e1bf45b546df8db21fdcc47459985ba0082208c64f0b22298434888632f6509063e284af082106163cc98732f6904d6b8190b281631c44383876f000e1b7c36392710f7a166448a80b101c63bd43df872708c6118402c8f751eae0a5c09a82e905da3aa4b768da706222644606913c826b118c16082eb05ce2afc4c8889a81631c1c9388711122a1b7c00386c70e521dbc3de8e370ed2576c0b4813505ce3a5c39382390162031c12041358e0e49c438886df0f7a05a471b80071d7a1dbcaed89150b4a16643b482c105d20e0c0c289bb05da04d41ac978110d6159c4c88f2e90d71c1c93887110dbe1ef40b48e37000e3af43b785990d8e1da41c1818513760bb409a886b184e0d62435c135000e21ac50697810762159c55f80451cf618d40e2809a826b008c00e81351cfa27fc56a418582d20e0c71b80071d7a1b1c7368da50e4e1f845068e6b03093a5e3df8795077e0f741fa82e10fc226ecb628a4f1e4617fc74b90989e471ba491397df12361bb4ba84ef5800e1c1c36387111de90ba616e82e900113bd607187951dea173c26b868f149d3bd677a857f81c6114c55f8b491a5a30e4be9857e9deb038c546c795157e293e5a48d2d1a8e3e4c6a2431f863e293a516c72d05021d6c7568a2d2822601400d8f230ab128b63548ef4925f2a3449746e38e5a0b9ca0b80131fde1b8c1ae875d000e28b4c478e391f513cbe4158f2e99970054665476b8ed6279a8c8c91b0bfe5f7c8c894011449464666f8cf909362d0242ec85d0715463e0368100a30f3dc49505075adf241d28c1c49517610b1e5a28b4116aa0b1c58344cfa7ee09b42d8857304da585c2675181a39e2ec25fcc6d317f145ee2ee878d0bb1321e21b8b27190e446c8195175976a310c6188c45010e5002894c311216d3a9e7538c24a0eb41d464850fb80aa4c42870c65b10993f967f295f3256d3f9688f90cb03c24a422a7d41b0a9e19a27bed7231969146e28d929e9e2701ec0c64d5798863db461a4cd5a1c234a24c1cf1326864462094c5dd1aa6260c0944c57904e315c9204cd1a47a209491f42a7a25234aa034c30d00d20a9a3c4c5e50dfe1e243f04cc59fca1992656c865108d300e6019160973f34847f48d5696bf)))) (q (q (ReplayFast.packedGroup 6 0x30c458c82610336311c46889b5127226b44ee89170306277c25b8c25033f0f14137418388ca30c462380bf176a2c6413081d91d4e060c62283c50f8e126425f8f9f0f2a30f4215842f07ea2bfcb868c3306820d4c148960b052e292a0c1c4650b8505d605f8bb5163209840cd8c4711a226d449c81d903de30d40c18c4507da1f540ba8ea7066a5664617418383de30d405f8bb5163209840cd8c4711a226d449c89a911f61a047008c2507d2067c0c18c2f066a03b43a88c3308462aac17782970631060e1f482ab032e060c78480970731067e05f8bb507d230d40bf8b19085611446ab834d066a067c1da41ef817e318c5da419b817e2ed4110819b18c630d20cdc22103de309458c87c918fa26a41e7899503363112110c1ef184a02fc5da8b19186211ec61a83c118f907be05f8bb507f630d40f784b70d02355c2158b1904c228e43888c45078a30c423088930e0e1c34531927109aa1efc3ca824683df02fc5da83fb186a1f244d689dd16320cd461781e78e22311405f8bb507f630d451c81c318620fa41559707032e1f6438681831e12025c0f3419f855630ba0cdc7d5017e2ed4a1883ed03b225943d7880b101230f46198c410f2218949a498c7187d05d661a80bf176a2c646238751208230ca0b3c0a107b6008205fc0bf1886059c623887316322dac0ba8c4503de066c6128085186e59ec11088eb13523a9c6188921033d08864398225045a54520f7c175188a1c4405f8c4302ce311c4398b6b02ea3114b3d89a912422c6461282ad186a0f1c618819f832230cc0ec896514723b6485a8ecb08561be41a0870b101a4e84620419b84de05d605f8b6b1632310c0b38c47033630fc0ba819f184a07bc1e88221186907be12e8104833f02141e997f4833702fc5b5819b0fbe30c405f85931885066e05f8c430fc62c640c7819b186a30dc4e9808703de45d424d8ea7031630bc1ee9708833702fc5b581d908ba1abc3fd80bf18862c640cd82211849066e05f8c4302ce311c439825d0d1626a44ca808507a65ee4bfa8c31044e067c9a385910aee066a0cfc167188e02fc621825d187a56e41ed842b08f1066e6208d652945059e05f8c4304ba063c0ec881902ce309461b89d301162c641568c35033631148ba887707a62b2c0cf97512e7e5474ab384ad187e1efc42b87c30f8226b44d489af045a089c7668ec111fe25644ee8921132a229c08b8577188230cc27287ed0666181c93f86d111f210520cdc0bf1886274c0b38c2516320ab461a845d03b228e40cd8c3f0fa628bc357419b947202fc62189d302ce309458c82ad186a066c1f38c3704ba08e445d89ad0d0a188c5178ab887cf059c61281d914720f1c61883c3945e25920cfc167184a0f4c05f8c4310ee067cb7780851631059e0b3983d1869059e05f8c4303b228e40b38711188a067c3e4971b135a10ac4ee8707224e2f748b48c30845f1dec08e8df282cf063c0ec8a3907a2059a0cdc0bf18862c640cf819b186a0ab41178c2482cf0f0c622816712c90ab61e68c7c845f08bc137c711188908be0cf80bf188630f40cd8c350f9226d449c89ad13ba21ec58c81d914720f44b8a846b081610ac61f8c2f08c608bc3a3874913ce2c0c156853e845f449c9c94221935630e20cdc19b307a30920cdc19f017e310c61e825d031e0b040cd8c45186e08bc61882212ff508be1f3886a844322ec4d686850c6e30e20cfc0bf16d5066e58c80bf18861194bdc8c312aae0f6c23c4167900a201c38740bf963202fc2468c3702ce30bc07682590336088461f8175010e067a05fc167185e088461f8175186a2c6405f8c37010e570445e88a7096102fe1108c3f017e1e540cd822f188a2c640b38c2f031e0f0c1e68c250f6230dc623808704de24dc45484b18446266a137c1d912ca28e43a88813186508be12d87c507a23a7a0cdc167185e066c61a83351631066e13793e527760dcc05fc167185e2c6405f833520965de461a40bf844230fc0cd8c45017e30f46d48c35091a12c46128221187e02fc61e819b188a36a461a822f2bfa15e46208803188e1e641f7927a845f12c46128221187e02fc61e819b188a36a461a87c51312276cc318c472aae08ba258c221187e02fc61e819b188a36a461a826f02ce30bc58c80ed04b21f1404283d329de22dc45e88bf1312229c4f195fd022e618c2bc855b188e310432886928337066c58c43fd814240ca0cdcc37044602fc0b38c2f186e021c1fe80ed04b2045c452895909ca30f424a8c38817f059c6178221187e05d461b8b1904b203b404380bf188a0c4c1fe8117114a22ec4ac898d2b82066c1df813b0ff21efc27285e1092622e21fecc2f066a412c1fe8c34817f2c64043825902ce30bc1108c3f031e12c419a904b186a11fc22e826f091a5ec42fd8c3b095a15cc3518e49265e193c05f44b182ce30bc58c808701da09641108c3f02ea3cc461a848d033f570461c88bd0ad653220b3c4b1312630d4231818f03b228e40cf83bf07a20f0c62287d52bda1abc0b387350e1d067e1108c3f186e12c458c81752b8222dc4c486a9033e1c44ae78c452f4630ea0cfd893186a2c641108c3f010e096c2ad8573187603bc0cf44b19632624c61a825b044230fc0ba8c251d4e0f3461b95c1116e22f445d8989114e24cc3f58475187621442b998872b9d) (q (ReplayFast.packedGroup 6 0x4263948dd2815f1c8c5bb8c5f0211024605780610ede1b5c00b80910e9609040ec88391f1e20244318805106e1bdc347810d2c664f1c5b993d31a2a177410d801307d214ac6f4410d8ede1b5c048874b00c2090441b868f1372202cc4a8769002e3e3c37b880510c620240ec80af021a345487496811c9220acb8583d8821b005c66580a107d6103c6148a3109ae388c1138d3e812302bc030876f0ed21b5c00b86b30d761cac396872731561f543fa87d3053e11ac010886b03ce159cb1983eb081e5ce4135882b231e39d45ae97e7012102be030876f0dae5b3c588810d0d1e53c432d80210e9602bcc5542418dae005c35e891305be1c4a086d6cf021a1dbc81e96870926018436b8021077e0a1425e94572896244c0f486a5165a2cd459c8b3b1c922a7c43b8241166112f6b67802100c202ba142d6cf0042043481e80610ed21b5c05795b30042005cc55944b1c4a144c96081e9080208d47d38c871e4211f2057c7690dae005c3fa80ae83cf17d4086c0610dee1b5c38980210fea1da400b80afa2f2381204cc1e701320dd42cc8008813301843b78d150dee1da436b8017015e1cb471b89ef13d21e2c04c819f0d523d2c58187931f7d0266ba78d152b9a32c40f48a810132043426e8fdd1bb21494567410d9d424aac92390672562434c143812700ba1b4c46b88e712124a7c7fe84032d3902be3b7974f03ce5c0c68a8327077207a454080990a1a0c3459f97032d0e04340269067015e235c98c9753203d079e030876f2e0634543b4853b2e9e12f419383b9001207a45408099050a15ac08690671fea2b3cbaf85a50b6a421c84187f703cd12f63b78d1500c21bdc3b486d7002e38dc2d696872b9a12f435489f10cf914ee17485bb282e00841b7853a8b770ba437b86d70e2601843b48017064e0ee400487f70fea1d9c2c08727143645ec4f78a3707e62722142c0610ed25c0c36b8d150dee0a147ef85ad0a1a0ee40f48a81061a45da1dcc3270ed21b5c37b8d7919621d4c73582e130de17946d283b88b5b38dc4f78f7113d228dc5a6409980c2005c3b4974f2e061b5c68a86f7095a4a9483d80370daa02bc46b88dd11b64c644bd89050b5a44bc2f0968706760c348e68e3713de27a496892d71b3216ec04c45e180c257348e6830d13ee4b0cb40872b0bee1b1c4f789e90f164b4496b8d99130516b605788d7263241ec09d85ad2d0e0134ae691cd061a27dcba992c28b5b02bc46d890511ae25ec36a803700c20cfcb16833b061a473471b877313de27a43c592d125ae492c2d6963d18de58fa2e1c5b9151516ee3bc811f1162272cb9d81490f3e21c40cc86988b53512c004457985c601c44d3453f994e0cb229eca17123514ee00986e3282113a63048f3a89c332a492f44b1808a4d941f589d912d512366728333168d11ae359872d3149118e24a906688c3592420288f5125610e2011ca31004628fa22ed2cb25c1108ec39973e882b01840e1440baf4210020e1c8330385101ec08884687d35ea46ac436386c62d6a1f3cb890ade38a2174c2e705d10f96a2583c5814200221d8c087165d0b4e36782d28733005c00a801d1cfa2ada1a9c04512d50c662d490631d0d0c4eadf83230d5d0ab66e58d3e852321e4775426f808e06c2116c86f0499089e2d2941914a9086610a83710431088e1d88130844321a46d6855883df086c7f280be83cf20f480741d98db220c43a38769038727a496e419fab5a2a520cdd70b265e20aa0cbc573265d039e073802083070b841254175a92e15d205fc1c302ea30f461b819b187202fc30981e7017f060c62180bf176a065c622857b187630dc25684af0a79065e61c819f187605d461e8c37080e070c24a84e503b2065c05f8bb501c605d461e8183188630dc24a819f187609b451c8957130e079c2578c3f03023d8c77f942d315a17f42bb86230b761e6462395110ed6445c16541e792b627844ae88ab12aa25b458c819f1876060c6218c37080e542c6179893186a1fac0f38c2483b305d461e8c37092a067c61d8407038612b4270895512da542c54a8c2e832f060c62180bf2e722ed20bac0bf176a07bc1108ea707ea02fc5da8b1903de30d41108335185e3a9c0e181d9147205d4136857b2e721a444f58c3901c61dbc3278013004603dc4b793111496065c34e8616844305d40cd80bf176a2c640f78c3504be070c13693630af6311c61b8691187230ec311864f01de4fcc62088a30ffa13a44b689950c0214ec2bb84ad095e3bfc61f41ef83de02fc1fd8bb483df30dc0c18c432eaa0c4c6208c39186e30940e180bf176a15ecc498c3b185e5f042748d8d0c0a12bc6188c3f07ca33fa0bac1751885070e58c8c37011230941378b19186e0224612807f03de070c618807f0306310c05f8bb5163230dc0448c2504da088497841c3817e2ed458c8c37011230941fd8c3510f2097c1e2822308ea24cc4ee81c2844730fc05f8bb51632060c6218c37011230941fd8c35066a30bc3f786a9187615ccae74221817e0fd45da41ef817e2ed40c198511885067e0c18c43017e15ec5da419b9632088c61b41838d0205d65b580bf176a2c64130819b188e21cc46889af136a229c49c81751862060c61781ef07f630d40cf840a83df2c6461780ed184a5f0408b8089186d060e05f8bb503065ef461a418382ea) (ReplayFast.packedGroup 6 0x14366f884d78c5237aa268c5f10bde1bfc26844c3898621dc43c8dc48987384c43d8dc6897b169495a4485a17e56f223fc5a5146e11aeb3a86090d760a8c2d096c311ed117e05d8017008a531c221817b1aa5114e3b38020889b0114ba94443a72e396c036806f1aa5016614b8059261201d403c8d52885335145a4856f1a590b1e1f783dd07ea0b1a213c21b017d0caea57832b0e0e0afa1f1c04d01c10f66b428fb6876f0edc62b8cd0877314b428a430d8e360c3420282f4872f0f8c31e8c20870b0834426437f80c22aa2191c04102964fb42514313a8ee58da158c1b318f60a72149c82b0c0507260e4815b08862b1c1fc8ac28393056c0e4845f04ca005c3fb81b32bba0114b7b9861102625aa05ec0bd06250a1600b88e91429093e027838c849b1544191855284473684357421f8da21e82109c24d084e088c35741e78b42166ca148ccb2c2d02c62b780b0821721e41e783371e0504260f18fe881a7001c3d891a4816321dc04488d2815f4e2c1c64099846e09141374069848a1b9c63c804529f100a65bd8de90ada380a013c091004e0b843b787690dae00a439686ef0e9629f4034868f2642210c1198c6c80d300a439686d70e961dbc0488707002e009c17087690dde27c40308e3713d21e2c4f78a2d2a0e20ac0348a6728223d3c00980b3262233ba034c09100521cb436b874b00c21c1c01382e10ed21bbc71b878b088a38e2014c091013240f401382e127d202bc17382eb00d21c1c38880610ede1da436b8017021239ec07186bd2c824574a7587e113de27a49b088190cf64f8c10f85ff1a5a39245bc8028813302bc048802705d601a4383871100c21dbc3b486d7002e02c408486bd0fc227bc4f480b329e2026487440b1815e024401382e705d601a4383871100c21dbc3b486d7144e1f849b0884321d2026410e8d18815f024401382e705d60b8403487070e220b04030876f0ed21b5c00b80d30c4602bc4f798970d8e38dc4dd872b0e4e1e242f48e491a2a02c4085869529d62afc2ff83111905042e1df83f5049d02c673d863501c502be06986230ed2005c048870700c2279c01382eb077e01a4388876f0dae042c363872b0e5202bc7aa8eff1e3e093c81e938b01621762057c0170dae0244383810b0d8e1ca4395802701a61da403089e705d601a4388876f015e40f410e896700223d8422989510a9a08fc11b94f90cd2084c21581e6849f5a1c68841e787de5a1c16340af80c2005c36b80910e0e042c36387270bd61ca4395802705c238dc4dd80d30ed2279c175876f0162079c34a94eb2642038c1198abf1d862644b8180ae83cf3c7c00b85d906be079c33495070a9a5b844158b0083cf080c0fb8d9082171da400b80910e0e01844f3936081a71dbc3478769002e0244383806113ce009c17580690e221b5c06989ef0d8e1cac39387890bd23924415810b03ce53c468a8b8f1a61079e2c881e7207a5a1c21d92d283cf34542ee86e709ae34b2085c76913de2bbc058c3730161034e01386d701a602cc1bc8373211a40f40f740d38ed2005c048870700c2279c38886d729e2366c52a809129e2009c17580991a6102ce2e9821d0bad009e36b876f004e1a3c99082370ed202cc2ab80d301220b7c11a94eb01c61a5403487070e220b040308a2702161aec7dd850f0bde625c55f837e82171b5c3b780270d1e1da404882df0e0e018400b86c70e9616f412740d38e563d1c337874a816702443b780270d1e0b7c9908237046a01a4383871100c21da436b8017144e1e24059872b0e963944328821e81670ac47a5950e804f024416f806901221c1c38882c100c21dbc3b486d7002e079c08486bd01661f845e089ef0f1627a49b08e49103220ac069916b25a24a9401392d680535f9c01440d38dae087441f40b380c2005c36b80910e0e042435e81e700d21c44160876f0ed22c0c4f3867d0e5a0a14724882b0526042c069903d043a5b3c57781b30165042ea2793bb046654140858cae81a70b040698d151a7234dc5a38d3b19f6466413097470c41034e34e89bb070a034c8e691a1061a14f21c2d7e72332130a1bfc991181a4632149c6d71dfe17bc11e8235048a06249dd850f1ee601fcb679397157e464456d428580c2005c36b80910e0e042435e8b030e5a1da433e89e70f7e079c03487110ede1e2419383b905da5b3cb80807312a21534226823727760a141498d9b21790a4e04885d30baa0dfc0584285802e3c7c33489eb02ae4e5c54685d883cf1b5c04880610ed2005c383872b0d8e27bc4f481e70ede04243a58ead043e165c33d80e3050a29543f28d3e850b1b5c395874b00c21da400b80910e0e1b1c4f4824f8f16210c1c2421f85262c5c7a341e78e5608744b394f10e96004c2eb86550a1102ce10f9687215101a60f380170ed20244383839700c21dbc36b873b02121d2c9b086bd0e2a1cac39687df0ace2f04acb82df00d21a3c23f94eb264208cc21480b3043a1b8462940b3a64208ccaa6824f29d6038c3478623002e15fc55f861f1a86352468e89912dea2232034c2df058220ac14283af244e4ae496191cd234202cc03442df96220ba2142c7df0582489c95c924b22d64b0c8e68485016601a48d082e3076641ec02f803511120474093912f25a2087437396a714da2afc78a41e787ba0242086c44b0801))) (q (ReplayFast.packedGroup 6 0x2c4401280a5005604fc09486371d3a431486384d900b504a65888277004a00cc1b7837521964a0c027888302524a2a052cb1105ce00ac0e986cb015a09dc0128033023a0dbc1bb837504620bbc05286f70145029648496e7071e2c44019811d04f602940ea42ef823a1f8cac78313029108c6456958f02910756862858b218d029602780df2612029405d93d10b76401c43e40a7814e0dbc94640a786de09dc05680250056242c053813f0462027c0ea423189ba016a053c36f04ee02b408e802506ee1b2c019963306ea2c4411886f72b1e052445989d5014d08c658884db11de4a0a066cf6900b71dec01984eb0b864fe440f881b00b624f2015c09f00561c6c06681d586de4a0a094c0bb0a82037c2ba89970a09033e2a093b4819b1b2c056877b04ee09ec24185b9136622b445988d513aa1bac053d6370fc6028e173957280570dbc8e28e8d2195009613b80ad023a58cc243836f06ba0ddc1df8b11019a00ac82f8e731cde1a4c82785b9004a0bbc0538fd30c26028c82981d30a2e0c8a053c5b90082120c3bd811d0a6219bc97e84550646207c40d893d128609440ea890913965b9cb75963702e654d43e38925124e248c48b8231137e0e7c05387171ac10096b198b1106de00ac82780cd06ee417c13b84870d26405c012862d269d0096066836f005658cc80b871b1622413c1bb905f04ee0104056877b004a416c243869306ba148c298851720aa3f4c829804f019e415ca62905f209e16e4241877b1ce209ec0e9820703f6191c4d988ad12f62354b1f86eb0bbe12d478c9050819f013cb19802b06de2c4482780cd06ee417c13b8041015a1dec012905b1ce20dd413e8129298900aeb19837704ee02b40668617210e2c443bd86cb104a00ac02085b924fe033c117821f03a63f344ea804f128a4cb4a62901a805720943bd811d203210140158f6b0d7a41847ea81d30c49185eb19836f06ea185c34a8637084d1a560e980a31f91185eb198377210e033458880ad2c6609dc3bd86cb104a185c4e787a10b72419a30bc0cd162202b4b19848704ee25ec74686171faa3be434a90648c2f20943bd85b9043e19bc4e889c31e1a3f5c79d84e90bee2abc7ed40cd962202b4b19848704ee0dbc1bb908b20ba41a406690210dc649fc4d98827115a22c4844897b12864d3c74686171e7613a42fb8aaf20fd03361bb84872c66422c13b8b1120d216e4056836f20ba101406696eb1fc2244402788b31366074c01594c520f11b8e0e981df01463f8234ac4e90c2e1ac48304413808216e4275422f8072077c11740adac660d7481f835d06ee494c209869506de121c17386dd162202b441286e31d021bdc38984d507f22cf40458b148dc70d741bb92530826209434a808701120dbc24382e70dba2c4437186f71d011b8e38984d507f22f2234ac09f0d2a0d74923469584ee00cc209835d06ee494c1b792430b72209427586a117f9104e1ae848724a104a610380bb0c1259d423582a30d7604a2056c35d06de490a02dca8911de094448496eb037a5b9c08e827b0082120c37184130d2a016c056887c8dc72494370c9dd2f251af667a96ea8d631c6405593dd2ac2306216cc2d925f10bce2dc82f28d5f1abc0f181df21e51abe86681e1252d187e412877b0c3d1aa6044823a8d4b4164843882521091a8e12f87c702151a6656484008d2b389c4f297928d271b2c3689284826f606c09b896a8d0b16dc72e85b525c519ee030888e819b077c01c811d0ef61014066814a85e71b4408e877b05e5191e82f904f151240ea310c0a103564c82275c88709d51836c548b1e804718242a1802284ef09dc243c2e7012109de13b8375226909de1bb8375226e1b2c306882504ee121c32384930c4214c401e80250cde1d044e289cb0f3a1f8c17386dd0e26393c33d467d9b3a444a33dc6f50dee169489b9461226618241f4466f8d961e84a3f92fc8c8f0dd458891248c3f1e844e889c30e81121e1bb8375226e0d74243427786ee0dd489b835d04ee121e3bd911884ef0dd4895837706ea44dc365860d104a1cec31b861f1cc61c643a189c513961e743f189c3090e0d741ba82e70dba1c4ca2586eb136e09dc13d90fe8c430dd431b90948c3f0ddc1ba91370c1a2094310877b0c8e1c6489b90050b4a187a323c375225518d638d86351382602a31ad319121218d231bc2e7279118d63bd871e8c4b013ca62462186ea0d7488c461f8d963a543d046138e6e4af4abf460d86ea0dbc88f460b80ae259a0e1c08f0e1a070c26a46079cee323a301ca4301390a5636382950e4e212a300d27d0b7e12ac0098015217112ce36784b28bfb590c00587248bf704743bd8f7e8493198432c8790805704743bd802a817b092405e45f1919e1f722f5c0610dcd023e013808e8aff08d42bf45e380c223f22f0c0610d61039e1bb80e68bab0fbc9594595892616522decbfb0d021bb212bc257162516ee2438bba8b5b07fc0308a848b43098c607405385ba014a20bc41b082d16762d2859c8b33011452344cd800e13322cbc28114b5135600384d48aff09144374567a7ca4aea2a9c2c1224515362b782612c0a56043fe86290c0114f63d188448a772024a4c452b804e1dc2292c26d30f10c0e18183071f4e1e3a28ac0bf2ec62c9a289c25104a60954584435786ae5e72287d5ad0ae9) (q (ReplayFast.packedGroup 6 0x35da07ac28101ea32ec660898f196d03d619980f4850332fc57c80f585324612045c7710e9a4cbc9c9871116d22d645b680f501160a04b80860f1116064c5b8952316c50a063889393002e1c2c3b889bd16d2015c5ba808b265e2db45ac981105021e94449855f16c6131c5b8428196560fb485082cc81172cac0508b09011641ea02bc771265e1c1438593930e225ce405082bb00ae2cac14082cd804a5c2a02bc71127261c2c382932f0ee20aecb9c80a1059a259c02b970b19190b36388973901420f1416684ad004a5c2c5e28ca1196e32ec0438d8c859b028468a835d196d0aeeb9c80a122ca225415d95b30022259c166835d178a32dc65d8cbf010e41ba1aecd150bfe262c5fb42cd96d22cac5ac8b6d16e22c24257808b1b190a06385973901420f1430582cc824b0184010828106ba456c384812486bb2f9450f957f0cbe038a1a2ce4f143d0d061a08142814f16d4053409f991a533464d405380c21f54449819307da005c1a2835d013e0b6c57087110e16286c9e989bd0e4e00440298a8e813f0d741f68345158a224cc42817f0326005c84087b10f6626f44b281b30e2209fc04f8071134e204433381ee86bb1f541f6988328610d163ea943106ce0fb43fc433d866e2d5a189c15b05390c365f8954b2b0e0a9e05f8d8b054d0be690190af0a6247da16ccc1117423742156c0a119b200ac83d427980c2114a0b5c061008e23a40d3816a849b0184270939082372d241568cfd02360efc13c824d0e2234b46a387c7268a3514c498d1d10f231dc1fa8bd4855b0b6408dc11b0e2209e208dcd47055a2f545a4825904f209340138d2d010e046c68e95a1291a4e4c67e8d450ab6164a08dc2ad17aa09e4126887907a2046c99b8cfd19da350217acd010ae90bcebce849906821e540a142ef87a23e7a16cc3dd04f10ab613c824d055a0b6417682ab052e1c4401383fb169234b467e8d47181a1f1c9a28d452cfa065c6a08d3d290e540a16cc27905c60b62173c06104ca28d216cd21f04990ab616f827984f2324213dc6db289509e63ba889b0eea5ef413d827916922f546a2808514ea0f6c67e41eba27607aa13dc24d31261dd213cc77504f235246a3826b049a1d743858705312609ec1568c9117aa10dc6a28cfd078e5fda156c75d2552165c79c427d804e4e4a13dc55b105652b42cb8e8284f31dd46a3824d00c209ac38e875d22f221aa13bd765017d09361ce824d132260f46a4424d932209341ce97791a8909361ce868110322644bb285d5150508c68b591710a8229e2117c0610e0e009c00b88590385087eb6785cb0d1e009cb438b49168e2d4c2b489fa83cb15f421341e38db61c4a0edc75b0a55075e2a0836a83ab42c40ef91f6830f230403084f50d82475a0a5c06118f1000e20286cf10521c6c21c892912564c6446e82f900064d6a0a4d16d08a1050e1c58025070d04feae78305049904a63ad95cf25cd03367708d84815b3fc446b40a78b6644da052c4d91aa9028e15680be813f0994aa7405b8a262c745824033806602fa015c2c1005500ce3579121212e079489c402b97fe02240458b0c804b027c01280a301490096173805b005609dc0128033015a121c1b783770da216e409484dd019a49fc2fd81e303b6075c043808b01062ccc5978b3d014e213432a90e101a6211c59b8b3916761fec27788771c41033624382e704ee02b401280330056016c09485b9023a0dbc1ae837710320334488890d116624144d9814903a610cc043808b16560cfc5758567076d0336015805b1042207424382e70dba028c13b80ad004a00cc09484d90b721b44241877b023a09ec1df96e72dd610c4217814b064622bc45888b3120a2754b1b87e328961c4c37586f70d4e3e348cf8637019a029c90c90db0e9e032c19e41298b721b4446640cd88b23ec2051c05b005602b431a8277015a009402d86cb00562094173877b0066121c04f80a30b72104c10f927f045e17ec30f84dd09b2021c04589cf13ae242448396eb085a0cfc91393c921561ef486c40a384ee02b402d802b06ee0dd431b86cb0146434a053c483023a09ec43e8885115a273c48782f2814b121c95740a3904a077c1178461014649fc3428a37253e13a48e440a38a3e1ac2040d2bd281d016e173837700b64fac958405b890e0ddc972849300560094b19848706de0ddc13e805b09ba474496b82e70dba1bdc05184d507e60f841fc87f50eda1ae416c81872476067c46483630a2e05d42a092ce80b70ddc13b80ad00560b9c366811d00b643440ef93c921e1016e02d837506ee09dc056802500560b9c2498033023a09ec3428a37027e029c49e8947014a22848ea863709d243c404092ce814f0184366849313f24f7c4a5853125ae029c967405b80c20dd41bb8277015a009401582e70d9a124c019811d28821a1451b805b259e13a48ea80a5115a24f40a193df03be4b5c053c47f1d35029638d84052632242417a834506160e3ca0a923b061a46aa02dc277015a0474366944106ea0ddc012802b0066252c4a388b50286077c31b8e9a80570dbc1bb929500b60dbc04f8277015a009401584870d264a0c3bd8033023a16e429892fd0cde1154191893d1286207c48489cb2dce5bacb1b80cd0906020cbc982792b95016e243836f252500ae1b7848725260dbc13b80ad014e) (ReplayFast.packedGroup 6 0x1694b6f84a71eed02ae05586770ce614744cf851a8c8f171c99a4637804e3ef231ac5330c9518b67778efb0c023bca312c6770ce619d470d8e1d0b2238622d8cf111e1e3dba2cec11b1e51166e08d8f368a3719cc338851d3195146633b86730ce2353c2b98d6289e714646c0895f1f15132e36982cf859e5b8a229c8e11349043e0878cc1066635f2150c2a108a5120633b867500be1364260445d8a2e13ca1bbd8ab1c9e001c50f86d92f8610521b5cc4f22ce43242788ce319aa022407686b719f2070e1d08d26829f013401794930eda3e041b58af3048a15d42ac82e90ede1c441608201002e156c31183771032038c33082110cb251ec23581c3029e340438a8181180a0df41d6cbab05a631221bece6125010dde026876d1f022bcc12285750ab21c34100801729260ddc336866908aa45121bbc04d0eda3e0457982450aea156438694930ede080411a823d042251ec4e394ad04260ddc2d8846b146e15c47fb4377847a524c1b5823505d2162c1df821128f6188c579876d048a15d42ac87110582031c2d28657029e06046888f7d0bfe246cbef91d32fc10dae1d983ad00110d162ba882b237d0c9673e80e32b6a0e7217ac59b2832194c776424b9eca146c95741fd88ba4ab2011c52f00460b2a0f5c0a11229024e049985303d5079e32a82f4839353e42ab417d84960c920a7d3b30d664ecc390837c828b0aec1c440af807e4cfc9ad407784be60b2024c26500ee053c02483f5028a0fe41ef83f1099606a4329865d0392534c0be81fd06e60dac0578c7305e2079c2ce40af8392132c024826529a601dc0a7865d0ca606a41f883df07f20fd40a2817d06e6069410480e9077e01fcbb38d3f169a356c69080af1a6105f61f58ccb004a21841a28529146e1aec63992df1a7d056684798aa828b01140fd836a815f15ac11d404984ca232c03b814f02fa056413281b1015e1204024809d291a18d42bd8f3d02fe194c32e83770392534c0e98625028a34c46af8711233105160c797e70e221db43b782e9190a05148f5915322225d7c9064625a91a15c2057c14f02fa01dc024809d0cba0724a698211015e5ce22b8ce6101b61c44267cc85146d02be388876d05d232140574481829e099403b817d02b206c40bf869d265501260a7807704ca05f40ac81b102fe08f40098097008a37d4024932b295e56fc427404980ee053c0be815904ca06c4022857b0ca6004c2828049012e523431a817f0cba0ddc0e4962b2e725aec2ad876f09ea12046698b9b19d512066248d5f21fa0b143f4417d802e004400d817d0ace308a0acc01702b2068c1734469802e025c04a82e6839301dc316958a80ef01dc0a7c2650d2101de32e8653029e060403b85f31dfe3dec568414f82b606cc1fc815b03660724132865d0ca6053ca6983f51a62529c1a28a368393056c132865d0ca6053c0e4846529a606cc56694f902fa529c8ae84690e8a12043fb8a372e464cac3124481a7ee529ca7c81b308ca104c51b972313ea0fd44e44469959a05f4267915c83931974a5394d30cba194ca06815b15a206cc1df8acd02fe0724132814f07f205f48ae81b3082628dc3a2802507ea32f20e4cdbf1b8237246e18d8f08d212043e689891b5e276c0e498631b8d053e54b94f906ed01de0c0801704ca2b340d7814f02b207dc03b8ab307aa134435a857083cf06042f785f30fae079a31ac15b154118b6132939a8c4b1c444e4461f8f9e1fe2137c18104ca0b9c13793be8a57036c295410b84be042a30bc57303b5184e298811a8c171684a2242558d9e536c1454061817e09541298b4480470184011413780c204da0e1c0610385138603084e088d70184235430380c20c0a14ac061052917ee0308ca28bbf0184808421380c2084a111c06104450a16030828486570184195445f80c2117a221c061088516ee0308b9c83eb01840fa422d80c208b22dac0610f1d01a6030806886a701841a941d980c20762120c061048112c603084b08b63018435f44cf80c2133a269c06109a5165e0309186835f01840d7458b80c23dca2bfc06121d915f6030869e875301841d4415380c2054a2b3c061172504c603081308abf0184360437d80c20df2289c0611aa50f5603083d489df018483844eb80c215fa26dc06110a513560308f1a898f01846ee40d580c20352104c061041112d6030921a895f01844e6448780c21cba09cc061027111fe030919c88e301848bc446180c23ab222cc0611e1511560308f7084e30184138445380c2393221cc06119b510c60308cb2884f018454c441380c21e0a1e3c0610b610e7e0308a5c873b018451f438b80c228321bbc06114090dd603089f286df01844ce436b80c225aa1b1c061123d0d760308940859b018449842bb80c21e2a140c061118d08ae030885881eb0184361408b80c220244894057a65e015ca5e94591b7a15846dd4057a65e4e4c3888057011608ac07a80a08457022c9c98711057608ac650808920f508ae15d808b0ee24cbc3889811050208ac8e58bc484571c4465d82cd04565dfc65f42cd80c2005c385875708e20fe42af42bb8116005c3858771137a4e4c38898110bfe32dc817808517ee224c85091a723090a061998089205d03d6b80860f1116064c07a8cab1b2e35b46c78d93066612bc90a40f581ea35cc6bd8d7d131e))))) (q (q (q (ReplayFast.packedGroup 6 0x188c0f08b5727c602fca48862b169a2d444048ab883c31a1c31187c7097e2af43148b4d017e2d440e58448833b21dc370413390ee1b845a2813316ae07845a88809033a188c1c787e304ba005c499987d05de036c215884b0e8e1d247c0884908c21e047dd41e1968a06743138b48833b0f2c0b9971728ce067421589ad02760782099c7c70796097425f97ad169a02fc0b4813316a218a4b8b9467085626b40f0c91713ba0bca099c3cb2f5a02fc12e87c7097e2d340e5865703c21874b6281330aee2d3c768946683c3097440a8b43085e4ec2099d7ad017e195c0e5861d2d8a15dc5a78ec72bfa209c49d89928243092c0fe40d78a2619a205bc6d91d4a1b1a056cd3b16ae021c5f140ab9a1634ec6b48b571ad62f8c1ca8c76800302b400080ab0736009c7de859b0a2e3e6473d81c0800300047c340ad815a3ddc37280ab26723dda03dc07b003a01340f981ff07a9010614d95bc801f005c24240018c6e003c7d580ad0f0a000400b873b0db212b40558041016e3bb4a6393d71cb650647ae956c816f02ac25680ad0f0a035c05b8e8b0266332c56a826517cd02de0558121016a02dc21c96f282435bc405540d7802e0114a0e85e102324d7c0f981ff19ee01b41164041800202ac2bc80ad0b820a3405580d71e0216cc4a68963041e5bc2000c0d7073600047bb839b02421b34020852d03c101062d28121001e02b410f8041094224f443f84811cfe1704744421f815a173c2e48fae8003035c7bb8e8502420004366848110fe24f44fc852d001e3eac0558fb908d63e620f0c6770ce237b42b98de68243035c7bb84d91d09000633b86750d9a145c22e8eb11292130449e800081af02b4372800f01564bb42e28faa801f02ac056800f0dca4ce2007cf770156003c2d785a71db64e2c7dc400f81ae162400780ad1db60db47a240d792fa220424085b301563a142bc8f048157009c2cd80ab1d5614c47de40ab815a3ddc05586e50cee19d42528aef2622172c008801301ae087c28c84fd20fa353411e84d081af02b47bb86e50156048401384a52c72172c98880130ba23aac3388507032e035c6a2926106d1035e3388b5317be021c74240ab9eee3aac05584091e5a035c3b78f9c81af02b42e88ed3093a3e6c0f086730ce214ccb678e79020e035c44e889f1346237c32698010b4a401477740ab815a17440558ebf093a0f1c76f40ab815a19dc21a849d08a616942e280ab1f5e16244bf89631dba1dbc7e14453948202b221ac0ad148202b42d285cb015610d21e3c51d02350a8636c910d04021c4a0eec54100e60a82097c653039609a410a41219eee0e6c09780ad0cee19cc33a86710dca0f1c2298623024207747068df91c122b4c57181cb1302281c10a84c9258907761e380ad0dca525c2524121878e188cb4780ad0ce619d40ee812104d208540e58e0715de17ba090c1dd078e188cb4780ad0dca19cc33a8671094a38340908e0888a702b424e8fb8878f3aac05686e5093a12941e38edb03c23ee21e3c6730cea19c46348c650822319a097c0ad0ba23dda007c77f024e003a056c0ad1d56524c097429b80de01b42d6412f825e3ddc31b828d9f723cdc296811a825f04bc7bb420f817602e42d8412f825e0e6c7e0828d1d0a00dc9c58edb041e0a6c6ff85c31f5624f4304887f278a12042a08f868537136414d8f86808300dc0208e64853715040e091410aea1a341e3428d825e0e6c221837f046a083e0138fc11f7a3b6c7cc80410b72083a11ac443298e117c02485450ae9083e22e895f265904be75580ad87363f0431b80ad007a14c4c6b864b1f8218dc09780ad007a1b2c29884a31286268c31a8fb91f8218dc09780ad0d9614c4279820f02363cb2107c6730ce2182431285731c6902b611a8f77025e18dc7e08b11015a0a341078eb71dbe18d479589a4841f3f0431b812f041e3ddc5888235015a0a3414d8fb9025e18dc0138fc10cea19c441185330c6a26944d188e1138a3cfc7648ee51e76150c29d851a85373bbc7cd8ed30c6a114c79f428d8b8e129a056c5bf015908d67bb820f025e18dc7e082351f2a63544c2897f11c2268431a8f9b05362c447698f3f1ddd08d67bb820f025e18dc7e081dd0c5a08d4a53828d14322c447d585ef0bda195411e88630c3a0a6c76d428d882219dc33a85731a9908d633b86730cea19c411a8e530ae6390a11ac1dd0cee19cc2ce8235051a3bfc60b428d83ba15cc2ce42359f562c443bc98d5130a23842f785ed046a1f6c348829b0caa3adc767803b051a5fcc2d98ec505825cf475c4655b1aa26144708f3f1ded18b65888953129e238498989a331aa18d43168faf1e7e0a6c76b459d9d9a2c4433986711c1a36ac42f8e551dfe307c7d98f870b3a254c4a788e126265fccc6a8ef28b3b21542d993288a8738b42c88e328a37146c714420f8c6e147c107859c8a3719cc33a86711c62164471a420f8cee3b744b488e126ea2c4477b412f9f82169428d812f0d9238bc2538f78825f169431b8fc10caa04bc056c6771eee401414d86011dee3b6c7cc80ad1e7d04be2d285b91db604bc24986cb0cee083c7598f990c12150c1ce420f8b4a19dc40c88251ed2083c1bd866b1dee375c9ba80ad1f31195632a8f77007a3eac29898d68cab1694a53464b82363cca2d9c6770cea4eaa28dcfc10b66) (q (ReplayFast.packedGroup 6 0x2d246ae91eb30a662ec1e881f12e620cfc46c828883b30b041658b4917622b3c08d915283171c3410e417da092498c26c821d24b905960f8973117623d9c2988ace82bf4aac28b92c882a341dc54d9066805b038c388870d311e1c1c01681ff03e6109c16e870d05c6009c160801721ae083405d821d0242046c0a8402d83e607fc0268017005a057c1a7818b07a9057e735831f2d0900b60ff81f3084e005cad9802d0eba0dba016c04d2b660afcb648baf005905468a490b2829f15d43af86648297246cbef84231449039ea53920c81a71c4420986d92cd2287c3b992272c22009c160923323ba443c367811d007e0a2c46b89090692529c91982c12416034c26e852301ce40c456791ef05c60e4487e40e785d65c0a069d2331816482a057cba1312a5aec1b54097804e039c0d980af0db2001c505814b2ac6105438a86230dea218c3df87bb2b161e54277847b01a620641bb82c105d2025404b83830006299429f802d0f5a038c061873905fe0e2c558826d0596053cbef860b1235053e8a981f704aa48e2061c73701861404109826d0ae9052e07381b3004e02bc5058ba11f0208bc6659471217502be5058a2b015e08bc66540e7804e282c0ad815f02c605440a58a2b108e3b845d080e70dba0b220a5c15102c6057c0ad802701a6282c00386d90f520db4a2380e710c6558c37a87e10302052c2558009012a069c85f85bb0b6a1ce20a5c16306ed039e47f8f81045e20242558009034e0fac0e88284815f0e1c5158847174251c2048c42b01a6282c008801b003a02445fa85370df25cbc0664091a8f25aea027c0ed00ed005600b89bc8007005400b81d9029e000c05080150406053c00180a10042113c0278f1d2ac6053c00180150f721ec43d4801727c60d8420083bd0df20a52027c14f000602840b280150f761ec407393e329a61964419820703f639ec02783610802102c04883d703d2322c64b8c95193632749de8c98812305f426d404f829e21ac001c165002a1ea422780e704ca056c0018383012202bc02782b1176d02be0ad8265089e558c78e8d6f061236e41ba85df008a280403883ba8123113c0ad800304ca059400a883d1e3a36e4022814a8007005400b81d9002a0d84c2a8aa702b609940c781650f76113c073814f27c6074c10b90df2ac635bc23f8ff90122088c057915123fa48cc8ee8003236902be11680af21ea452c8a1822b228d08b688a920323c646ec115c5ab080a344a057c6cf015e441c88f8003220902be08f80ae84474554918923d2372480425991e0842f05941ef814f04ca534c9f180e7089e00543dd815b0c46599c0fd8833059a2a9c73e886100d20efc73a91e5173d059600a87bb0f62113c0a7816502b60ddc10d4165802a113c0a780a102ca20f4101821a82cb053c050801502ca080e1bc802082cb00543dd94a7089e086c0a793e304065aec0b2811a84070054227821b0c461ec49f1814f29a647ac0d7cc911a8e347433f8d4481cf053c0738014829f0054047801703b100060008890811f053c227808e82cb06bc165414fa9a6059433080150f62053c420820310663e043df93e30b7a1e5453294a70ab6293c16591eb035e5f7c107c2471235053e73e81fb040e080c00a88331f023a94420865902ca534c3dc820f043e085c53286f508861ce4ba982a3029e144a10bd6f71d1a011410b421f83f6081c07f8d012186144c1118f12842f591434d987706c2162a107c01529a621042ba8a648407005400b8a1283fb127427a400d8d9e00320fbc1f71f6a45320fbc043007e442a0b2c44f038a056c0fb80151082099468b8c2d02c907de9c583f503ee58cc0d941f7a71609941fa804f002a20cc10086d903f639f400b81f70f0e2edc1ac86c72dee0bf4022858a83ef0054420838283c307849158521247907860f092090a4e483a0f0c52321cd06be32c965d295a25ba00ac44f002a009c6568a2b045d06b65b0911082cb11a40d7415580de56f2048d4af2d7501d65a983371935013e0d6817f008a15fa00ac04f002a113c189886b009f024402798b503ee080c23b816502b6055442d93e32211013e1df8015089e4f8ca69821b185a050c31186610492009c7708a65294e156c2ba804f2d7639d49e7912c809f50ec9404015809e01d400a844f009a050ca3888470e8e090203ac04f089e01d40f0814303fa081c013844f1f0628ac77082bb04560c0c5db41fd889e078403a8025009e39f442e41e1804e078205acb29206501d603a815b10d501d6027844f02860e349e398b51f063a3410384470262113c1c693c7316a09142bf404f889e005c0fe823f046e09140278217041e02d4227820d21ae123c03a8a20842f013c0fe80b5046e08fc2278017042e08340aa835f1446123c55983a8842f013c0fe8245046e08fc227820f8afe085a027c1fd046e08fc22793e329a60114028804d009e050c84082170492188c33081e9071a0efc51b8c7319b907f622781fd041e0134127420f802e39ec0fe886b02fe0b9a0fec3e107be39ec227801727c6534c0fe820d009a05540f0900b21ae07fc2f1849f2ea61b7c3b798d10b0e20ac15641fd889e050c1d28513004e62d20f0c20b0709029e2db8685014e44ca014c02907ce15a42b58ba2833b046c56d413390ee2c1c12e8173079604cc0ce89ad0d0e) (ReplayFast.packedGroup 6 0x3a3c84a800d21d5024e7a88fdc809b1c440138093077e0b84026879504120fbc1fa81210176312c2ff80e329761ba40a5404d804e01342974101832e04aa026c027002e044404982e1077e1c441ee83ef07ea013405385dd045602ec62585ff19d604945ec8101174e2dbc5b28871161e4ec41ab842b0681040612c8335010e37840808d94824b377c5d2404d809a5d4c09040938412088c01381210012051409282090126009c9268009005a06cc11680db004e1c1c00b98bb00b202dca5684fd045e08f4047944f0bfe6174956925d20ce06641cb8be8847b4c2477682bf2b6654b2117c71103ee104a0a2c009005a024c16f870d004e1c1c1608017028a1b1c89292ad22c24abc9588715007e208c1694093812600b4004820900830dfc0208e5a8127024c2ee80a7002e1c1c38681450d8e08bc014802702220b7c090852f13fe1cdc2ba94ad0a82113411e8645210645bc6a58d02847b513c730422f804e065c34786912c9a50b402c8237265639820a2c0db05be0512116c027032e01643474093845a049417181b304121e543868711004e1c1c00b80e32976513c2de8121012617fcbef891b092a1ba41238e610f7e1eac24386c681271c4401394ad2b2e024c6028d82824b0b8c104870d004e1c1c071808f024a1eaca198120845b08240048223804e088a115c0270241088e22681208413009c29742038bee163206fc0270eda1d6c06f41f78006038a0ecc2d30d421c543d08bdb24a5062e3bc858d15be4d2c2fb8f8882fb196c4154151920a0cfa097cb4916ae18f4324863116a602fc0978b5082930fbc0a28ca4828315bc2b6850c825b2c843209585176504764128b56820321c4bc540c38e22036c08096cf05c60bac16f870d004e1c1c16080171aba085cc29852f023a11543639433090e4fa409680db0f76030ca46944f25d215d2061c795090e1efc2ad85ff1236030c32e97df1f26091c1318b4481871eec3ca84870f7e1ccc2ad801700c2091cbef81970c9e14148a082a32de605240618382825b176447982a307120e34096893f2f0217a47208419194a3754104890304da301208ec101004e5b3c6ae852f05d60b0416f8217023a0b8c0a081511cd2373a0a8d3e91cc25234a2784790896240a0a0c71101b60b8c1758707002e104c05b87373076435208ec1012d9e0b8c17582df0e22009c38382c1002e169408e80db02a2357410b87f10a5e104c05b881900062104b7d87150e6e02fc4978141075905462d281012d9e0bac16f80270582085c51b852f06720e2208ec1012d9e009c8f54101ad9e046c080811d241a046c16f9153004e046c91c85af0b725b3c16f81f705821b54b3588db13860abc8db85a502360b041e48a9b1032034c9118ee31e75047608d91108203046cb67920d02360b7c1608acf22a5037e295877114d62ba202cc0590125029632482d28127017c38880db005a0b74386988f05c6009c38382c10126048408d40938e0602ec09584af0a0e14142ba811b0e2a56d4a4686911dda4c2406f8233046e00bc53794af065617fcad983af03e25cc4c2e84d505a61b3c2d28ebb0ec6047405293410c92420a02cc05f0e061c4406d870d311e1c1c2ba811b00b252343468093055656cc2ff817d020602ec8a084af02020ecc6ea410385ba0b8cb9882c1004e07c4367802d30ba59ac46d89c31fbe1c44386988f02a2057c052810282fb2c942be864f05e9040e01381f10e22036c38382c1002e047c4fe91d1016e1c5416988190826169460940a58332021c92e80a524c5024e02f85750e22036c02c8707057e5b24081870d311e523408d802701262fac92e8f9124f1040e02c87030e221c3438393b5278a04ac25786bb0c120cac7238fba8127017c02c8707057e0c2c160870305ba0b8cb98802703e21b3c0168fdf30ba59ac46d89050676270c08d85750e22036c386801702a2021c04980b70e2a0b4c40c84130b4a1704609811f02bd024eb98985d0d9e59ac46d89c3002e47444fe815f164a1b1c38a980b2e922bc202fc71105ba1c34c4782e3004e0b0402f817d0aea523408d810317d6024a0bec05f05ba1c44386988f05c6009c16082ab0aea52342ff811b0207523410b985303b242a2046cbd31a7233ecbcc8d3680bf00b41718fa0805b05f4253805f005a0b74388870d311e0b8c01382c101261c44171870d311e00b402f81032ce25234a2784790baa112c5a38a7b14fe34dc04680be8207017c01687110e1a623c17192ef2f7a040ca5785ff02b644a2081c2e32f7a1c44386988f02fa129c02f802d05ba2d1c0818d390582465c2f882ab0e6e17fcb2d417d82fa017c01687110e1a623c1718103168d05f602f802d0e221c34c4782e302c605a45a38a7b14fe59c405f948d08f217542258d37011b343c69d968b2a81017e01682dd05c6009c160818b094e05f40c78203042e0764c5d972303e25cc47b3811b1d425fcc29888df20ce4a6c44b805f011905f60c584a7005a0b74388870d311e0b8c01382c102fa085e165811b216e454c91c8ba9243905f610181d9317605f2101d7031aba046a0bec17d2e4607c4b988f672fe6236c48290a3067d0766b438bb131765c8c0f886131ecd062e01682dd0e221c34c4782e3004e0b042d2816303160764101968702cb62ec0b242038b4a07641608b0716aa))) (q (ReplayFast.packedGroup 6 0xb043748575239a4b548d0968705ee4392032c00d05c24fa402f801905d60efc00586230e22021c327857500ca5a1c041408780be529c026406980be1c34282801312ce013202fc05900320034170806900be14ac2ad8027032e016400c800b017e2d1c1888d2f059603bc24994a7037e193c69a405f801a0b8402c8019004e01a46a885752b5a017a034c31114fa440c9f48ce480bf0fbc2ff4059801a0fd402c805f0dd2006400682e105d60efc00586230e22036c38680270e0e005c0269311294e16fc00985cb00d235442ba95ad00d60c0421f86b92fbe16f48af891a80d70194041911b19e62f2c678808700d6474a041cb551a221f149a38b4e80d31c4431180db14fa0b9462580650f7e3e02032ca87223633cc9a28cf0809b006400682e105d6002c16f80270e0e0b0400b804d1ab9017e02c8019001a0b84175800b05be009c38382c1002e197429594a7009b085c53e803300990166013808f0032008c00682eb0016188c38880db168e34ec02c865d294e34c4642918080b334e443883bf1a6e15b41308689135a27745ee978c8033008c00682e105d60efc00580db0e1a009c99c971101c651ec047805f002600642ff95ad18960d14071870d26721c4432e8d31064a133a00cc00b001a0efc17582e10046017c0178013004e038c04781d32e221c3499c80c70e22036c16f82c100325cc4c2e81f11a2a588446f88b300b256b4625857502ea0c94642815f2696474202cc2eb2e620b04578985d2c42236c4e18d150ab6009c0f8808f28f60efc38880db0e1a1c1c00b83f5237a1b1c38a980b0296474432e84128033002c00683bf05d60b84011805f005e009c071808f2e2251ec73d870d2672188c16f8711058212b47b0819f2c82065c48d8ad10b7a3794bef86e90d165d44271814b135a1f043e387c3015a1e5400c879912b20df402c84df050e176432b827509060f7446b85771a0a344446a84ed0a99017e01380e3011e5c44a3d8e7b1cfa188c38880e10afe2fd40b685ff00be3d84b2085e7032e2b449a397df1a2202ac11297e080bf17fc01380e3011e1c3499c80db037234542ba8175064a15c202cc23122c1008e005938b0e1a087400682e105d6002c16f80270e0e0b0400b852b004629f49f48033009a2d1c88d8ce4809b5cc40f880a51ecd00ce0eb81c10a82004400e81890aea450434683d48047009c386821d0595003600580db05be1c3401382c1001a2c940118647271625e410b402381b614ac0068b2500160b7c01382c10066529c02680c3042e008c17684e903765aac27587df00be52b400e83d8809b1c4416f870d004e5c44071808f10cd00ce00b87070e1a1c4406d852b001a2c94363800b05be009c2df80330aea013427b81b3012a030c0718e7d0cae09bc2d1404d8b7e1704160804d042e1824b698b970582614c10b84870fbe05246024033804e01a2006c00d05be1c34388802705820164019806505965b3c988821d0366024c0358107160e2d5453480b30332499c2ed927880671c3499c80330bb1019602c85a5001a14ac2ad800b0e22036c16f80270582019406185d925d606cc988801305ca3e043df809300d6041c5078b0716aa2d1c5348083016606640ca92752ea2028c0808b52816744dc88e84cb07a2054446d40a38332047c93c91c10e7e5fca049d0f1213e43ac74789fd21290196295800b05be1c3401382c1005a08740048a7d036e614c0ee806521a6427c853910321b21a5c24b8e5e80cb019446b82cf250d019698c88e300ca46a407992be80cb14c48e4806523350166006852b00160b7c01382c1294e016410b8093005a29f405180d92942300c052d7f30a62235c8e4828f2335028e9f48e6119d6513c051910281270b0401382df294e085c0618a3705da2d340b28d3080b30b7c019804c801b14ac005871101b60b7c01387070582005c24e80b700b2104c00180e3042e000c00685750a82053a006c027032e1944006850500125bcc2dd80c280b314ac005849d004e173c02c8069832e525c00680e30186002202cc00b0b9e1c1c295801701b602dc75282df0e1a15d402c971101c607ec10386570706024c05282b100d22ac4aa68130814b002cb8884791cfa14ac0718707002e036c05b849d05be110c17680a5043e1cd4a5640a58bfe32c40814093a8661ccc2a2821280b314ac2ba8707002e036c05b800b093a0b7c01382c100b2513c23c884125d2085a02cc52b0aea1c1c00b871101b602dc752800b093a1e542ad82df0e1a009c1609853042e030c243943303661efca5685bd041e45fa026d711071900ce3869339005a0104004400d85c600b40d9805880170b0401382df009a5b3ca49870d043a4c4401794a70b4a00343838711002e0444059800b0066024c9718f97023a0b1a049c0a50a660a1c36790f111ba208c4e5847303b100ce019835b24a244d48b892e121de2fe49724033843600ca005c21d07122f6c38a8125014a0a1c46d89c3001644dc89a937d2129002e049800b1d1e06642999278814b45c4299909e80170a1c60988df001622cc0a68147014a43ba092d13324ee420c970916f1f2e066436785fc801b0134a5396cf30921694386821d29260b7c01382c10b8a1eec0f7837306ce0034899908322de493c3b1819924ed00360978093015a041c32490ef213e) (q (ReplayFast.packedGroup 6 0x55b407b98a710c63614022831681471a04295855b2d76024c89880bf02ba09949e1850e813701f46398d291a5621c404d8607168a0124693826102ba3234295855b2d76022493783a1095a33e434589ad12b227748ca8d23020a587418783bf0f2a347c154912c81372d146468d2b00fa31cc295855b017e018404d8d270ae6149408d86071a3e3494068808901de52cc09e409b968a323404d80890c0d026e295855b017e34ac0308d29168a29cc53b8c8d00fa31cc303926f074212b467c809b02fe0efc0b1873d1a1a0d348208021076a1efc16d8f930f2a314a04dd721020a1efcb99407d98e60284852807d00c2026c6958bd1191a2d140428d2910e214ac2ad96bb0c0e31dc99b8cf91a46028c69397a514b1028e3ef85732b2a1b14317981320ed026e03080bf214a14ac2ad809b164e2d5c58391312ede01d449989370ae622ec496811b0c0e2d2c11c813d169e10445a8409b817e42942958337193e313421985730236145421b94d5192501f68528c730a56156c303843700fa32345938a5714a632745e18f350136525c03a409b83a65e3cab391d302de05c401c87770196046a03ec4370c0e074c8528c730a56156c047809310e2026c53b8a73168a2f4403e94971a4e1a2ca8e95670846474c4d6816f02e21e5c01c89590eee13940658322813721c4295855b066e2c1c12d978b168205a4a4b80752e36108c3ca8095885610bc0a1834d1685024e19e8d2a811f2d5419b8d28810f3fec08d4043847e03aa01ec7f3090e02da01bc03d006e010c7e54083858209ac05083f3004101f612f825917a101ee37c86d71b4901de005886a80d7002c0f5406980161b6c1e2406780160082032c11b096d017e9088e11240d0176119824280b358cc0104055821e0cc459c404f82265572026c00b006700cc73d89a7004100d62ba80a107d601249c8403387e60fe405083e1006a005c0718e7d0e0a1c2ca49876d211e1fd43fb86b9101a01341c598a52d76013c01981690285013eb9180e303a639f473d839d10be06342f58a37165231fa026c01710c6203c7fc404190f201da01dc121033900d6071876d00760104a49800b006a1fdc0268705002e1c2c07a820d03fe07cc10594bb08fa131c7ac85491baa27d41b1986f086e5aec2e98a55170e40d2026c0170fa2013403d930880771c1401d804f292e15cc92c404f8e0a00ec00b8a930aea1c442a4870b29263a8c01a87f708e2423c2ee85d9101a61bc06b4035801200d403e8863027100ee73e8e7b009a151c7c0803b0972013ca8d8027002e002c382870b1ec2269c517880d006a0c9c0cb839d0cc60fcc3fb80a713923d0201dce7b009a151ca8d8017001616044d3803500760e2c3fb8142809f121c067404d90c61f4c269403f9e0e0c1a01dc7d507c200d6385800b00121fe41cf8d7880670dcc1b892a6805b01b42ac401d9b0e013c5c0400d82662d02005c01d0016046c16f800c803b002c08d801c804743e42dc9172803b0074588801d2222009c91c800b0e1a0b048a9803f267242dc60a97f30d421c6438d88d7243a46dc4bd8023247623c491b8601094a3cec91785a50405008e005802724720b04386801d2672454c85b97f311be124c88880e70b4a172c3b29236803b4444013923905d248348a986d500160b04b358acf11b61694bb385af13863c9c069401981920722006c00d005a0bb40058027058248e48a99033026a00d425385d10b9a48ec4789236801b0064016800b0e1a009c38382c1002e0bac0239673247246248f8921700461a8438a87190e361b1c90e91b7001a00cc00e8bf52d3a100c1aa91df0722292447283468067011c141811923be019c9174023a4723ad48a94019805a002c38680270582005c91c91531d6a1c5438c871b148a48748db80c500320bb409a864700aa46b200cc047158228240398118801b004c00d85bb0135002e0058027001a48e491b852d0a664834a4990b6801b003400c864f004600340058027247247ac0cb90b70a3e4c442c7921c80470034005870d004e4ce4528819727890066006800b05be1c4401387070582005ca538ccf14a247ac0cb8033278a08d473386512e46104c860400d80160b7c3868711004e1c1c1608017001a4ce406f8ccf14a2483491c91530aea010c29685450a8248dc22f8e672e46430405b871505a632d440c85a50825003600582df0e1a009c1609239216e454c8f5851f0a6600ecbf9821d294e487491b88d711be44442d286010b9625ec459922f031648ea005c05905be0034175802300324bac170800b0e22036c01382c1009a01940cb852b07ea021c32d805f06163e9c556819f265603ec05f82cb0b7e134402e80d106a22c1c5aa8b5714062d3a02ed09f214e43bc7ee90d90d9e017452f405f80ca002c006801900b20fd4043865b0c9e14ac2ad8027032e02fc02f82eb00d60fbc034406b96ae2cfc5a88975169501a6bf080d11de101960268019004e01942ba8d5080cb017c02680590032003417082eb077e002c3118711004e56b41659311294e16fc2e583f500d63f14a8384bb0cd1013602f8019001a0b8417583bf0016188c388802714fa4fa40328197009a4c44a5385bf0b960fd40354065801a0b8453e93e900be006401182eb0016009c8a080690c1201941fd808316ce193ca5385708107) (ReplayFast.packedGroup 6 0x9ac050403388662002006c00b0541000600297bd001a01d4a4693e5000201ec0864001800a00040068c892f7a2f0c5938c9f006632744388c77191d00ce019800480eb001403a803387e600ca03dc0053076005c06d847080eb000464d80052f7a2f0c0068c8902e62c9c64e831510ee547c647403391360012006c0052f7a059a000c0170002001451d80052f7a020c0068be1160e2f7c0c88bcd07422f4a006c0050106036c0068b551ace0ccc0428191087a33cc2a98d09118a01d40b986f9053e0bf4a2b80b72a3a1cc41ca400d800a5ef40198b5303220032019c005066602140198cf1032229d466f4033806601d62ad852a806714ac002808301b600cc2208afb11fe202c23c88c5039a0ebc77e876f06c20332019c005006635a42c981911a1500ce04280050322036c21e88c52f7a02843b7829f0df20bf405b86a48003001413b81d301c6001404197bd000200cc5f08b07179e2f7cbe281bd10ee01d45eb80ef0c8626b44ee811b1c1613e421582d508f22f74bf84075a25a12b45658bd28067000400297bd086e028401997cd023500ce00280833156393cbde843704ae028406d8b5516a604cc1e988771682559499b8b4d169e0f6c3ef8dfd26ba11e4c1d8fd11f02512c1b2807b06ce205c36d831b24d209eca2590430dba1f9a000c0052f7a020cc4986172f8a00040198b5480030944002948d077e624cbde8033167e2d0c5a5845b208e06f408d8437091a157400097b11b1a05ccbbd403384a20014a4683bf31260ccc0428ce919c203bc22b81bd000205cc1ed8cde800300042c2400580ea023c9e8852b0ede0014019869d00421004048801b01b60a7c97c96bb00c2181cc558f4d15e1023e06d96bb0a5600cc00280171cea03dc03ed3e90ede3614c55880b088a01f4423406184f6018434c802080fb02dc15086f91016625203ac0db000a5aec03a82b5002e00cc29598ab016e393c13d876f00fa0bc40508ccb0c063e9402384bd18e620bc9b181e71c4501f600280db2d76058403a802103063e0440480330a5662ac13d876f0006046c071807d0ae6140c165407d800a000c06d96bb02c201d40c188ff01e200cc29598ab0aea52b407f8f852a0209c203ac03331565aec9f4852b0ede0014001801701b662544058f250db6038c08d8a7d059500ce00296bb002e036c2388a2f07860084435884f0a7d001629596bb002e036c002803318e601d4382808f012a629417880a11486332ca11815301aa222c2cb850e80eb036cb5d80610042001400b83e10129018652185f880670014030807d00ea14ac303811b092a1694a53803321a6026c02480930a29026e050843720cd024e00280610c0e046c24a85a5294e014c05583c107f2497203ec0610a560014b5d801701b6024c303807d00fe0256385870504f262944078735007d01f643d82630ab61a2c4d6895900f9024e002808f80a602841f0802080c314ac2ad8d2b191a2d140308d2710e6098431c8689135a256430380890ab601f62728495023501865a28c8d0b4a14ac00280330236529c3038089092a018405f80490142419a030c495303d001600285a500c2023c5e8807d1a4e012408d80e3294e181c24a835121a501f6030808f17a234a40028d2b0f322d141308639012602fc3ff8d0d00fa313c82087bf0c1501f6ba384bf00fa33e2049c0611a5600140478bd104ca34a40ad80931562313a049cb4504c20612047c061000a2d14646818f010a024a030c0050b4a018464e8c9f012a026c050808e81371e64593825f013601d424586392f6a322c4d689dd0932322482087bf2889026e2d280490236038c28a94a72f4e181a04ac061193e2c9c00285a500fe02545e1809b00ea012408d80e3294e460c303409b993a1e64593825f2f6a26b44ee849919120f7c0104095831e10da030c061086e0014030809381421694047c11b294e118c3034061811e0f3c049800500c202ac04a8bad00e9025602484c5017d018604783cf066e024c00285a5012a01d402480610236529c30380bf169e125421987df20da4a0a04ac08f079e0cdc04980050d02098c81484bf00fb1efc82040058136025400283cf011d001604d8c7300fa028c0bf8095077e058ca1c807508ce036cb5d81611e6a005c0528005017d02965938163036601fc6f1811a812b028c04d807d18e614ac2ad8095193a327c05280ad017d029664f80a5192e2c9c12f852b0ab601240ae80752a8e41d43ca83df055102960bf9595268e56cc0528c98812b01f4051817f013631cc0478093066e02545a79595268e56cc5a880a58aee0bc413995d3017d025619b852b0ab6018403a82632262551c05f971b0f2a05a404a40618f8a012405f80611451028e04d8f3500fa14ac2ad8c4f0156028c0478093014a01d402480bf00c2514a052c2631b61028e051809b0156313c79a807d18e614ac2ad8b27193a327c64b825f02f2029405f804902ba01d4aa3868b2e361e544d6842b122e5dac0a140a58a56156c898976f00ea24cc2b9898d0c0e5e5c64940a3989e026c03e8c730a56156c05280bf0146327c056d1312ede01d449b85730a4a24b408d8c93027a3262051c52b01260cdc051976f00ea24dc2b98525125a046c5a5813d16a102ae644833716810296b5d801702ba09945688a9d27860bc473a93e91dfe)))) (q (q (ReplayFast.packedGroup 6 0x1a8c68340d9968a33e40e18d28812b437404a40578ed2015a06bcfff206e0e0481640d5909a0edc4608d488193002c0944059804a0162054c5a507d1023e08d879a811710ac8a7405da1ba4b6a028c0a90d0220ac311855b00a20174014863b01910176404875b2b46017427e801701161eda02ec02710890146028856f0ada34b2028c0510c7a15a45c2405181521a04096882b0c46156c5c88639171201440b4808f002e01745bb80d70dee035206bc1cb0eb6005c2ab80d7046e0e6206bc75b0aae08dc07e82150b32345206ad6730ea6002202ec1cb0eb603942c896c50c36218c27f854b02ae132440686d90bad0146340812d02360144132800b00b90146028800b165d01462ad86230d0220ac3ad812d0152072c5bb811b05820864c6880e1081e0144b8140a98d0202a40a0843a815302a42b4856f01aa2e2a054c0a91bd6035631580c8815315b43138b7e80eb0adcad6406f880e1dc43d391b280cb0efc032405d814200ac819403d810a1df201cd58b0bf2028403794390b9a50b201bceff0fc100363b6800c803f005c66583eb02d5001e00580a107f2002c02c800b0142014c34e8001003e00e4003805d177e009c1f58ccb2d9e1c1400b8075007e32e413f8715006e02a41c58389007a00343da84f510222d7c60e8bab208a3122054c0270e16002c38280170b023a443e987f309f6167c76a8b5e806f105ca8c4007800e00dc00f870501aa0e32003c0370016028400f83eb000e0174665802f0152002c050805307fe007c1f596cf0e161c1400b80d71afe17d46b880f51c7d02a6029870b0e0a5ce43b684cd0151035e0058001017e2e54013870b0e0a005c06b82e501b21fcc01e875b095d0366423890281af000427a80cb192234746a297c9273100de0058058803f002c0508ccb2d9e1c2c00b80470912069c0d1809d3036009c33d986700e2007c33c861f2c5e056c01b809700b202841ff8a4d013a01c40c98ccb1fd6073c197866b285a035a01bc4890016007c30f8ccb008e606c05081a330ce069cb17941902b61c2c00b8679013a01c40c9867b004e0facb67837b01b2036c0e78535065e19ac01b40db80160284135800b008e606c244801f0c3e332c05081a330ce069cb1794190e16005c33c83eb02b6027433d96cf004e01c41bd845101b310ac38a87f91032510c225844500020744a88875f0c22053c4158aed21c63fb480a8f5315ee0b14a6f91a2803f002c023809d0142069c33d802709121c2c38287f301b21aec37884870e72007c0fa831281b3005c13f40d79996211c3338037844e2d7a018c0371d42400c018909c81a7068c0aa40398b2a00e4b6792ea8073424484e803921ed033e002860e8197156c724882a8193000c05f40918122395c89f882522ae5d7c90840c5800247fa061c6d9012500b6039802c800f06cc003829d008a308a05ec02723ad02ce2d0856318b902be8f880ad8016000203cc079001653cc3a2808281530e2c1c1402b97fe00ac1d88bc6814b1acc3558092814708040494019811e1b6c10e94930016006424e8373005f00040f24019814601f436d80a3012608044b3835b00161bdcc47876f005e004c5889639043a524c00095bf003210dc7ff90371fce3f3c81c900d2056408c8098bed0151006636d84a51622087400c40a38db612942d28967005e2c44b1c821d29261f8c3fb800b000202ac1ad80a5014502ae00081e50b7e230c052c3f9086d028e7ff9039123a408a04dc7c50215025600084f08127002c389401980165b3c63a86db0e261bcc0c780170002024c04a85bf2e72006414940958126002c00086db0e26512c58d98ab18ea5b3cbde807d292662dc62780951056026a04ac6f32d9e15442ab80f9027e08fc11b8ae104321424045853881271b6c00587130dea512c58d98ab00fa156c1008093285a0004bde836b015e106c9f440938db6002c3898201000231d437a956d0de6512cb6794f92622004c172855903d22e6203ed4930126002c0138001012a079403e94a681375c2c278409582c6129a049c02729261b6c00596cf27d60004a258437207240dc7ff90271f9e4dd446d89c330161c6438d902d14fa404a03ec5bf0359001600580a12f7a001404985f500fa5ce4ae796cf0bea5f9cbf7922680fb020c62c803f0016393cc55875d1486269c1f580930106009405097bd000a5b3c0d48027002e4f447dd832d2b5a4fa403e98951f0202f425491b103ca142c20981fd14c1024e041800b007e0284bde800503561d7452196cf03523e9c1df8027002e3abc04983eb134e62ac05b9767012a55b4ad982b91dfe218c77e8d852b5a01f42bb83170aea04ac27a8d3f1eb63eb204ac00b014206ac3ae8a431ec2306c193819f01fe0adc20f83028127020c00580a10eba3e9c0138bef0be64764b804091a2b23c5c909408380160164005875d0106019c02386028107020c1c4800b007e1d7436c80670142512c5df832c811f5b3c03340838016020c010800b24520282041c75d001600fc03383eb0142180c0bf98ab008e06c411b89ed295e0ebc7c0841d060d00fe3ae80170106423c382800b011e629439a87f50b0200fa047c3e101071c1400580830faa1fe406a94af194e21aa041c00b0eba005c04a886b0d3a180c04c832c80f756cc9a38ee70f2203741a18fc680eb) (q (ReplayFast.packedGroup 6 0x1c2c001802700b2003c0058757006e19e429e8961077e188ca49842b049a002c13580570eba5ce4b81971700a901be02c800f00160284a49806280d3005c517910c80b30164013800f002e1dc43ab8759006e101c21595750c464cbc1df800b00d2001c03794a7162261fc0be802f03365ef404f406f800e1d5cb818d15010e006c70f4069804e003c00b87710eae1d6401b84072aea2fbc997800b1c9e024c36d8001244e475c0be882b00d200a41b8853b1ae202a2034c00b001e009c3b8875901261b6c031c0012e050166013800f002e1dc45f787570eb200dc3fc87710eae2fbcc08932f0016028c36d806900125ef41f58d71010e475c16c913c806f1e8c061401f888a3b82007c1f70016022c041800f0df253d4010400f807e006404580590ede0294005800907d60284665806f002e1db40318097003e3e041008845001e4d8c0b18e450aea2efc1108e40801f000404080a107d6003c0698047034e0d940398137076a00da00fc4450002028466583eb0006202441d807d03a24f5400f405980160162045c06f00321dbc0058025000200141b88081aece47ac849407daece20ec46085dd005101be0068835000a003441a803f00161b64a2580190b520f946658096807f1db400b800b009a0f0c01f8471000e505400c800880c71ad435d86ad0862393a020c84106ed00a60058cd31bd200a40448b88805337a401480411c522e24031826b1b9a126c01f8cea80c7046c1fe40419bd200a4669804101422f545c4811b063a37341e6902515b2185c70c856501de489c11d80db1c5901066f4802904d637345c48cd3007e15ec6758e19084262146cf402999a6046c7158b890052489c6f4808900c638a42b98e1901de01bcbde8dcd00821ada037c11b19a637a45c4808907f9018e5c48089023621dc13080b10d1603a407689ad136a33ac47689392656380414b8dcd05ae5ef41e98bd480532e240148e190aca37a2014c6170051018602f93b51181017e24883b900bd010666983cf1c5500c621594ce805f09f400580a1004a0004913882b00ba07a400588950191001602080e3001600040138061003247ac018804101c6002c000802700c2006401780d50eda156c05f8005077e005c6968ce716923244044825301da045c45389af126a018c6a280b12a76351c2388d4880c74f9432d8d1d1a9210cc23640318082038c0058001004a009c0308019005e0354311855b000a0efc662857300c600c4037904d1dc229c427a80d7200234b40448b4880df4f9407180010cd601bc6968ce7169232446a48d1d208e1aa2037d3e509ea0be4182830c80c7002c000802f004e11dc00383eb2ece029428384f51a7d018602080e3004e002c0008061294e00bc05e80d5080e34b433686212e05018602080e30016018cb6786db12ce43ec03087f70155018e013801700de169402080e3004a002c000802f017a34b46a4970308ee0242030c04101c6002c00090fb03ca172c03e404180825a34005800110b50106a3d800500820fe40c0817f0092002c04a8d3319f6339469c8c8f09862b9a020c3df1522099402083752de2010600596cf02b609940008025000e00bc7278528800b002c00080250eba00fc7d38027000a0104040806128f61c04995827b005e018c548840080c71c0400083ab1f0203046ea826520d6159c06a406180c6001401f875d00160184462827b07b60a5c9f297bd0ab6000497c972301190186030800b018901860408041004e001401f875d00160004045869927a24be4030801b005e5c8c06690ce811702043ae808b01720e9c7c08735083a625205cc08b265608fc02080270eba3e9c01f800b00023e8cb03886303c610940178847054d022e3ae81610102018c0208027000a00fc005800104f60eac1d1802f1f02030404597231ec259dc06a857309ea153c9514081808200940138005007e1d74005800106524c74a56829f04f608fc11b80fb074611f47b097230e02022c17c917c80c7009c0058001244e60445f786c51056002cae794ad2b5a15549e78080808300fc03180412959018e640875d1f4e17ac05c86f929260094002875d1f4e00fc0058001002e038c73e8e7b00062b340c180f11ec241ac7c085f30db202dc6388735101a1ccca9685c100c502e63ae803f065201060528027007e002c00080c7077e02e4ad6932b152a03a411b80fb134e11f4073855b0082524cb914041968e34e40208d1a81cf489c5f798110d8a20aa05cc31f007e02e419086f90016005cabf80e701e202dc0a140e780220acc98482fb28f61002017c6d90fee00bc07388330145039e1b9837903c900be1b0800b0db21fdc013837306f200940178e3d01ce1db464285a501d6453488590b103aa49147af921081d7009c07980eb21e903ce01391eb1e2d03ae8a5915722a2451c84d86cd0a62049c0ef832281cf1fdc0058e4f23ae1fdc0128a61143d030639a80c081cb50d40288f6c81c328f456e40df8f76566a06ec2651561036e3b6847081b3552c1b9853a8177000428a80e3216d02d60248d2680770f8c06c81ff016a006405d815b0ab6082c10694bb004e11f401d40d9809a02d60b4800b06f208340f981ff02b60a04a4980012e0646bc05a409587ea00041ef83f907e20efc024809501b2036c5a98b551d322d0206dcae51ace) (ReplayFast.packedGroup 6 0x1fc0028027000e0294007850700025d9c27a80291a7a34745a493631e6a20b200ec00b0039003664e8515164e013c64d400380160274038800101425ef4c0d83eb000a009c00396cf0006030c00787590dea00d402a802d006e02bc00682d905ca2302001c005000e0294b67800b0002606c1f580a1004e000c0d49767004a018c8eb9739019639140144025ad9e009c00580a100060fac0028007014a0efc00097bd00fe156c01285730a0e13d469e8d1d010e2d22012c76d0016028400181a9013a01b42fd8005000e0294b67800130360fac0138055005a010caf894430049000e0028007014a5b3c005809d1996000405097bd00da0fac015981b004e00d402a875b005a00c428480af00fa000c01281a706ba010430a85d3007d009600280271206391433e803c803b028400e808a800b0014024800500161384b784005809a0094002804d857a01da024c08b01c50116be98b490aba2d2a020d5f10abe2b5c6ea403f863200f64608028807700040d7401d877e0124bde801d0c460254056803b0ab65f4201dc005015a113c04a804908565ef40318583012210a469b8619168d007603983f9003a00ec2ad8ee902b6086c0248055008a4fda00ec15b2f7a00f401d8ee9038e072c10d81f7009200fc000801d016a103491b403f80aa0a9403a401d82b65ef401e803b0436031c1df8049000212dc04a84c3003900f60e2803b8092025422780250076056cbde83f9098602b468d821b08560efc23789371362519c69b403b8076014469b403b877e5ef40348bb91a7634dc0ad821b085601a40bb84d68073158c2d080b304be2c8a019c6e908510096005800101c600eca49800f004a009c0058211222607e410285dd297600a402a805f03c215142a08353096a5c8c03c81e91991005e00b80b68063005c7a4402b802e05ea00fc44b000a11e200ac01f0f96005468d401f801600ac00f80532f7a01ba015c06b003f005468d8267001600ac0b3801e80575ef400fc0151b8a316c00f802b114e26bc02984c31b6d00ae00a8c5b005601fc00f8dc516d202b40318dbb01a20454114803109861a0c09d83df0366007a018c04d07da42b2015cb69015a00aa00fc01518b62da40058cb7015a2fdc042801f00572b746dd401f802a2fdc62d8dc500c6229c4d7953b2e7e372401f8dc6802b002c0568465006200cc1df8061011a016c00a8ccd17023024042808f114e24d423a83e1098500562328061011a016c01983bf001602b40318573168e0054049801f114e24d472c807a803f02b400f860d27e6318200fc0ad00ae2b7200ac03307c22d1c0318573011a018401983bf001602b400a8c6b0c1a0a4200ac00b00660efc04680630ae62d1c00f802701b2018405680150c6602ec6038df7007a383a00fc0ad005600e46f34015804e00cc0468465001603645a3806100b60efc05680d1003e0054215842d198628445f98db3010a36d40d0401f804e111400f880b01be0104aaf408d87be00ca030c03307be00c469b8033077e002c05680630ae6534c0308097011a21e404c84372c19026603080630ae603bc697409787c200ca049c0ad0056379c9448df080c3534c03185730066018403dc3e101190186a698b8510ea00cc1df80ad1616096c23a893313ba018c2b98b7704d2002c01387e3014a0064c12806116fa197403d408f815a31a456e8dec80af02b402b8c01010a331a019c08f001611943f18032811b1194005806f0119023e018807700a605fc709826d006a06d2046c0ad193a2e0c70b9437251237ea019c06f015d00c605684b7006211940058063007e01ba018c031011a05fc01983bf113102360358033815a12da018c0ad1a7600cc3408465001602340498031177a0f341c9808e812702b4232800b00de12da018c465015a34ec0188af5299e048c0f6403181260efc031804d015a34ec019800b0d02005c01880990faa025a018c3bf02b601a4045862300622ad204cc465015a02341e08c50812f1fe438587050eda2034886409380c6013469d868108ca02b49cc83930c46024c034808e812702b49cc8629072637aa048cb851be215b470a401d815a0072046cccd196e41cc61594ce81170224a2780af0116002c627408b80e6002c0504045808a1d6c0059822811300d402a875b000e002c026804530450156415857500c500d601a800b2e72028201ac00b006900e63be8dee806b0fac01c8573006a156ca468001004e01fc00380a50a0e13d469e8d1d1692351c02a8c90810f1df46a340838106183a040cb491a5a0224648405781a2015a03ec00b00dd01ce0ad80dc80df615c647406982b63a4a031c0ad244d008e031802300d20b44bb34069a316419a031c063019e4402031c02305865d9a011c02322c1016614b95ad1b11015e2b0957a806f608c04c8556802b2aec3b0400f86e60012001c0030df2009c0078017006e030c3ab8068801f002c001800f00ae512c36d80150ee1015e005800100061be400780170e1628bc62a805704f21d747f98015244e0044255875b02f9015e2bc800680ab03bc1e786b6802b002cbf686fd1a29000e02c800f001601547278057002a000c36d806f049a018a037c02700ae003c02a87590186101c0058e4f002a1b6c02c84b10011015e013800f0ee10156013800f0ee201bc00b8a2f0e0a))) (q (ReplayFast.packedGroup 4 0x28408d800f0022226c68e801f01ca005a00fc42b06964a8a007c00f003a02fc0038089006a000c023800b0142447400f97bd1a39007e08d801f1c76335c5c6809b1c61007e08480e4801f001c057800f000e022400580a12b66004200bce3b079e335a008c00b002d003e0078007011200d400e80030096011c00580110b4a029c311866d003e00ea008c00f003a000c0238007006a01543ad804b002258cc01496410bba17646ba85e508b20e3200bd7bd1ba1003e0038089006a01543ad86f7014a005a003c00b01420fac00e8003008e012c0128007005a0fe4b19802b00ba02940078e45004600a2015c00b01420074012800707f25ef4015402d87ee009402a802d0ab6155401b803100160284bde80071a3a0efc08d8fe88063009402a802d0ab61554005805d01425ef40038d1d003a046c01c83bf00fe00c201bc0250016017405097bd000e347408d801d00720efc03f8051006338ec6c4887915fa0a6462c8da2805b002c05097bd000e0074012802b80720efc03f802d1a3a046c02a800b1c76335c5c6802b10f203b402c8afc805b002c05097bd000e019468e402b823638ec35b8b8c800f009402a800b014206940d5801d0006012c0028027015a001c0528186804b002c05097390ab615ecbde83bf003a000c025804707d6) (q (ReplayFast.packedGroup 3 0x15b469b4007800e003469740078012001c00d80030016000400c86fa800f001c0058aa50a0e1ccc0ac400d8012156c005800109ce323c00a8cfb0c0a339409580090ab600543ae800b053e4fa2004c063008a34b45a385611a5d001e006800300aa002400c8006801b020c0334007a622529c0098e4b0a09000e00380af00160284bde8003000e00d4044801d00fa0034693807f0ad202b46948b4506a2013a006c007011201f400e80350006002c03f800f0ad200441e780ad001900462b4887b006a00e403f80ad017e2d5431f80e0801f001c04480350016359c1e78c9a8007001c0448035003a000c02396330016) (ReplayFast.packedGroup 2 0x30012002c0008027000e001400c851100c6076c0228d2c8013009c0058001000e001427a800b0002020481940078016001c0018020800f002400c80070a82000c002800b004e0004b9191eb1a5900260318009000e15ec0038617005d00262148033168e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38653 : (runProg 6 (evenMask 217) (s38653,get4 s38653 0) p38653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h72 h86 h88 h90 h100 h102 h108 h116 h120 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3136 63),Z6752,(R u1 Z3 1)⟩,⟨Z709,Z3886,(R Z7518 u88 88),Z709⟩,⟨Z1445,(R Z5013 u100 100),Z1445,Z1445⟩,⟨Z2316,(R Z5769 u100 100),Z2316,Z2316⟩⟩,⟨⟨Z146,Z3320,Z6873,Z146⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4276 u22 22) u86 86) u100 100),Z7690,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1659,Z5177,Z1659,Z1659⟩,⟨Z2454,(R (R Z6009 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R Z349 u72 72),Z3543,(R (R Z7063 u44 44) u108 108),(R Z349 u72 72)⟩,⟨(R Z1070 u86 86),Z4706,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1913,(R (R Z5345 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u113 Z2635 113),Z6255,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3703,(R Z7310 u88 88),(R u79 Z545 79)⟩,⟨(R u90 Z1334 90),(R (R Z4864 u72 72) u100 100),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2090,Z5463,Z2090,Z2090⟩,⟨(R u113 Z2940 113),Z6574,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3190,Z6791,(R u65 Z27 65)⟩,⟨(R u15 Z727 15),(R Z4048 u72 72),(R Z7544 u88 88),(R u15 Z727 15)⟩,⟨Z1494,Z5050,Z1494,Z1494⟩,⟨Z2347,(R Z5794 u102 102),Z2347,Z2347⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3380,(R Z6918 u88 88),(R (R Z192 u72 72) u100 100)⟩,⟨Z936,(R (R Z4305 u22 22) u86 86),Z7744,Z936⟩,⟨Z1736,Z5211,Z1736,Z1736⟩,⟨(R u49 Z2518 49),Z6066,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3589,Z7126,(R u1 Z421 1)⟩,⟨Z1168,(R (R Z4759 u72 72) u102 102),Z1168,Z1168⟩,⟨Z1935,(R (R Z5366 u22 22) u86 86),Z1935,Z1935⟩,⟨(R u49 Z2717 49),(R Z6354 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z591 u44 44),Z3745,(R (R Z7378 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1367,(R Z4884 u72 72),Z1367,Z1367⟩,⟨Z2134,(R Z5620 u102 102),Z2134,Z2134⟩,⟨(R Z2990 u26 26),(R (R Z6634 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3222,Z6818,(R u1 Z44 1)⟩,⟨(R u79 Z749 79),(R Z4150 u100 100),(R Z7566 u88 88),(R u79 Z749 79)⟩,⟨Z1530,(R (R Z5083 u22 22) u86 86),Z1530,Z1530⟩,⟨Z2364,Z5818,Z2364,Z2364⟩⟩,⟨⟨(R u65 Z237 65),Z3451,Z6975,(R u65 Z237 65)⟩,⟨Z970,(R Z4514 u100 100),(R (R Z7790 u44 44) u108 108),Z970⟩,⟨Z1787,Z5264,Z1787,Z1787⟩,⟨(R u113 Z2537 113),Z6118,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z477,Z3635,(R (R Z7183 u44 44) u108 108),Z477⟩,⟨Z1235,(R (R (R Z4786 u22 22) u72 72) u86 86),Z1235,Z1235⟩,⟨Z2004,(R (R (R Z5384 u22 22) u86 86) u102 102),Z2004,Z2004⟩,⟨(R (R Z2777 u22 22) u56 56),Z6406,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩⟩,⟨⟨(R u15 Z631 15),Z3810,(R (R Z7429 u44 44) u108 108),(R u15 Z631 15)⟩,⟨Z1399,Z4920,Z1399,Z1399⟩,⟨Z2168,(R Z5711 u100 100),Z2168,Z2168⟩,⟨(R u63 Z3019 63),(R (R Z6687 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z3247 63),Z6840,(R u1 Z100 1)⟩,⟨(R u15 Z767 15),Z4250,Z7650,(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5149 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2393,Z5954,Z2393,Z2393⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3496,Z7012,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u116 Z1005 116),(R Z4604 u102 102),(R (R Z7844 u44 44) u108 108),(R u116 Z1005 116)⟩,⟨(R Z1840 u44 44),(R (R Z5315 u22 22) u86 86),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2573 113),Z6162,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z500,Z3663,(R (R Z7252 u44 44) u108 108),Z500⟩,⟨(R u90 Z1318 90),(R Z4809 u72 72),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2034,(R (R Z5406 u22 22) u86 86),Z2034,Z2034⟩,⟨(R u127 Z2847 127),Z6494,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z689,Z3862,(R Z7497 u88 88),Z689⟩,⟨(R u90 Z1424 90),(R (R Z4950 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2212 u44 44),Z5737,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z6729,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3153 127),(R (R Z6759 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z713,(R Z3978 u72 72),(R Z7524 u88 88),Z713⟩,⟨Z1455,(R Z5017 u100 100),Z1455,Z1455⟩,⟨Z2326,(R Z5775 u100 100),Z2326,Z2326⟩⟩,⟨⟨Z160,Z3325,Z6879,Z160⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z4280 u22 22) u86 86) u102 102),(R (R Z7700 u44 44) u108 108),(R (R Z886 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5195 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6015,Z2478,Z2478⟩⟩,⟨⟨Z366,Z3553,(R Z7084 u88 88),Z366⟩,⟨Z1075,(R Z4740 u72 72),Z1075,Z1075⟩,⟨(R Z1922 u102 102),(R (R Z5350 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2682 116),Z6298,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u79 Z556 79),Z3716,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u79 Z556 79)⟩,⟨(R u90 Z1338 90),(R (R Z4869 u72 72) u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2105,(R Z5477 u102 102),Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z6586,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3197,(R Z6796 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z732 15),(R (R Z4059 u22 22) u86 86),(R Z7548 u88 88),(R u15 Z732 15)⟩,⟨Z1499,Z5062,Z1499,Z1499⟩,⟨Z2351,(R Z5798 u102 102),Z2351,Z2351⟩⟩,⟨⟨(R u1 Z200 1),Z3397,(R Z6932 u88 88),(R u1 Z200 1)⟩,⟨Z941,(R (R Z4310 u22 22) u86 86),Z7752,Z941⟩,⟨(R (R Z1761 u100 100) u102 102),Z5218,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2525 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3598,(R (R Z7140 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R Z1177 u88 88),(R Z4772 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z1939,(R (R Z5371 u22 22) u86 86),Z1939,Z1939⟩,⟨(R u113 Z2731 113),(R Z6363 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z605,Z3758,(R (R Z7390 u44 44) u108 108),Z605⟩,⟨Z1375,(R Z4889 u72 72),Z1375,Z1375⟩,⟨Z2142,Z5633,Z2142,Z2142⟩,⟨(R u90 Z2998 90),(R (R Z6654 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3226 u128 128),(R (R Z6824 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u79 Z754 79),Z4160,(R (R Z7600 u44 44) u108 108),(R u79 Z754 79)⟩,⟨(R u90 Z1538 90),Z5090,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2368,Z5830,Z2368,Z2368⟩⟩,⟨⟨Z249,Z3458,Z6985,Z249⟩,⟨Z975,Z4546,(R (R Z7803 u44 44) u108 108),Z975⟩,⟨Z1808,(R Z5270 u100 100),Z1808,Z1808⟩,⟨Z2541,Z6130,Z2541,Z2541⟩⟩,⟨⟨(R Z483 u26 26),Z3642,(R Z7203 u88 88),(R Z483 u26 26)⟩,⟨(R Z1259 u26 26),(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2010,(R (R (R Z5389 u22 22) u86 86) u102 102),Z2010,Z2010⟩,⟨(R u120 Z2790 120),Z6450,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u79 Z647 79),Z3817,(R (R Z7448 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1403,Z4936,Z1403,Z1403⟩,⟨Z2172,(R Z5716 u100 100),Z2172,Z2172⟩,⟨(R u63 Z3035 63),Z6713,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3257 127),Z6846,(R u1 Z104 1)⟩,⟨(R u79 Z788 79),(R (R Z4262 u22 22) u86 86),Z7665,(R u79 Z788 79)⟩,⟨Z1623,(R Z5153 u100 100),Z1623,Z1623⟩,⟨(R Z2398 u102 102),Z5970,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z300,Z3503,Z7020,Z300⟩,⟨(R u116 Z1012 116),(R Z4618 u102 102),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1873,(R (R Z5319 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u113 Z2577 113),Z6190,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3670,(R (R Z7267 u44 44) u108 108),(R u90 Z504 90)⟩,⟨(R u90 Z1322 90),(R (R Z4849 u72 72) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2041,(R (R Z5414 u22 22) u86 86),Z2041,Z2041⟩,⟨(R u120 (R u116 Z2886 116) 120),(R (R Z6515 u44 44) u108 108),(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨Z693,Z3868,(R Z7503 u88 88),Z693⟩,⟨Z1428,Z4962,Z1428,Z1428⟩,⟨Z2231,(R (R Z5754 u100 100) u102 102),Z2231,Z2231⟩,⟨(R (R Z3092 u44 44) u52 52),Z6735,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3164 127),(R (R Z6774 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z717,(R (R (R Z3988 u22 22) u72 72) u86 86),(R Z7529 u88 88),Z717⟩,⟨Z1470,(R Z5027 u102 102),Z1470,Z1470⟩,⟨Z2330,(R Z5782 u100 100),Z2330,Z2330⟩⟩,⟨⟨Z165,Z3342,Z6891,Z165⟩,⟨(R u90 Z904 90),(R (R Z4286 u22 22) u86 86),(R (R Z7723 u44 44) u108 108),(R u90 Z904 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5199 u22 22) u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6034,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨Z375,Z3560,(R (R (R Z7090 u44 44) u88 88) u108 108),Z375⟩,⟨Z1136,(R Z4746 u72 72),Z1136,Z1136⟩,⟨Z1927,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1927,Z1927⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6311,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨Z567,Z3722,Z7336,Z567⟩,⟨Z1343,(R (R Z4875 u72 72) u102 102),Z1343,Z1343⟩,⟨Z2110,(R Z5599 u102 102),Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z6602,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3208,(R Z6800 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z741 15),Z4090,(R Z7553 u88 88),(R u15 Z741 15)⟩,⟨Z1510,(R (R Z5075 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2356,(R Z5803 u102 102),Z2356,Z2356⟩⟩,⟨⟨(R u1 Z211 1),Z3417,(R Z6949 u88 88),(R u1 Z211 1)⟩,⟨Z952,Z4368,(R (R Z7762 u44 44) u108 108),Z952⟩,⟨Z1771,Z5247,Z1771,Z1771⟩,⟨(R u113 Z2529 113),Z6095,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3615,(R (R Z7158 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1187,(R Z4776 u72 72),Z1187,Z1187⟩,⟨Z1943,(R (R (R Z5375 u22 22) u86 86) u100 100),Z1943,Z1943⟩,⟨(R u113 Z2739 113),(R Z6378 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z614 u108 108),Z3762,(R Z7400 u88 88),(R Z614 u108 108)⟩,⟨Z1383,(R Z4897 u72 72),Z1383,Z1383⟩,⟨Z2146,(R (R Z5663 u100 100) u102 102),Z2146,Z2146⟩,⟨(R u90 Z3004 90),Z6666,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3233 63),Z6830,(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4188,(R (R Z7625 u44 44) u108 108),(R u15 Z759 15)⟩,⟨(R Z1550 u86 86),(R Z5117 u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2377,Z5849,Z2377,Z2377⟩⟩,⟨⟨Z262,Z3464,Z6994,Z262⟩,⟨Z982,(R Z4570 u100 100),(R (R Z7818 u44 44) u108 108),Z982⟩,⟨(R Z1814 u100 100),(R Z5277 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2549 49),Z6138,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3649,(R Z7209 u88 88),(R u90 Z488 90)⟩,⟨(R u90 Z1265 90),(R (R (R Z4794 u22 22) u72 72) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2024,(R (R Z5393 u22 22) u86 86),Z2024,Z2024⟩,⟨(R u63 Z2823 63),Z6466,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z669,Z3845,(R (R Z7479 u44 44) u108 108),Z669⟩,⟨Z1413,(R (R Z4941 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2182,(R Z5723 u102 102),Z2182,Z2182⟩,⟨(R u127 Z3049 127),Z6719,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3265 63),(R (R Z6851 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R Z810 u72 72),(R (R Z4268 u22 22) u86 86),Z7671,(R Z810 u72 72)⟩,⟨Z1629,(R Z5161 u102 102),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5986,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3519,(R (R Z7030 u44 44) u108 108),(R u15 Z317 15)⟩,⟨Z1037,Z4628,Z1037,Z1037⟩,⟨Z1891,(R (R Z5323 u22 22) u86 86),Z1891,Z1891⟩,⟨(R u49 Z2610 49),Z6210,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3683,(R (R Z7285 u44 44) u108 108),(R u15 Z517 15)⟩,⟨(R u90 Z1326 90),(R Z4853 u72 72),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2051 u56 56),Z5453,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z6547,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨Z697,Z3878,(R (R (R Z7507 u44 44) u88 88) u108 108),Z697⟩,⟨(R u90 Z1432 90),Z4991,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2238 u108 108),(R (R Z5760 u100 100) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3097 u44 44) u52 52),Z6740,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3177,Z6783,(R u65 Z23 65)⟩,⟨Z721,(R Z4024 u72 72),(R Z7537 u88 88),Z721⟩,⟨Z1479,Z5034,Z1479,Z1479⟩,⟨Z2342,(R Z5789 u102 102),Z2342,Z2342⟩⟩,⟨⟨(R Z188 u72 72),Z3372,Z6901,(R Z188 u72 72)⟩,⟨Z922,(R (R Z4294 u22 22) u86 86),Z7733,Z922⟩,⟨Z1726,(R (R Z5203 u22 22) u86 86),Z1726,Z1726⟩,⟨(R u49 Z2510 49),Z6054,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z379,Z3578,(R (R Z7102 u44 44) u108 108),Z379⟩,⟨Z1150,(R (R (R Z4752 u22 22) u72 72) u86 86),Z1150,Z1150⟩,⟨Z1931,(R (R Z5362 u22 22) u86 86),Z1931,Z1931⟩,⟨(R u49 Z2706 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z579,Z3738,(R (R Z7348 u44 44) u108 108),Z579⟩,⟨Z1356,(R Z4879 u72 72),Z1356,Z1356⟩,⟨Z2121,Z5607,Z2121,Z2121⟩,⟨Z2977,(R (R Z6611 u44 44) u108 108),Z2977,Z2977⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3212,(R Z6805 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z745 79),(R (R Z4126 u22 22) u86 86),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u79 Z745 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5079 u22 22) u86 86) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2360,(R Z5810 u102 102),Z2360,Z2360⟩⟩,⟨⟨(R u65 Z226 65),Z3433,(R Z6955 u88 88),(R u65 Z226 65)⟩,⟨Z965,Z4454,(R (R Z7777 u44 44) u108 108),Z965⟩,⟨Z1775,(R Z5259 u102 102),Z1775,Z1775⟩,⟨(R u113 Z2533 113),Z6107,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3619,Z7168,(R u65 Z452 65)⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z4780 u72 72),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z1978,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1978,Z1978⟩,⟨Z2750,(R Z6386 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z618,Z3769,(R Z7407 u88 88),Z618⟩,⟨Z1390,Z4909,Z1390,Z1390⟩,⟨Z2156,Z5691,Z2156,Z2156⟩,⟨(R u90 Z3009 90),(R (R Z6675 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3238 63),(R (R Z6834 u44 44) u108 108),Z88⟩,⟨(R u15 Z763 15),(R (R Z4192 u22 22) u86 86),Z7644,(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5128 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,Z5879,Z2384,Z2384⟩⟩,⟨⟨(R Z272 u22 22),Z3489,(R (R Z7004 u44 44) u108 108),(R Z272 u22 22)⟩,⟨Z998,(R Z4594 u102 102),Z7828,Z998⟩,⟨Z1822,(R Z5283 u102 102),Z1822,Z1822⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6150 u44 44) u108 108),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z496,Z3654,(R Z7214 u88 88),Z496⟩,⟨Z1287,(R Z4802 u72 72),Z1287,Z1287⟩,⟨Z2029,(R (R Z5401 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z6476 u44 44) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z682,Z3854,(R Z7490 u88 88),Z682⟩,⟨(R Z1418 u26 26),(R (R Z4945 u22 22) u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2186 u108 108),Z5730,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3057 127),Z6724,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z3271 63),Z6861,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4272 u22 22) u86 86),(R (R Z7680 u44 44) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5170,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5999,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3525,(R (R Z7048 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R Z1048 u22 22),Z4658,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1896,(R (R Z5341 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6218,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u15 Z531 15),Z3691,Z7296,(R u15 Z531 15)⟩,⟨(R u90 Z1330 90),(R (R Z4860 u72 72) u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2084,Z5457,Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z6555,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z705,Z3882,(R Z7514 u88 88),Z705⟩,⟨(R u90 Z1436 90),(R Z5003 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2300,(R Z5764 u100 100),Z2300,Z2300⟩,⟨(R (R Z3120 u108 108) u128 128),Z6746,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3140 63),Z6754,(R u1 Z4 1)⟩,⟨Z710,(R (R Z3910 u22 22) u86 86),(R Z7520 u88 88),Z710⟩,⟨Z1447,(R Z5014 u100 100),Z1447,Z1447⟩,⟨Z2318,(R Z5770 u100 100),Z2318,Z2318⟩⟩,⟨⟨Z150,Z3322,(R (R Z6874 u44 44) u108 108),Z150⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4277 u22 22) u86 86) u102 102),(R (R Z7692 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5183,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u44 44),(R (R Z6010 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨Z356,Z3546,Z7067,Z356⟩,⟨(R Z1071 u86 86),Z4718,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1918 u102 102),(R (R Z5346 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3704,(R Z7311 u88 88),(R u79 Z550 79)⟩,⟨(R u90 Z1335 90),(R (R Z4866 u72 72) u100 100),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2093,(R (R Z5464 u100 100) u102 102),Z2093,Z2093⟩,⟨(R u113 Z2943 113),Z6578,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3194,(R Z6793 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z728 15),Z4052,(R Z7545 u88 88),(R u15 Z728 15)⟩,⟨Z1495,Z5052,Z1495,Z1495⟩,⟨Z2348,(R Z5795 u102 102),Z2348,Z2348⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3392,Z6921,(R (R Z193 u72 72) u100 100)⟩,⟨Z937,(R (R Z4306 u22 22) u86 86),Z7746,Z937⟩,⟨Z1737,(R Z5212 u100 100),Z1737,Z1737⟩,⟨(R u49 Z2520 49),Z6071,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3591,Z7129,(R u1 Z423 1)⟩,⟨Z1171,(R Z4764 u72 72),Z1171,Z1171⟩,⟨Z1936,(R (R Z5367 u22 22) u86 86),Z1936,Z1936⟩,⟨(R u49 Z2718 49),(R Z6358 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z593,Z3746,Z7381,Z593⟩,⟨Z1369,(R Z4885 u72 72),Z1369,Z1369⟩,⟨Z2135,(R Z5621 u102 102),Z2135,Z2135⟩,⟨Z2992,(R (R Z6635 u44 44) u108 108),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3223,Z6819,(R u1 Z45 1)⟩,⟨(R u79 Z750 79),(R Z4152 u100 100),(R (R Z7583 u44 44) u108 108),(R u79 Z750 79)⟩,⟨(R u90 Z1532 90),(R (R Z5084 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2365,Z5823,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z238 65),Z3452,(R (R Z6977 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z971,Z4522,(R (R Z7798 u44 44) u108 108),Z971⟩,⟨Z1788,Z5267,Z1788,Z1788⟩,⟨(R u113 Z2538 113),Z6122,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3637,(R Z7188 u88 88),(R Z480 u26 26)⟩,⟨Z1247,(R (R (R Z4787 u22 22) u72 72) u86 86),Z1247,Z1247⟩,⟨Z2006,(R (R (R Z5385 u22 22) u86 86) u102 102),Z2006,Z2006⟩,⟨(R Z2778 u22 22),(R (R Z6430 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z634 15),Z3813,Z7436,(R u15 Z634 15)⟩,⟨Z1400,(R (R Z4921 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2169,(R Z5712 u100 100),Z2169,Z2169⟩,⟨(R u63 Z3023 63),Z6695,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3253 127),Z6841,(R u1 Z101 1)⟩,⟨(R u15 Z768 15),(R (R Z4254 u22 22) u86 86),(R (R Z7655 u44 44) u108 108),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5150 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2395 u102 102),Z5957,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3498,Z7014,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u116 Z1006 116),(R Z4606 u102 102),(R (R Z7845 u44 44) u108 108),(R u116 Z1006 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5316 u22 22) u86 86),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u113 Z2574 113),Z6166,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3665,Z7255,(R u90 Z501 90)⟩,⟨(R u90 Z1319 90),(R Z4827 u72 72),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2035,(R (R Z5408 u22 22) u86 86),Z2035,Z2035⟩,⟨(R u127 Z2849 127),Z6507,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z690,Z3863,(R Z7499 u88 88),Z690⟩,⟨Z1425,(R (R Z4951 u22 22) u86 86),Z1425,Z1425⟩,⟨(R Z2214 u44 44),Z5746,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z6731,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3154 127),Z6762,(R u1 Z9 1)⟩,⟨Z714,(R Z3982 u72 72),(R Z7525 u88 88),Z714⟩,⟨Z1456,(R Z5019 u100 100),Z1456,Z1456⟩,⟨Z2327,(R Z5778 u100 100),Z2327,Z2327⟩⟩,⟨⟨Z161,Z3326,Z6883,Z161⟩,⟨(R Z887 u22 22),(R (R Z4282 u22 22) u86 86),(R (R Z7707 u44 44) u108 108),(R Z887 u22 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5196 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u44 44),Z6022,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z369,Z3555,(R Z7085 u88 88),Z369⟩,⟨Z1129,(R (R Z4741 u72 72) u100 100),Z1129,Z1129⟩,⟨Z1923,(R (R Z5351 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u120 (R u116 Z2684 116) 120),Z6302,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R u79 Z557 79),Z3718,(R Z7319 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1339 90),(R (R Z4871 u72 72) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2107,Z5587,Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z6594,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3198,(R Z6797 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z734 15),(R (R Z4060 u22 22) u86 86),(R Z7550 u88 88),(R u15 Z734 15)⟩,⟨Z1500,(R Z5063 u100 100),Z1500,Z1500⟩,⟨Z2352,(R Z5800 u102 102),Z2352,Z2352⟩⟩,⟨⟨(R u1 Z201 1),Z3399,(R (R Z6941 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z948,(R (R Z4312 u22 22) u86 86),(R (R Z7754 u44 44) u108 108),Z948⟩,⟨(R Z1763 u102 102),Z5236,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2526 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3602,(R (R Z7147 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R Z1179 u88 88),(R Z4773 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z1940,(R (R Z5372 u22 22) u86 86),Z1940,Z1940⟩,⟨(R u113 Z2732 113),(R Z6366 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z608,Z3759,(R (R Z7391 u44 44) u108 108),Z608⟩,⟨Z1376,(R Z4890 u72 72),Z1376,Z1376⟩,⟨Z2143,Z5643,Z2143,Z2143⟩,⟨(R u90 Z3001 90),(R (R Z6655 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3227 u128 128),Z6825,(R u65 Z65 65)⟩,⟨(R u79 Z755 79),Z4164,(R (R Z7613 u44 44) u108 108),(R u79 Z755 79)⟩,⟨(R u90 Z1539 90),(R Z5093 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2369,Z5831,Z2369,Z2369⟩⟩,⟨⟨Z251,Z3460,(R (R Z6987 u44 44) u108 108),Z251⟩,⟨Z976,Z4550,(R (R Z7808 u44 44) u108 108),Z976⟩,⟨Z1809,(R Z5272 u100 100),Z1809,Z1809⟩,⟨(R u49 Z2546 49),Z6131,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3644,(R Z7204 u88 88),(R Z484 u26 26)⟩,⟨(R Z1260 u26 26),(R (R (R Z4791 u22 22) u72 72) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2015,(R (R Z5390 u22 22) u86 86),Z2015,Z2015⟩,⟨(R (R Z2804 u86 86) u102 102),Z6454,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z648 79),Z3823,Z7454,(R u79 Z648 79)⟩,⟨Z1404,(R (R Z4937 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2179,(R Z5717 u102 102),Z2179,Z2179⟩,⟨(R u63 Z3036 63),Z6714,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨Z113,(R u127 Z3259 127),Z6847,Z113⟩,⟨(R u79 Z790 79),(R (R Z4263 u22 22) u86 86),Z7667,(R u79 Z790 79)⟩,⟨Z1624,(R Z5155 u100 100),Z1624,Z1624⟩,⟨(R Z2399 u102 102),(R Z5974 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3505,(R (R Z7022 u44 44) u108 108),(R u15 Z305 15)⟩,⟨(R u116 Z1016 116),(R Z4620 u102 102),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1874,(R (R Z5320 u22 22) u86 86),Z1874,Z1874⟩,⟨Z2594,Z6194,Z2594,Z2594⟩⟩,⟨⟨Z507,Z3671,(R (R Z7273 u44 44) u108 108),Z507⟩,⟨(R u90 Z1323 90),(R (R Z4850 u72 72) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2043,(R (R Z5417 u22 22) u86 86),Z2043,Z2043⟩,⟨(R u120 Z2888 120),Z6526,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z694,Z3873,(R Z7504 u88 88),Z694⟩,⟨Z1429,(R Z4981 u100 100),Z1429,Z1429⟩,⟨Z2235,(R (R Z5756 u100 100) u102 102),Z2235,Z2235⟩,⟨(R Z3094 u44 44),Z6737,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3165 127),(R Z6779 u88 88),(R u65 Z20 65)⟩,⟨Z718,(R Z4006 u72 72),(R Z7530 u88 88),Z718⟩,⟨Z1471,(R Z5028 u102 102),Z1471,Z1471⟩,⟨Z2338,(R Z5784 u100 100),Z2338,Z2338⟩⟩,⟨⟨Z167,Z3345,Z6893,Z167⟩,⟨(R u90 Z905 90),(R (R Z4287 u22 22) u86 86),(R (R Z7725 u44 44) u108 108),(R u90 Z905 90)⟩,⟨Z1712,(R (R Z5200 u22 22) u86 86),Z1712,Z1712⟩,⟨(R Z2504 u128 128),Z6042,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z376,Z3561,(R Z7091 u88 88),Z376⟩,⟨Z1141,(R Z4747 u72 72),Z1141,Z1141⟩,⟨Z1928,(R (R Z5356 u22 22) u86 86),Z1928,Z1928⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6318,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z568,Z3724,(R (R Z7338 u44 44) u108 108),Z568⟩,⟨Z1349,(R Z4876 u72 72),Z1349,Z1349⟩,⟨Z2112,Z5600,Z2112,Z2112⟩,⟨Z2961,Z6603,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3209,(R (R (R Z6801 u44 44) u88 88) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z742 79),Z4096,(R Z7555 u88 88),(R u79 Z742 79)⟩,⟨Z1516,(R (R Z5076 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2357,(R Z5806 u102 102),Z2357,Z2357⟩⟩,⟨⟨(R u1 Z213 1),Z3418,(R Z6951 u88 88),(R u1 Z213 1)⟩,⟨Z960,Z4426,Z7764,Z960⟩,⟨Z1772,(R Z5248 u100 100),Z1772,Z1772⟩,⟨(R u113 Z2530 113),Z6098,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3616,(R (R Z7163 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1188,(R Z4777 u72 72),Z1188,Z1188⟩,⟨Z1944,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1944,Z1944⟩,⟨(R u113 Z2743 113),(R Z6379 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z615 u108 108),Z3763,(R Z7404 u88 88),(R Z615 u108 108)⟩,⟨Z1387,(R Z4900 u72 72),Z1387,Z1387⟩,⟨Z2153,(R Z5665 u100 100),Z2153,Z2153⟩,⟨(R u90 Z3006 90),Z6667,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3234 63),Z6831,(R u65 Z69 65)⟩,⟨(R u15 Z760 15),(R (R Z4189 u22 22) u86 86),(R (R Z7626 u44 44) u108 108),(R u15 Z760 15)⟩,⟨Z1553,(R Z5118 u102 102),Z1553,Z1553⟩,⟨Z2378,Z5853,Z2378,Z2378⟩⟩,⟨⟨(R Z268 u22 22),Z3465,(R (R Z6996 u44 44) u108 108),(R Z268 u22 22)⟩,⟨Z984,(R Z4574 u100 100),(R (R Z7823 u44 44) u108 108),Z984⟩,⟨(R Z1815 u100 100),(R Z5278 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2550 49),Z6139,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z489,Z3651,(R (R (R Z7210 u44 44) u88 88) u108 108),Z489⟩,⟨(R u90 Z1267 90),(R (R (R Z4795 u22 22) u72 72) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2025,(R (R Z5395 u22 22) u86 86),Z2025,Z2025⟩,⟨(R u63 Z2824 63),Z6470,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z671,Z3847,(R (R Z7481 u44 44) u108 108),Z671⟩,⟨Z1414,(R (R (R Z4942 u22 22) u86 86) u100 100),Z1414,Z1414⟩,⟨(R Z2183 u108 108),(R Z5724 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3050 127),Z6720,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3267 63),Z6854,(R u65 Z118 65)⟩,⟨Z811,(R (R Z4269 u22 22) u86 86),Z7672,Z811⟩,⟨Z1630,(R Z5164 u102 102),Z1630,Z1630⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5987,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3521,Z7032,(R u15 Z318 15)⟩,⟨(R Z1044 u22 22),Z4646,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1892,(R (R Z5325 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6211,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u15 Z518 15),Z3684,(R (R Z7286 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u90 Z1327 90),(R Z4854 u72 72),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u120 Z2064 120),(R Z5454 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2912,(R (R Z6549 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z702,Z3879,(R Z7510 u88 88),Z702⟩,⟨(R u90 Z1433 90),(R Z4992 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2240 u108 108),(R Z5761 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u116 Z3099 116),Z6742,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3182,Z6785,(R u65 Z24 65)⟩,⟨Z722,(R Z4028 u72 72),(R Z7539 u88 88),Z722⟩,⟨Z1482,Z5035,Z1482,Z1482⟩,⟨Z2343,(R Z5790 u102 102),Z2343,Z2343⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3375,(R Z6903 u88 88),(R (R Z189 u72 72) u100 100)⟩,⟨Z923,(R (R Z4296 u22 22) u86 86),(R (R Z7736 u44 44) u108 108),Z923⟩,⟨Z1727,(R (R Z5204 u22 22) u86 86),Z1727,Z1727⟩,⟨(R u49 Z2511 49),Z6058,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z406,Z3579,Z7111,Z406⟩,⟨Z1154,(R Z4756 u72 72),Z1154,Z1154⟩,⟨Z1932,(R (R (R Z5363 u22 22) u86 86) u100 100),Z1932,Z1932⟩,⟨(R u49 Z2707 49),Z6334,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3739,(R (R Z7357 u44 44) u108 108),(R Z587 u44 44)⟩,⟨Z1363,(R Z4881 u72 72),Z1363,Z1363⟩,⟨Z2130,(R (R Z5608 u100 100) u102 102),Z2130,Z2130⟩,⟨Z2979,Z6615,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3213,Z6807,(R u1 Z41 1)⟩,⟨(R u79 Z746 79),(R (R Z4128 u22 22) u86 86),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z746 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5080 u22 22) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2361,(R Z5812 u102 102),Z2361,Z2361⟩⟩,⟨⟨(R u65 Z227 65),Z3434,(R Z6957 u88 88),(R u65 Z227 65)⟩,⟨Z966,Z4466,(R (R Z7782 u44 44) u108 108),Z966⟩,⟨Z1782,Z5260,Z1782,Z1782⟩,⟨(R u113 Z2534 113),Z6110,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z459,Z3620,(R Z7174 u88 88),Z459⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z4782 u72 72),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z1999,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1999,Z1999⟩,⟨Z2753,(R Z6394 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z620 15),Z3771,(R Z7409 u88 88),(R u15 Z620 15)⟩,⟨Z1392,Z4910,Z1392,Z1392⟩,⟨(R Z2157 u44 44),(R (R Z5708 u100 100) u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u90 Z3010 90),(R (R Z6682 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3239 63),Z6835,(R u1 Z89 1)⟩,⟨(R u15 Z764 15),(R Z4220 u102 102),Z7645,(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5138 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,Z5931,Z2386,Z2386⟩⟩,⟨⟨(R Z273 u22 22),Z3491,Z7007,(R Z273 u22 22)⟩,⟨Z999,(R Z4596 u102 102),(R (R Z7833 u44 44) u108 108),Z999⟩,⟨Z1825,Z5288,Z1825,Z1825⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6151 u44 44) u108 108),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u90 Z497 90),Z3656,Z7231,(R u90 Z497 90)⟩,⟨(R u90 Z1315 90),(R (R Z4803 u72 72) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2030,(R (R Z5402 u22 22) u86 86),Z2030,Z2030⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6478,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z683,Z3858,(R Z7494 u88 88),Z683⟩,⟨(R u90 Z1421 90),(R (R Z4946 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2187,Z5731,Z2187,Z2187⟩,⟨(R u127 Z3061 127),Z6725,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z3274 63),(R (R Z6864 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4273 u22 22) u86 86) u100 100),(R (R Z7681 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1655 u128 128),Z5171,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6002,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3536,Z7052,(R u79 Z343 79)⟩,⟨Z1063,Z4660,Z1063,Z1063⟩,⟨Z1897,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2632 113),Z6219,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3697,(R Z7307 u88 88),(R u79 Z539 79)⟩,⟨(R u90 Z1331 90),(R (R Z4861 u72 72) u100 100),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2086,Z5458,Z2086,Z2086⟩,⟨(R u49 Z2921 49),Z6562,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z706,Z3883,(R Z7515 u88 88),Z706⟩,⟨Z1437,Z5008,Z1437,Z1437⟩,⟨Z2312,(R Z5766 u100 100),Z2312,Z2312⟩,⟨Z3124,Z6747,Z3124,Z3124⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3151 127),Z6755,(R u1 Z5 1)⟩,⟨Z711,(R (R Z3911 u22 22) u86 86),(R Z7521 u88 88),Z711⟩,⟨Z1452,(R Z5015 u100 100),Z1452,Z1452⟩,⟨Z2319,(R Z5773 u100 100),Z2319,Z2319⟩⟩,⟨⟨Z158,Z3323,(R (R Z6876 u44 44) u108 108),Z158⟩,⟨Z864,(R (R (R Z4278 u22 22) u86 86) u102 102),Z7695,Z864⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5189,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u44 44),(R (R Z6011 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨Z359,Z3547,(R Z7068 u88 88),Z359⟩,⟨(R Z1072 u86 86),(R Z4733 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1919 u102 102),(R (R Z5347 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R Z6275 u44 44) u108 108),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u79 Z551 79),Z3706,(R Z7313 u88 88),(R u79 Z551 79)⟩,⟨(R u90 Z1336 90),(R (R Z4867 u72 72) u100 100),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2096,(R Z5468 u100 100),Z2096,Z2096⟩,⟨(R u113 Z2946 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3195,(R Z6794 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z730 15),(R (R Z4057 u22 22) u86 86),(R Z7546 u88 88),(R u15 Z730 15)⟩,⟨Z1496,(R (R Z5057 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2349,(R Z5796 u102 102),Z2349,Z2349⟩⟩,⟨⟨Z194,Z3394,Z6925,Z194⟩,⟨Z939,(R (R Z4307 u22 22) u86 86),(R (R Z7749 u44 44) u108 108),Z939⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5213 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2522 49),Z6075,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3593,(R (R Z7132 u44 44) u108 108),(R u1 Z424 1)⟩,⟨Z1174,(R Z4767 u72 72),Z1174,Z1174⟩,⟨Z1937,(R (R Z5368 u22 22) u86 86),Z1937,Z1937⟩,⟨(R u49 Z2719 49),(R Z6359 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z599,Z3749,(R (R Z7383 u44 44) u108 108),Z599⟩,⟨Z1370,(R Z4887 u72 72),Z1370,Z1370⟩,⟨Z2136,(R Z5623 u102 102),Z2136,Z2136⟩,⟨(R u90 Z2995 90),(R (R Z6636 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3224 u128 128),Z6821,(R u65 Z62 65)⟩,⟨(R u79 Z751 79),(R Z4156 u102 102),Z7591,(R u79 Z751 79)⟩,⟨(R u90 Z1533 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2366,Z5827,Z2366,Z2366⟩⟩,⟨⟨(R u65 Z239 65),Z3454,Z6982,(R u65 Z239 65)⟩,⟨Z972,Z4530,Z7799,Z972⟩,⟨Z1789,(R (R Z5268 u100 100) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2539 113),Z6123,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z481,Z3639,(R (R Z7197 u44 44) u108 108),Z481⟩,⟨(R Z1256 u26 26),(R (R (R Z4788 u22 22) u72 72) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2007,(R (R (R Z5386 u22 22) u86 86) u102 102),Z2007,Z2007⟩,⟨(R (R Z2779 u22 22) u56 56),(R (R Z6431 u44 44) u108 108),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩⟩,⟨⟨(R u79 Z645 79),Z3814,(R (R Z7439 u44 44) u108 108),(R u79 Z645 79)⟩,⟨Z1401,Z4926,Z1401,Z1401⟩,⟨Z2170,(R Z5713 u100 100),Z2170,Z2170⟩,⟨(R u63 Z3024 63),Z6698,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3254 127),Z6842,(R u1 Z102 1)⟩,⟨(R u79 Z785 79),(R (R Z4256 u22 22) u86 86),Z7660,(R u79 Z785 79)⟩,⟨Z1606,(R Z5151 u100 100),Z1606,Z1606⟩,⟨(R Z2396 u102 102),Z5959,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3500,(R (R Z7017 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1010,(R Z4608 u102 102),(R (R Z7848 u44 44) u108 108),Z1010⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z5317 u22 22) u86 86) u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u113 Z2575 113),Z6175,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3666,Z7256,(R u90 Z502 90)⟩,⟨(R u90 Z1320 90),(R Z4831 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2037,(R (R Z5411 u22 22) u86 86),Z2037,Z2037⟩,⟨(R u127 Z2850 127),Z6510,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z691,Z3864,(R Z7501 u88 88),Z691⟩,⟨Z1426,Z4953,Z1426,Z1426⟩,⟨Z2229,Z5749,Z2229,Z2229⟩,⟨Z3075,Z6733,Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3162 127),(R Z6765 u88 88),(R u1 Z12 1)⟩,⟨Z715,(R (R (R Z3986 u22 22) u72 72) u86 86),(R (R (R Z7526 u44 44) u88 88) u108 108),Z715⟩,⟨Z1464,(R Z5021 u102 102),Z1464,Z1464⟩,⟨Z2328,(R Z5779 u100 100),Z2328,Z2328⟩⟩,⟨⟨Z162,Z3327,Z6884,Z162⟩,⟨(R Z888 u26 26),(R (R Z4284 u22 22) u86 86),(R (R Z7713 u44 44) u108 108),(R Z888 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5197 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2495,Z6026,Z2495,Z2495⟩⟩,⟨⟨Z372,Z3557,(R Z7088 u88 88),Z372⟩,⟨Z1130,(R (R Z4742 u72 72) u102 102),Z1130,Z1130⟩,⟨Z1925,(R (R Z5352 u22 22) u86 86),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2686 116) 120),Z6306,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨Z562,Z3719,Z7321,Z562⟩,⟨(R u90 Z1340 90),(R (R Z4872 u72 72) u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2108,Z5597,Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z6595,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3200,(R Z6798 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z735 15),Z4070,(R Z7551 u88 88),(R u15 Z735 15)⟩,⟨Z1503,Z5072,Z1503,Z1503⟩,⟨Z2354,(R Z5801 u102 102),Z2354,Z2354⟩⟩,⟨⟨(R u1 Z206 1),Z3412,(R Z6947 u88 88),(R u1 Z206 1)⟩,⟨Z950,(R Z4330 u100 100),(R (R Z7759 u44 44) u108 108),Z950⟩,⟨Z1765,(R Z5238 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z6086,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3613,Z7150,(R u65 Z440 65)⟩,⟨(R Z1180 u88 88),(R (R Z4774 u72 72) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z1941,(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),Z1941,Z1941⟩,⟨(R u113 Z2733 113),(R Z6371 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z612,Z3760,(R Z7398 u88 88),Z612⟩,⟨Z1377,(R Z4894 u72 72),Z1377,Z1377⟩,⟨Z2144,Z5652,Z2144,Z2144⟩,⟨Z3002,Z6658,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3229 u128 128),Z6827,(R u65 Z66 65)⟩,⟨(R u79 Z757 79),Z4176,(R (R Z7618 u44 44) u108 108),(R u79 Z757 79)⟩,⟨Z1542,Z5101,Z1542,Z1542⟩,⟨Z2370,Z5837,Z2370,Z2370⟩⟩,⟨⟨Z256,Z3462,Z6990,Z256⟩,⟨Z978,(R (R Z4554 u100 100) u102 102),(R (R Z7810 u44 44) u108 108),Z978⟩,⟨(R Z1812 u100 100),(R Z5273 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2547 49),Z6134,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3645,(R Z7205 u88 88),(R Z485 u26 26)⟩,⟨(R u90 Z1262 90),(R (R (R Z4792 u22 22) u72 72) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2016,(R (R Z5391 u22 22) u86 86),Z2016,Z2016⟩,⟨Z2806,Z6458,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z658 79),Z3830,(R (R Z7469 u44 44) u108 108),(R u79 Z658 79)⟩,⟨Z1411,(R (R Z4939 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2180,(R Z5718 u102 102),Z2180,Z2180⟩,⟨(R u63 Z3037 63),Z6716,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3261 127),Z6848,(R u65 Z115 65)⟩,⟨(R u79 Z791 79),(R (R Z4264 u22 22) u86 86),(R (R Z7668 u44 44) u108 108),(R u79 Z791 79)⟩,⟨Z1627,(R Z5156 u100 100),Z1627,Z1627⟩,⟨(R Z2400 u102 102),Z5978,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3510,(R (R Z7027 u44 44) u108 108),(R u15 Z308 15)⟩,⟨(R Z1017 u88 88),Z4622,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1879,(R (R Z5321 u22 22) u86 86),Z1879,Z1879⟩,⟨(R u49 Z2607 49),Z6198,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z512,Z3680,(R (R Z7278 u44 44) u108 108),Z512⟩,⟨(R u90 Z1324 90),(R Z4851 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2045,Z5432,Z2045,Z2045⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6530,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z695,Z3874,(R Z7505 u88 88),Z695⟩,⟨Z1430,(R Z4982 u102 102),Z1430,Z1430⟩,⟨(R Z2236 u108 108),(R (R Z5757 u100 100) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3095 u44 44) u52 52),Z6738,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3166 127),Z6780,(R u65 Z21 65)⟩,⟨Z719,(R (R Z4010 u72 72) u100 100),(R Z7532 u88 88),Z719⟩,⟨Z1473,Z5030,Z1473,Z1473⟩,⟨Z2339,(R Z5785 u100 100),Z2339,Z2339⟩⟩,⟨⟨Z175,Z3352,(R (R Z6896 u44 44) u108 108),Z175⟩,⟨(R Z913 u86 86),(R (R Z4288 u22 22) u86 86),(R (R Z7726 u44 44) u108 108),(R Z913 u86 86)⟩,⟨Z1723,(R (R Z5201 u22 22) u86 86),Z1723,Z1723⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6046 u88 88),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z377,Z3572,(R Z7093 u88 88),Z377⟩,⟨Z1142,(R Z4750 u72 72),Z1142,Z1142⟩,⟨Z1929,(R (R Z5359 u22 22) u86 86),Z1929,Z1929⟩,⟨Z2700,Z6322,Z2700,Z2700⟩⟩,⟨⟨Z576,Z3733,Z7344,Z576⟩,⟨Z1351,(R Z4877 u72 72),Z1351,Z1351⟩,⟨Z2113,Z5601,Z2113,Z2113⟩,⟨Z2965,Z6607,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3210,(R Z6802 u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z743 79),Z4114,(R Z7556 u88 88),(R u79 Z743 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5077 u22 22) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2358,(R Z5807 u102 102),Z2358,Z2358⟩⟩,⟨⟨(R u65 Z221 65),Z3420,(R Z6952 u88 88),(R u65 Z221 65)⟩,⟨Z961,Z4444,Z7768,Z961⟩,⟨Z1773,Z5257,Z1773,Z1773⟩,⟨(R u113 Z2531 113),Z6102,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3617,(R (R Z7165 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1190,(R Z4778 u72 72),Z1190,Z1190⟩,⟨Z1946,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1946,Z1946⟩,⟨(R u113 Z2744 113),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z616 u108 108),Z3764,(R Z7405 u88 88),(R Z616 u108 108)⟩,⟨Z1388,(R (R Z4905 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2154,(R Z5667 u100 100),Z2154,Z2154⟩,⟨(R u90 Z3007 90),Z6670,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3235 63),Z6832,(R u65 Z70 65)⟩,⟨(R u15 Z761 15),(R (R Z4190 u22 22) u86 86),Z7633,(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5125,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2380,Z5864,Z2380,Z2380⟩⟩,⟨⟨(R Z270 u22 22),Z3467,Z6997,(R Z270 u22 22)⟩,⟨Z987,(R Z4586 u100 100),(R (R Z7825 u44 44) u108 108),Z987⟩,⟨Z1817,(R Z5279 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2551 49),Z6142,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3652,(R Z7211 u88 88),(R u90 Z491 90)⟩,⟨(R u90 Z1268 90),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2027,(R (R Z5396 u22 22) u86 86),Z2027,Z2027⟩,⟨(R u63 Z2826 63),(R (R Z6474 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z676,Z3848,(R (R Z7482 u44 44) u108 108),Z676⟩,⟨(R Z1415 u26 26),(R (R (R Z4943 u22 22) u86 86) u102 102),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2184 u108 108),Z5726,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3051 127),Z6721,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z3268 63),Z6856,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4270 u22 22) u86 86),(R (R Z7673 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1631,Z5166,Z1631,Z1631⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5990,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3522,(R Z7039 u88 88),(R u15 Z320 15)⟩,⟨(R Z1045 u22 22),Z4648,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1893,(R (R Z5326 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6214 u44 44) u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u15 Z519 15),Z3686,Z7292,(R u15 Z519 15)⟩,⟨(R u90 Z1328 90),(R Z4855 u72 72),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5455 u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2914 49),(R (R Z6550 u44 44) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z703,Z3880,(R Z7511 u88 88),Z703⟩,⟨(R u90 Z1434 90),Z5001,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2241,(R Z5762 u100 100),Z2241,Z2241⟩,⟨(R u116 Z3106 116),(R (R Z6743 u44 44) u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3184,Z6786,(R u65 Z25 65)⟩,⟨Z723,(R Z4030 u72 72),(R (R (R Z7541 u44 44) u88 88) u108 108),Z723⟩,⟨Z1491,Z5037,Z1491,Z1491⟩,⟨Z2344,(R Z5791 u102 102),Z2344,Z2344⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3376,Z6907,(R (R Z190 u72 72) u100 100)⟩,⟨Z934,(R (R Z4298 u22 22) u86 86),Z7741,Z934⟩,⟨Z1733,(R (R Z5206 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u49 Z2514 49),Z6059,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3585,(R (R Z7113 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1155,(R Z4757 u72 72),Z1155,Z1155⟩,⟨Z1933,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1933,Z1933⟩,⟨(R u49 Z2712 49),Z6342,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z588 u44 44),Z3741,(R (R Z7365 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1364,(R Z4882 u72 72),Z1364,Z1364⟩,⟨Z2131,(R Z5615 u100 100),Z2131,Z2131⟩,⟨(R Z2987 u26 26),Z6623,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3220,Z6810,(R u1 Z42 1)⟩,⟨(R u79 Z747 79),Z4140,(R Z7562 u88 88),(R u79 Z747 79)⟩,⟨(R u90 Z1527 90),(R (R Z5081 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2362,(R Z5813 u102 102),Z2362,Z2362⟩⟩,⟨⟨(R u65 Z232 65),Z3436,Z6960,(R u65 Z232 65)⟩,⟨Z967,Z4470,(R (R Z7787 u44 44) u108 108),Z967⟩,⟨Z1783,Z5261,Z1783,Z1783⟩,⟨(R u113 Z2535 113),(R Z6114 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z466,Z3632,Z7177,Z466⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z4783 u72 72),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2001,(R (R (R Z5382 u22 22) u86 86) u102 102),Z2001,Z2001⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6398 u88 88),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u15 Z621 15),Z3773,Z7412,(R u15 Z621 15)⟩,⟨Z1393,(R Z4911 u100 100),Z1393,Z1393⟩,⟨(R Z2159 u44 44),(R Z5709 u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3012,(R (R Z6683 u44 44) u108 108),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3241 63),Z6837,(R u1 Z91 1)⟩,⟨(R u15 Z765 15),Z4224,(R (R Z7647 u44 44) u108 108),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5144,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2387,(R (R Z5935 u44 44) u108 108),Z2387,Z2387⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3493,Z7009,(R (R Z294 u72 72) u86 86)⟩,⟨(R u116 Z1000 116),(R Z4600 u102 102),(R (R Z7835 u44 44) u108 108),(R u116 Z1000 116)⟩,⟨Z1831,Z5294,Z1831,Z1831⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6154,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z498,Z3660,(R (R Z7233 u44 44) u108 108),Z498⟩,⟨(R u90 Z1316 90),(R (R Z4804 u72 72) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2031,(R (R Z5403 u22 22) u86 86),Z2031,Z2031⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6486,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z685,Z3860,(R Z7495 u88 88),Z685⟩,⟨(R u90 Z1422 90),(R (R Z4947 u22 22) u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2188 u108 108),Z5733,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6726 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,(R (R Z6869 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4274 u22 22) u86 86) u100 100),Z7683,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5174,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6006,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3540,(R Z7054 u88 88),(R u79 Z344 79)⟩,⟨Z1064,Z4672,Z1064,Z1064⟩,⟨Z1911,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2633 113),Z6227,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3699,(R Z7308 u88 88),(R u79 Z543 79)⟩,⟨(R u90 Z1332 90),(R (R Z4862 u72 72) u100 100),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2087,Z5460,Z2087,Z2087⟩,⟨(R u49 Z2927 49),Z6563,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z707,Z3884,(R Z7516 u88 88),Z707⟩,⟨Z1438,Z5011,Z1438,Z1438⟩,⟨Z2313,(R Z5767 u100 100),Z2313,Z2313⟩,⟨(R u63 Z3127 63),Z6749,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3152 127),Z6756,(R u1 Z6 1)⟩,⟨Z712,(R Z3974 u72 72),(R Z7523 u88 88),Z712⟩,⟨Z1453,(R Z5016 u100 100),Z1453,Z1453⟩,⟨Z2321,(R Z5774 u100 100),Z2321,Z2321⟩⟩,⟨⟨Z159,Z3324,(R (R Z6877 u44 44) u108 108),Z159⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z4279 u22 22) u86 86) u102 102),Z7698,(R (R Z885 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5193 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2477 u44 44),Z6014,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z365,Z3551,(R Z7082 u88 88),Z365⟩,⟨(R Z1074 u86 86),(R (R (R Z4735 u22 22) u72 72) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1920 u102 102),(R (R Z5348 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z6294 u88 88),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u79 Z555 79),Z3708,(R Z7314 u88 88),(R u79 Z555 79)⟩,⟨(R u90 Z1337 90),(R (R Z4868 u72 72) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2104,(R Z5469 u100 100),Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3196,(R Z6795 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z731 15),(R (R Z4058 u22 22) u86 86),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u15 Z731 15)⟩,⟨Z1497,Z5061,Z1497,Z1497⟩,⟨Z2350,(R Z5797 u102 102),Z2350,Z2350⟩⟩,⟨⟨(R u1 Z195 1),Z3395,(R (R Z6927 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z940,(R (R Z4308 u22 22) u86 86),Z7750,Z940⟩,⟨(R (R Z1760 u100 100) u102 102),Z5215,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2524 49),Z6078,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3595,Z7135,(R u1 Z426 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z4768 u22 22) u72 72) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z1938,(R (R Z5369 u22 22) u86 86),Z1938,Z1938⟩,⟨(R u113 Z2727 113),(R Z6362 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z602,Z3756,(R (R Z7388 u44 44) u108 108),Z602⟩,⟨Z1371,(R Z4888 u72 72),Z1371,Z1371⟩,⟨Z2141,Z5630,Z2141,Z2141⟩,⟨Z2997,Z6639,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3225 u128 128),Z6822,(R u65 Z63 65)⟩,⟨(R u79 Z752 79),Z4158,(R (R Z7592 u44 44) u108 108),(R u79 Z752 79)⟩,⟨Z1536,(R (R Z5087 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2367,Z5828,Z2367,Z2367⟩⟩,⟨⟨Z247,Z3456,Z6983,Z247⟩,⟨Z973,Z4538,Z7801,Z973⟩,⟨Z1791,(R Z5269 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2540 113),Z6126,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3641,(R Z7202 u88 88),(R Z482 u26 26)⟩,⟨(R Z1257 u26 26),(R (R (R (R Z4789 u22 22) u72 72) u86 86) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2009,(R (R (R Z5388 u22 22) u86 86) u102 102),Z2009,Z2009⟩,⟨(R u120 Z2781 120),Z6434,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u79 Z646 79),Z3816,Z7446,(R u79 Z646 79)⟩,⟨Z1402,(R Z4928 u102 102),Z1402,Z1402⟩,⟨Z2171,(R Z5715 u100 100),Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z6710,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3256 127),(R (R Z6843 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u79 Z787 79),(R (R Z4261 u22 22) u86 86),(R (R Z7662 u44 44) u108 108),(R u79 Z787 79)⟩,⟨Z1617,(R Z5152 u100 100),Z1617,Z1617⟩,⟨Z2397,Z5962,Z2397,Z2397⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3501,Z7018,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u116 Z1011 116),(R Z4616 u102 102),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1871,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2576 113),(R Z6178 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z503,Z3668,(R (R Z7260 u44 44) u108 108),Z503⟩,⟨(R u90 Z1321 90),(R Z4833 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2039,(R (R Z5413 u22 22) u86 86),Z2039,Z2039⟩,⟨(R u127 Z2852 127),(R (R Z6514 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z692,Z3866,(R Z7502 u88 88),Z692⟩,⟨Z1427,Z4955,Z1427,Z1427⟩,⟨Z2230,(R (R Z5753 u100 100) u102 102),Z2230,Z2230⟩,⟨Z3084,(R Z6734 u88 88),Z3084,Z3084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3163 127),Z6772,(R u1 Z18 1)⟩,⟨Z716,(R (R (R Z3987 u22 22) u72 72) u86 86),(R Z7527 u88 88),Z716⟩,⟨Z1465,(R Z5024 u102 102),Z1465,Z1465⟩,⟨Z2329,(R Z5781 u100 100),Z2329,Z2329⟩⟩,⟨⟨Z164,Z3328,(R Z6887 u88 88),Z164⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4285 u22 22) u86 86),(R (R Z7718 u44 44) u108 108),(R (R Z889 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5198 u22 22) u86 86) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6030,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨Z374,Z3559,(R Z7089 u88 88),Z374⟩,⟨Z1135,(R Z4744 u72 72),Z1135,Z1135⟩,⟨Z1926,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1926,Z1926⟩,⟨(R u116 Z2688 116),Z6310,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z565,Z3721,Z7332,Z565⟩,⟨Z1341,(R (R Z4874 u72 72) u102 102),Z1341,Z1341⟩,⟨Z2109,(R Z5598 u100 100),Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6598,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩⟩,⟨⟨⟨Z35,Z3201,(R Z6799 u88 88),Z35⟩,⟨(R u15 Z737 15),Z4078,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u15 Z737 15)⟩,⟨Z1504,(R (R Z5073 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2355,(R Z5802 u102 102),Z2355,Z2355⟩⟩,⟨⟨(R u1 Z207 1),Z3415,(R Z6948 u88 88),(R u1 Z207 1)⟩,⟨Z951,Z4354,(R (R Z7761 u44 44) u108 108),Z951⟩,⟨Z1770,Z5246,Z1770,Z1770⟩,⟨(R u113 Z2528 113),Z6094,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3614,(R (R Z7153 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1181,(R (R Z4775 u72 72) u102 102),Z1181,Z1181⟩,⟨Z1942,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1942,Z1942⟩,⟨(R u113 Z2738 113),(R Z6374 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z613 u108 108),Z3761,(R Z7399 u88 88),(R Z613 u108 108)⟩,⟨Z1382,(R Z4896 u72 72),Z1382,Z1382⟩,⟨Z2145,(R Z5653 u100 100),Z2145,Z2145⟩,⟨Z3003,Z6659,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3232 63),Z6829,(R u65 Z67 65)⟩,⟨Z758,Z4186,(R (R Z7623 u44 44) u108 108),Z758⟩,⟨(R u90 Z1545 90),Z5115,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2375,Z5845,Z2375,Z2375⟩⟩,⟨⟨Z258,Z3463,Z6993,Z258⟩,⟨Z981,(R (R Z4556 u100 100) u102 102),(R (R Z7811 u44 44) u108 108),Z981⟩,⟨(R Z1813 u100 100),(R Z5276 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2548 49),Z6135,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z486,Z3647,(R Z7208 u88 88),Z486⟩,⟨(R u90 Z1264 90),(R (R (R Z4793 u22 22) u72 72) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2022,(R (R Z5392 u22 22) u86 86),Z2022,Z2022⟩,⟨(R u63 Z2821 63),Z6462,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z660 79),Z3842,(R (R Z7474 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1412,(R (R Z4940 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2181,(R Z5720 u102 102),Z2181,Z2181⟩,⟨(R u127 Z3045 127),(R Z6717 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u127 Z3263 127) u128 128),Z6849,(R u65 Z116 65)⟩,⟨(R u79 Z794 79),(R (R Z4266 u22 22) u86 86),Z7669,(R u79 Z794 79)⟩,⟨Z1628,(R Z5158 u102 102),Z1628,Z1628⟩,⟨Z2401,Z5985,Z2401,Z2401⟩⟩,⟨⟨(R u15 Z309 15),Z3517,(R (R Z7029 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1023,Z4626,Z1023,Z1023⟩,⟨Z1880,(R (R Z5322 u22 22) u86 86),Z1880,Z1880⟩,⟨(R u49 Z2609 49),Z6203,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3682,(R (R Z7283 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R u90 Z1325 90),(R Z4852 u72 72),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2048,(R Z5434 u102 102),Z2048,Z2048⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6539,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨Z696,Z3875,(R Z7506 u88 88),Z696⟩,⟨(R u90 Z1431 90),Z4990,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2237 u108 108),(R (R Z5759 u100 100) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3096 u44 44) u52 52),Z6739,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3175,Z6782,(R u65 Z22 65)⟩,⟨Z720,(R Z4022 u72 72),(R (R (R Z7534 u44 44) u88 88) u108 108),Z720⟩,⟨Z1478,Z5031,Z1478,Z1478⟩,⟨Z2341,(R Z5788 u100 100),Z2341,Z2341⟩⟩,⟨⟨Z181,Z3357,Z6899,Z181⟩,⟨Z917,(R (R Z4290 u22 22) u86 86),Z7728,Z917⟩,⟨Z1725,(R (R Z5202 u22 22) u86 86),Z1725,Z1725⟩,⟨(R u49 Z2509 49),Z6050,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z378,Z3575,(R Z7094 u88 88),Z378⟩,⟨Z1145,(R Z4751 u72 72),Z1145,Z1145⟩,⟨Z1930,(R (R Z5361 u22 22) u86 86),Z1930,Z1930⟩,⟨(R u49 Z2701 49),Z6326,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z577,Z3735,Z7345,Z577⟩,⟨Z1355,(R Z4878 u72 72),Z1355,Z1355⟩,⟨Z2115,Z5602,Z2115,Z2115⟩,⟨Z2976,(R (R Z6610 u44 44) u108 108),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3211,(R Z6804 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z744 79),Z4124,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u79 Z744 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5078 u22 22) u86 86) u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2359,(R Z5809 u102 102),Z2359,Z2359⟩⟩,⟨⟨(R u65 Z225 65),Z3432,(R (R (R Z6954 u44 44) u88 88) u108 108),(R u65 Z225 65)⟩,⟨Z964,Z4448,(R (R Z7771 u44 44) u108 108),Z964⟩,⟨Z1774,(R Z5258 u100 100),Z1774,Z1774⟩,⟨(R u113 Z2532 113),Z6103,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3618,(R (R Z7166 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1199,(R Z4779 u72 72),Z1199,Z1199⟩,⟨Z1977,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2745 113),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z617 u108 108),Z3765,(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z617 u108 108)⟩,⟨Z1389,Z4908,Z1389,Z1389⟩,⟨Z2155,(R Z5671 u100 100),Z2155,Z2155⟩,⟨Z3008,(R (R Z6674 u44 44) u108 108),Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3237 63),Z6833,(R u65 Z71 65)⟩,⟨(R u15 Z762 15),(R (R Z4191 u22 22) u86 86),Z7636,(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5126,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2381,Z5865,Z2381,Z2381⟩⟩,⟨⟨(R Z271 u22 22),Z3488,Z6999,(R Z271 u22 22)⟩,⟨(R Z995 u52 52),(R Z4590 u102 102),(R (R Z7826 u44 44) u108 108),(R Z995 u52 52)⟩,⟨Z1819,(R Z5281 u102 102),Z1819,Z1819⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6147,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z492,Z3653,(R Z7213 u88 88),Z492⟩,⟨Z1274,(R (R (R Z4798 u22 22) u72 72) u86 86),Z1274,Z1274⟩,⟨Z2028,(R (R Z5399 u22 22) u86 86),Z2028,Z2028⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z6475 u44 44) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z677,Z3849,(R Z7489 u88 88),Z677⟩,⟨(R Z1416 u26 26),(R (R Z4944 u22 22) u86 86),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2185 u108 108),Z5727,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3056 127),Z6723,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z3270 63),(R (R Z6858 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4271 u22 22) u86 86),(R (R Z7678 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1653 u88 88),Z5167,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5994,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3524,Z7043,(R u79 Z340 79)⟩,⟨(R Z1046 u22 22),Z4656,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1894,(R (R Z5340 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6215 u44 44) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z530 15),Z3688,(R Z7293 u88 88),(R u15 Z530 15)⟩,⟨(R u90 Z1329 90),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2083,Z5456,Z2083,Z2083⟩,⟨(R u49 Z2917 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z704,Z3881,(R Z7512 u88 88),Z704⟩,⟨(R u90 Z1435 90),(R Z5002 u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2295,(R Z5763 u100 100),Z2295,Z2295⟩,⟨(R u116 Z3112 116),Z6744,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3188,(R (R Z6788 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z726 15),(R Z4034 u72 72),(R Z7542 u88 88),(R u15 Z726 15)⟩,⟨Z1493,Z5047,Z1493,Z1493⟩,⟨Z2345,(R Z5792 u102 102),Z2345,Z2345⟩⟩,⟨⟨(R Z191 u100 100),Z3378,(R (R Z6912 u44 44) u108 108),(R Z191 u100 100)⟩,⟨Z935,(R (R Z4300 u22 22) u86 86),(R (R Z7743 u44 44) u108 108),Z935⟩,⟨Z1735,(R (R Z5207 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u49 Z2515 49),Z6062,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3587,(R (R Z7123 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1167,(R (R Z4758 u72 72) u100 100),Z1167,Z1167⟩,⟨Z1934,(R (R Z5365 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u49 Z2713 49),Z6346,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3742,Z7368,(R Z590 u44 44)⟩,⟨Z1366,(R Z4883 u72 72),Z1366,Z1366⟩,⟨Z2133,(R Z5618 u102 102),Z2133,Z2133⟩,⟨(R Z2989 u26 26),Z6630,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3221,(R (R Z6813 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u79 Z748 79),Z4146,(R Z7563 u88 88),(R u79 Z748 79)⟩,⟨Z1529,(R (R Z5082 u22 22) u86 86),Z1529,Z1529⟩,⟨Z2363,Z5817,Z2363,Z2363⟩⟩,⟨⟨(R u65 Z233 65),Z3437,Z6972,(R u65 Z233 65)⟩,⟨Z969,(R Z4480 u102 102),(R (R Z7789 u44 44) u108 108),Z969⟩,⟨Z1785,Z5262,Z1785,Z1785⟩,⟨(R u113 Z2536 113),(R Z6115 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z472,Z3633,Z7181,Z472⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R (R Z4784 u22 22) u72 72) u86 86),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2002,(R (R (R Z5383 u22 22) u86 86) u102 102),Z2002,Z2002⟩,⟨(R (R Z2776 u22 22) u56 56),Z6402,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨(R u15 Z622 15),Z3774,Z7423,(R u15 Z622 15)⟩,⟨Z1394,Z4919,Z1394,Z1394⟩,⟨Z2167,(R Z5710 u100 100),Z2167,Z2167⟩,⟨Z3018,(R (R Z6686 u44 44) u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3242 63),Z6838,(R u1 Z92 1)⟩,⟨(R u15 Z766 15),Z4232,Z7648,(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5148 u100 100) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2390,Z5951,Z2390,Z2390⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3495,(R (R Z7011 u44 44) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1004,(R Z4602 u102 102),(R (R Z7836 u44 44) u108 108),Z1004⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5314 u22 22) u86 86),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u113 Z2572 113),Z6155,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3661,(R (R Z7243 u44 44) u108 108),(R u90 Z499 90)⟩,⟨(R u90 Z1317 90),(R Z4806 u72 72),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2032,(R (R Z5404 u22 22) u86 86),Z2032,Z2032⟩,⟨(R u127 Z2846 127),Z6490,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z688,Z3861,(R (R (R Z7496 u44 44) u88 88) u108 108),Z688⟩,⟨(R u90 Z1423 90),(R (R Z4948 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6727,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨Z141,Z3318,Z6872,Z141⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4275 u22 22) u86 86) u100 100),Z7688,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5176,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6007,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3542,Z7055,(R u79 Z346 79)⟩,⟨Z1069,Z4692,Z1069,Z1069⟩,⟨Z1912,(R (R Z5344 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u113 Z2634 113),Z6230,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3701,(R Z7309 u88 88),(R u79 Z544 79)⟩,⟨(R u90 Z1333 90),(R (R Z4863 u72 72) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2089,Z5462,Z2089,Z2089⟩,⟨(R u49 Z2932 49),Z6566,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z708,Z3885,(R (R (R Z7517 u44 44) u88 88) u108 108),Z708⟩,⟨Z1439,(R (R Z5012 u100 100) u102 102),Z1439,Z1439⟩,⟨Z2315,(R Z5768 u100 100),Z2315,Z2315⟩,⟨(R u63 Z3128 63),(R Z6750 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38653 ok38653)
