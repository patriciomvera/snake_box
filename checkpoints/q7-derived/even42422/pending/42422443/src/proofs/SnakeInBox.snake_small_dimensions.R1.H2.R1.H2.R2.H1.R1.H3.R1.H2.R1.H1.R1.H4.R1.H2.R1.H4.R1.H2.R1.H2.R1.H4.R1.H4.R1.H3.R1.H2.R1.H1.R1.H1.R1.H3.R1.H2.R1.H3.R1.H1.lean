import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s35581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 8707809066472044118084) (lf 57349)) (node (lf 1319057) (lf 981870486714155036) (lf 1319057) (lf 1319057)) (node (lf 44535120453641) (lf 891794096455729172) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 8707709956493916209164) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723149) (lf 954858784151732270) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 1564760) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 8560226080294565445652) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 117660227125306) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929188018558074372242) (lf 1062958370959122502) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434528969722038816768052) (lf 12617187388) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8043618171440365453450) (lf 6420241635954756255760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 9150566961834990714964) (lf 1581247) (lf 1581247)) (node (lf 51133398278219) (lf 15570108424) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248985325) (lf 7748569357542543196210) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1597579) (lf 3440925) (lf 1062958370959065158) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 6863008542915004121128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035271) (lf 1004396186532397094) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 909804096448970764) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017453136196747268) (lf 3359055) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 855780147877691534) (lf 900819985864507444) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125265038) (lf 16376389748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 115459861659686) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004465171) (lf 3539321) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526441) (lf 927851479636213832) (lf 12953526441) (lf 12953526441)) (node (lf 51133264076821) (lf 945870277333106768) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 115462009143366) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230805) (lf 105562780467216) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 76972189384712) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 103359999082504) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 8560136028093227171896) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1105927) (lf 3326251) (lf 8707854109065387671632) (lf 1105927)) (node (lf 31338833174537) (lf 117659019165736) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 14966669354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789159081) (lf 8707854071681992327180) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1140973575) (lf 3178841) (lf 1140973575) (lf 1140973575)) (node (lf 133053122240658) (lf 13825065012) (lf 133053122240658) (lf 133053122240658)) (node (lf 132505178595529) (lf 1099000916973879352) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 127554758180906) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237139) (lf 13087653934) (lf 1237139) (lf 1237139)) (node (lf 103916399583387) (lf 131954818023496) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510330671253) (lf 122610311200856) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 127557308317776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270363) (lf 6715371533333206204444) (lf 270363) (lf 270363)) (node (lf 954873085387358340) (lf 122610311200776) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 778327) (lf 1044956066809085960) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 7305793462074738245692) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9740061023700435124228) (lf 3359035) (lf 9003074085033454960744) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 900814488574951468) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 12819300408) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 129752305074196) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361898505) (lf 3228003) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 102157552558725185994768402) (lf 107758515585092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 103366441533496) (lf 7718199347) (lf 7718199347))) (node (node (lf 12349341844) (lf 136347495530563) (lf 12349341844) (lf 12349341844)) (node (lf 35738221912093) (lf 14630469708) (lf 35738221912093) (lf 35738221912093)) (node (lf 1108007568553951430) (lf 1062926485121237000) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 134155988795496) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 7379535384781250838556) (lf 1269911) (lf 1269911)) (node (lf 118210990497927) (lf 76972190007308) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 9003074060844199149628) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548869) (lf 3260685) (lf 1062957271447437380) (lf 548869)) (node (lf 352291) (lf 117658213859356) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 936830092729516052) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 7748515293456293724172) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 105564793733166) (lf 15906218155) (lf 15906218155)) (node (lf 114912858300615) (lf 14764728412) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177963) (lf 9002956945263654748180) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570453523) (lf 3482023) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 109964048269376) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133264076883) (lf 1004417079669555274) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662549) (lf 134153036005436) (lf 16443662549) (lf 16443662549))) (node (node (lf 18143888187405) (lf 7600833256674315042832) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 9150566962934502342742) (lf 1581121) (lf 1581121)) (node (lf 121510733439179) (lf 909824986230177800) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248919741) (lf 8117513246216660074546) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 872488965) (lf 3473695) (lf 8117504252211544850506) (lf 872488965)) (node (lf 100617059377319) (lf 864783492532666408) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044949476249747652) (lf 1004410480183771174) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807456308923179341512744) (lf 936825694213242892) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95118293049483) (lf 3211601) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 954865381221548084) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 936846585403932722) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943791) (lf 129753513033766) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645553156114) (lf 3359103) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1116998273120780456) (lf 13422395464) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 64327672045637) (lf 1044949469739343952) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 129755660517446) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506840682645) (lf 9150485859658302554128) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 778248) (lf 1630403) (lf 1630403)) (node (lf 51132995575837) (lf 1062957271447273480) (lf 51132995575837) (lf 51132995575837)) (node (lf 909407) (lf 7674728341350577111096) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 1062964968028831826) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 95669054717996) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314768011) (lf 1004411579963850794) (lf 129207314768011) (lf 129207314768011)) (node (lf 1080992019110232232) (lf 93468420816916) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956875) (lf 3342681) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 14630469684) (lf 31339638579221) (lf 31339638579221)) (node (lf 131955422773448) (lf 103360469073980) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507057856721) (lf 7453367404769078444074) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 1597492) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 963883575726948428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 990909030104334484) (lf 129757338239064) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956283577) (lf 120960372670546) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 221207) (lf 7084324429206577840156) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 666609717040283660) (lf 1630279) (lf 1630279)) (node (lf 1827023) (lf 666609716570521612) (lf 1827023) (lf 1827023)) (node (lf 1827007) (lf 9002893916859104002108) (lf 1827007) (lf 1827007)))) (node (node (node (lf 9740205152083120300038) (lf 3522875) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 129205167038635) (lf 927836086473424940) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132727140421) (lf 14966816828) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726059) (lf 801722103438393364) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 3178857) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410953392339) (lf 1044942872669577284) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 114361557975096) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 14228676692) (lf 6107144219) (lf 6107144219)) (node (lf 103916399599773) (lf 1117024657037197388) (lf 103916399599773) (lf 103916399599773)) (node (lf 9076798001593970114710) (lf 11408850952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 8117396152626348228658) (lf 2056379) (lf 2056379))) (node (node (lf 1237135) (lf 9150422815860589019164) (lf 1237135) (lf 1237135)) (node (lf 127007486173319) (lf 1062926485121916940) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925315) (lf 127552744914956) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 9002902928456405270596) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 9003002007648207601732) (lf 77978150488493595035746308)) (node (lf 1409192) (lf 94569274638376) (lf 1409192) (lf 1409192)) (node (lf 48933166948361) (lf 81370236518420) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 8707745985290935238668) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3342663) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906218125) (lf 981880382318805038) (lf 15906218125) (lf 15906218125)) (node (lf 114912858267791) (lf 15570108511) (lf 114912858267791) (lf 114912858267791)) (node (lf 131957302050988) (lf 93469628776486) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 14161191059) (lf 3195253) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 12885524544) (lf 66524279119913) (lf 66524279119913)) (node (lf 51132995625029) (lf 122609103208522) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 115461874925636) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569869) (lf 95667175669776) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 136354072559706) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 138003407855819) (lf 990889780730806280) (lf 138003407855819) (lf 138003407855819)) (node (lf 16443482301) (lf 1044932977064869938) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 1062960569982320714) (lf 4630618117)) (node (lf 127005875314855) (lf 7822320299542938452008) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 122606687289382) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 8560235083095773691916) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049477) (lf 3195219) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 954868679756480564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434513) (lf 1062947375842844722) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 101166478721066) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312403) (lf 109964249595939) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 8043708267617806041160) (lf 32439015923739) (lf 32439015923739)) (node (lf 102762974708232082422267924) (lf 122609640079442) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306077785) (lf 13556711498) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121508719730837) (lf 1080943082922934288) (lf 121508719730837) (lf 121508719730837)) (node (lf 46734412161093) (lf 108858027065352) (lf 46734412161093) (lf 46734412161093)) (node (lf 1567303803253391388) (lf 1062960569982205960) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 2105583) (lf 8117459206319666413624) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 9003074072938827055186) (lf 11208417415)) (node (lf 128105521160359) (lf 954857684640104492) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053962173196812426) (lf 1004418177033715754) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449976939) (lf 107762072190996) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 3195229) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 105565330604086) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080978823360086160) (lf 1062952873400983612) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153054011731837160) (lf 108863597101106) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429905047) (lf 900827140743299136) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 963886874261880908) (lf 35738222026805) (lf 35738222026805)) (node (lf 1761367) (lf 1062972122370768988) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 14764703832) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 516111) (lf 95667980976156) (lf 516111) (lf 516111)) (node (lf 98530627489893313900199942) (lf 14966423564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827427) (lf 7674593209172499939340) (lf 827427) (lf 827427)) (node (lf 8657969217) (lf 8560199080687033729084) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 5033271307) (lf 3440961) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064430763) (lf 1116987273641558060) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51132727140365) (lf 13557555274) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250155) (lf 7231970434992514236436) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 3309929) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669463) (lf 9150449853951027707962) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410819158163) (lf 909835982755938374) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 127555697705016) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361547) (lf 16644595832) (lf 10537361547) (lf 10537361547)) (node (lf 12953559213) (lf 117661569302606) (lf 12953559213) (lf 12953559213)) (node (lf 66526426865737) (lf 12616957960) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846250171) (lf 8117459203021131530290) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826959) (lf 900805692481929244) (lf 1826959) (lf 1826959)) (node (lf 8486466154191170060422) (lf 12819005460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 7231952416195958210572) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 8117477227315245695044) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 8707773038774536716358) (lf 1597573)) (node (lf 1368103) (lf 864783491727261736) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1044916484390510612) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 8560181039900245147660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 3260747) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 119858445107246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532684431) (lf 15838576735) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 107763280150566) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 117660629778496) (lf 12953526455) (lf 12953526455)) (node (lf 46734814781461) (lf 1044946171204460618) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 129755526299716) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 9664102416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 107764958093380) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8191345281055680184474) (lf 891813885987192840) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058959936684220) (lf 9003001997752602951730) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 8560235120479169036368) (lf 13221601413)) (node (lf 1035923583082487942) (lf 1116985074618302504) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99740291233317385855918146) (lf 1062940778773078054) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835915945) (lf 1044912086343942156) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774704907278172292) (lf 3391829) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133602945163411) (lf 109956263641140) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843385361) (lf 891813887665029176) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992464) (lf 111062083518506) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14295474325) (lf 13087506460) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550600218) (lf 8855392028460266979400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134704470319301) (lf 1062964968028889170) (lf 134704470319301) (lf 134704470319301)) (node (lf 66527500640313) (lf 134153975529546) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414157133615939732) (lf 117657408552976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681115941660810297348) (lf 115455096930312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832803997) (lf 1044950569250865160) (lf 14832803997) (lf 14832803997)) (node (lf 2056431) (lf 9002947957855609290808) (lf 2056431) (lf 2056431)))) (node (node (node (lf 22541129293831) (lf 3522871) (lf 1062977062656868440) (lf 22541129293831)) (node (lf 32438747504683) (lf 7822257251347178405932) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162635) (lf 1062942977796333610) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960523) (lf 115458653700116) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892968591) (lf 3318163) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299797) (lf 8855337975369133785142) (lf 64325524299797) (lf 64325524299797)) (node (lf 63227757764691) (lf 1004413780731969604) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011597586640) (lf 120958225186866) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10738647188) (lf 116553870311459) (lf 10738647188) (lf 10738647188)) (node (lf 33539064504349) (lf 1117009263874179148) (lf 33539064504349) (lf 33539064504349)) (node (lf 135804116164807) (lf 9395339272) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180968632) (lf 127558113624156) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1319063) (lf 954848888547082268) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 891789698409218060) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 103363488743436) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 1044938474623008828) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11476770955) (lf 3547567) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 13960208464) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930564993069) (lf 882786896731209748) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 114358941237388) (lf 3260781) (lf 114358941237388) (lf 114358941237388)) (node (lf 9076653869361651925142) (lf 8855337977568157040698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 133605092909203) (lf 122608834773062) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 108864268189756) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698111123) (lf 85771570872336) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 136353267253326) (lf 532543) (lf 532543)) (node (lf 12691900403601495457864) (lf 13959299080) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846332093) (lf 909824987169898546) (lf 16846332093) (lf 16846332093))) (node (node (lf 4362346513) (lf 9150485866255372320796) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964805) (lf 1004400583371014164) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 8117396131735627300876) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8560226106682844512324) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 9002956971651933814852) (lf 90117)) (node (lf 1581217) (lf 10469605404) (lf 1581217) (lf 1581217)) (node (lf 57730333745223) (lf 1004411578487455764) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 7305793435686459179020) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624369291) (lf 3293509) (lf 13624369291) (lf 13624369291)) (node (lf 1351139265865949196) (lf 11677368366) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 44535523139655) (lf 778328) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429734148749316948012) (lf 945837291514511380) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (node (lf 8929206032956583854226) (lf 1062972120894373958) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724904574675183108148) (lf 120958896275516) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1286173) (lf 774698304234946576) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 131955623329876) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357961242) (lf 15838576648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248985309) (lf 936846584934170674) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 1597587) (lf 3473693) (lf 8560280150977884684358) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 7084369471799921393704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 12819152934) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 8117477196528920117260) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136398098436) (lf 3440975) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071961176664260774) (lf 12214255668) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092016033906830) (lf 846774592856358962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 11140792358) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004465157) (lf 3187075) (lf 29139004465157) (lf 29139004465157)) (node (lf 136902151184553) (lf 954873077803089992) (lf 136902151184553) (lf 136902151184553)) (node (lf 64327403610181) (lf 114355585351760) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 13288276038) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386186381) (lf 900799095412162576) (lf 103914386186381) (lf 103914386186381)) (node (lf 614467) (lf 81370235961352) (lf 614467) (lf 614467)) (node (lf 51133398294605) (lf 1044938474622779400) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056863) (lf 8707709980683172020280) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 8707908152260916215888) (lf 1006706695)) (node (lf 57728185999399) (lf 119858042454056) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314800843) (lf 1004400584847409194) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835670185) (lf 8707908114877520871436) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3154255887) (lf 3211609) (lf 3154255887) (lf 3154255887)) (node (lf 133053390676114) (lf 14227767348) (lf 133053390676114) (lf 133053390676114)) (node (lf 114912858284177) (lf 882808887433527356) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107217) (lf 129753781469226) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237127) (lf 109964249595956) (lf 1237127) (lf 1237127)) (node (lf 138001260109995) (lf 136352864600136) (lf 138001260109995) (lf 138001260109995)) (node (lf 134705007206549) (lf 127550328922200) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554745) (lf 129756331606096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270359) (lf 92369446043676) (lf 270359) (lf 270359)) (node (lf 109964384813188) (lf 127550328922120) (lf 109964384813188) (lf 109964384813188)) (node (lf 778319) (lf 1062977062656868360) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 7748515319844572790844) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9740205138888510980100) (lf 3391803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218878664843) (lf 7822320301741961707564) (lf 96218878664843) (lf 96218878664843)) (node (lf 59929625469003) (lf 12616982588) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040960235) (lf 134150351650836) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143082815497) (lf 3260771) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 117659958689846) (lf 31339772796967) (lf 31339772796967)) (node (lf 102158438002440724053245970) (lf 122608700555332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 107764488110136) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 13826023502) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 1117012562409111628) (lf 33538661785629) (lf 33538661785629)) (node (lf 999917328870719638) (lf 9932275720) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 134156257230956) (lf 2056435) (lf 2056435))) (node (node (lf 1269903) (lf 837755297698627612) (lf 1269903) (lf 1269903)) (node (lf 127007083520135) (lf 990896930777956364) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990887) (lf 115458116829196) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 7453376426261984362564) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90119) (lf 3293453) (lf 1098986069003272260) (lf 90119)) (node (lf 417827) (lf 119857237147676) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 1004417076045676564) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 882782498684698636) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 3227975) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125901) (lf 7822320302841473335342) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967755) (lf 14967079004) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 1062930883168370708) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 3506545) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 8855337980866691924032) (lf 66524279136297) (lf 66524279136297)) (node (lf 48933972369477) (lf 945866978798223434) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114389) (lf 108864805060676) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537050976269) (lf 7822194185559232315408) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 131955757547606) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138003542139091) (lf 936846584397053960) (lf 138003542139091) (lf 138003542139091)) (node (lf 17248788669) (lf 8560235103986494619698) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 8560226109981379395658) (lf 1409359877)) (node (lf 96218610196615) (lf 7822284270745919422504) (lf 96218610196615) (lf 96218610196615)) (node (lf 127556839325892) (lf 891803992060379174) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751456828358694338600) (lf 8117504218126684389388) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 86321394720901) (lf 3244369) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439284441139) (lf 12482723892) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 97862910935090) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 134151559610406) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981059645083369476) (lf 3383707) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1531963) (lf 1080973869248512072) (lf 1531963) (lf 1531963)) (node (lf 51132995510293) (lf 1062963868517261392) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 134153707094086) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 927820693310636048) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 103360468844552) (lf 1663171) (lf 1663171)) (node (lf 1567303803656110156) (lf 108857557303304) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 115457138689183988937637950) (lf 8117450199120411656248) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 1098993765584666706) (lf 4765048839)) (node (lf 1333122668064743432) (lf 837764092583641132) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1053962173398212802) (lf 909820589593149482) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117020816129196200) (lf 97866467393556) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9731956871) (lf 3359067) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 16107044916) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912791167120) (lf 122608163684412) (lf 114912791167120) (lf 114912791167120)) (node (lf 141303419347153) (lf 101167015591986) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14429642899) (lf 900827140072210486) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 981897974504865868) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1098999269653364884) (lf 134155384815704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641238713) (lf 127557442535506) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221199) (lf 7379472334386467536924) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 765688908842614796) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 8559955859918876213260) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 7453376421863937851452) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740205152083120300036) (lf 3350935) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 129204227498123) (lf 954857684640301100) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928820162629) (lf 13154902084) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 8117369114535909539860) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512728588) (lf 3211625) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 7379562422871689527354) (lf 101717107957911) (lf 101717107957911)) (node (lf 133605092925651) (lf 1062957271447494724) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 115461069619256) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959644179) (lf 14362894422) (lf 3959644179) (lf 3959644179)) (node (lf 12685107373) (lf 8043735292514105196622) (lf 12685107373) (lf 12685107373)) (node (lf 48934106603593) (lf 801734195516096520) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846315739) (lf 7674692309255023198258) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 7379562406379015110684) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093634) (lf 1004393986301149204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990851) (lf 129751768203276) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 7674755369545411149892) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 8707908145663846449220) (lf 1106053)) (node (lf 11544100996) (lf 7379481348182792060968) (lf 11544100996) (lf 11544100996)) (node (lf 57729259970569) (lf 122605479329812) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 9002893890470824935436) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3162443) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 11677564974) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131405532717255) (lf 15571083368) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 97867675353126) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 1116998268757835840) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327672045651) (lf 990902981514461258) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 13154058308) (lf 8121147447) (lf 8121147447))) (node (node (lf 85835946946058649289785356) (lf 900799095143563280) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 136355548954736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 120410684874907) (lf 1044932977064558600) (lf 120410684874907) (lf 120410684874907)) (node (lf 15906611389) (lf 1062947375842787378) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 1098989367538155594) (lf 4630683653)) (node (lf 127005875364007) (lf 109962437656616) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 990883183862710310) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404873) (lf 8707809035685718540300) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 702640716170477700) (lf 3227987) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 963875879145439284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843418185) (lf 1062972119552196658) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 103365502009386) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 13087408144) (lf 14295408787) (lf 14295408787)) (node (lf 67623924949035) (lf 113263120072776) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510330785989) (lf 990907373118521426) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 120959835799626) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730829) (lf 1116971880478769168) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115943860034904130) (lf 111057050353672) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832853205) (lf 114355115524104) (lf 14832853205) (lf 14832853205)) (node (lf 2105567) (lf 8707773031077955321912) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 1044956066809086040) (lf 13355901063)) (node (lf 15637881001) (lf 11543150636) (lf 15637881001) (lf 15637881001)) (node (lf 8634058124478159274122) (lf 93464864423978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255283307) (lf 108861583835156) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892706443) (lf 3244381) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 9150449851752004452406) (lf 33538930286613) (lf 33538930286613)) (node (lf 131955422724240) (lf 891820484734795844) (lf 131955422724240) (lf 131955422724240)) (node (lf 1085498367919587536) (lf 114361155321906) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416376981) (lf 12885426211) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026797) (lf 981901273039798348) (lf 35738222026797) (lf 35738222026797)) (node (lf 48934106587207) (lf 1099000919389798492) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 15570108504) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778255) (lf 837755296490618908) (lf 778255) (lf 778255)) (node (lf 98531217785703672605851654) (lf 801717705861644300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 93467883945996) (lf 876647) (lf 876647)) (node (lf 2105593) (lf 936852082492309564) (lf 2105593) (lf 2105593)))) (node (node (node (lf 5033517067) (lf 3473729) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981860438154) (lf 113261241024556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928820162573) (lf 13556768842) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 846758099712180244) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817677) (lf 3178861) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968418983) (lf 900822185156345914) (lf 135801968418983) (lf 135801968418983)) (node (lf 133604958691475) (lf 1004413780866187334) (lf 133604958691475) (lf 133604958691475)) (node (lf 16309182643) (lf 129754720993336) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550643867) (lf 702640710196887568) (lf 12550643867) (lf 12550643867)) (node (lf 12953559197) (lf 9150548944137946316878) (lf 12953559197) (lf 12953559197)) (node (lf 12691900403601495457864) (lf 13153894408) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846119099) (lf 8560181060790966075442) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627507527822) (lf 7822320292945868685340) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 9932890132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 7305739392490930634764) (lf 7047258181) (lf 7047258181)) (node (lf 3416479) (lf 8707773037675025088580) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 936857580050448454) (lf 1138823)) (node (lf 30239724216359) (lf 900812289283096616) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745161) (lf 1062930883168428052) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 8707754992490189996044) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 3293515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328850567594819598) (lf 131953073193006) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092566125297862) (lf 15839518828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 108862791794726) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161436819) (lf 3424633) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 119859653066816) (lf 12416639145) (lf 12416639145)) (node (lf 64327135158293) (lf 1062960569982378058) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 134153572876356) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663780156267462668) (lf 7379517363785671557136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 12818571352) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224371956933029675162) (lf 990893079265738760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058959399813308) (lf 7305757431078695960632) (lf 1153058959399813308) (lf 1153058959399813308)))) (node (node (node (lf 1220741) (lf 3195179) (lf 1044949469739286608) (lf 1220741)) (node (lf 1035927981128999046) (lf 7822347321140702724136) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99739700883462732043010058) (lf 1062972118746890278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608430249) (lf 1062926485121859596) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 774704907479523460) (lf 3408215) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213598867) (lf 954873077803057204) (lf 133603213598867) (lf 133603213598867)) (node (lf 12396716465226540220488) (lf 909828286174543928) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577380161132323242064) (lf 114360618450986) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14295408773) (lf 13087604776) (lf 14295408773) (lf 14295408773)) (node (lf 103916399648939) (lf 8043744296414825070664) (lf 103916399648939) (lf 103916399648939)) (node (lf 117112149942421) (lf 1062972121699680338) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445950943288) (lf 115462680232016) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414157133615939724) (lf 119856431841296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681115943859833552900) (lf 6376062984) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 121510666338460) (lf 1062964968028782600) (lf 121510666338460) (lf 121510666338460)) (node (lf 2056415) (lf 8117513249515194957880) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541129293829) (lf 3178809) (lf 1099005860212703320) (lf 22541129293829)) (node (lf 90067113590792198824411146) (lf 7379562415175108132908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1062972119015325738) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960491) (lf 9932832788) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950966136882) (lf 9150485880549023481910) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 63228026216531) (lf 936856481008582724) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 127555295051826) (lf 1990771) (lf 1990771))) (node (node (lf 101165808402580) (lf 622659) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064438813) (lf 981902372551442508) (lf 33539064438813) (lf 33539064438813)) (node (lf 118211661586583) (lf 882782497342062600) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 129757136912476) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 10469408796) (lf 1319055) (lf 1319055)) (node (lf 127007486189767) (lf 909804096918732812) (lf 127007486189767) (lf 127007486189767)) (node (lf 942147) (lf 107761535320076) (lf 942147) (lf 942147)) (node (lf 17249018049) (lf 1098981670956761148) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898317) (lf 131952938975276) (lf 33538124898317) (lf 33538124898317)) (node (lf 59929625468941) (lf 13959422032) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722662989) (lf 8117450179329202356244) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 936836693155233932) (lf 3309933) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651826838) (lf 954865381221695546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 133605361344659) (lf 990900776048754758) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724918087124272316500) (lf 111063291478076) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550627467) (lf 9150287701274697891856) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 8043744303011894837332) (lf 516155) (lf 516155)) (node (lf 1549304248486510664) (lf 14093533192) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16846266589) (lf 8117477217419641045042) (lf 16846266589) (lf 16846266589))) (node (node (lf 1319069) (lf 927827290380402716) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 846758100181942292) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 8707691942095406694412) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 8707800059272789360708) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 990899676335767620) (lf 155653)) (node (lf 12953329809) (lf 113260167282716) (lf 12953329809) (lf 12953329809)) (node (lf 48933166964745) (lf 909808494965243924) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 7453367388276404027404) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 12684992683) (lf 102266258800686) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929465358) (lf 1826904) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429720636300764741676) (lf 8117513229723985657876) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3422724115) (lf 3441009) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 900825483691229248) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929206034056095482002) (lf 1099000917913403462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087123332661300) (lf 127555966140476) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 15944730714125) (lf 7084324422609508073488) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 136353669906516) (lf 1564855) (lf 1564855)) (node (lf 104576584825608357357895706) (lf 16375513096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248985277) (lf 8117504239017405317170) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 873778601320824964) (lf 3490077) (lf 9003056051943247773766) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 9150404808059149271080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044949476249747652) (lf 11140849702) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129453998121) (lf 8560199054298754662412) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720907) (lf 3490127) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 864793387331960884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 1004410480989077554) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 120957419880486) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 963880277192048712) (lf 16711688377) (lf 16711688377)) (node (lf 48933972254741) (lf 990906280049344592) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 120959567364166) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230797) (lf 7822320286348798918672) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 122605478772744) (lf 680003) (lf 680003)) (node (lf 51133398294557) (lf 909834881834975240) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 7305793459875714990136) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 9003056057440805912656) (lf 1543577607)) (node (lf 57727112241161) (lf 131952670539816) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416439435) (lf 882798991828877354) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465800) (lf 9003074034455920082956) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5301739535) (lf 3227993) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322962) (lf 1080980466318344244) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 132505178595473) (lf 909830485197799484) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 134151828045866) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1499287) (lf 426019) (lf 1499287) (lf 1499287)) (node (lf 7010609527555859234970) (lf 9150666034429723279432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 134704470204565) (lf 127558314950744) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 134154378182736) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270351) (lf 774704901304713244) (lf 270351) (lf 270351)) (node (lf 954873085387358340) (lf 129749620613128) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1827035) (lf 1099005860212703240) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 882808886963765308) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79791760605864921497911300) (lf 3440955) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 7896107278036934131756) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132458688525) (lf 12819333180) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846266603) (lf 7674647256766074994708) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361882121) (lf 3309923) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 119858981978166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102158438020455122562727954) (lf 990899676537126980) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 108863999754296) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946378259) (lf 14227767331) (lf 1946378259) (lf 1946378259)) (node (lf 106115557187757) (lf 16107044940) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108007568553951382) (lf 1044916484389896200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 6936804531906789441586) (lf 2056427) (lf 2056427))) (node (node (lf 1564827) (lf 7822257242551085383708) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 990868890211549196) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 9395961868) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 891820484265033796) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 8560280149878373056580) (lf 155655)) (node (lf 11611218053) (lf 136349911810076) (lf 11611218053) (lf 11611218053)) (node (lf 44535120437257) (lf 945837291984273428) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 8117450174931155845132) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740152582155) (lf 3260743) (lf 24740152582155) (lf 24740152582155)) (node (lf 12684992653) (lf 109962840309806) (lf 12684992653) (lf 12684992653)) (node (lf 114912858300559) (lf 15570108479) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726061) (lf 8560280123490093989908) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 3539313) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 9150485886046581620800) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327403610195) (lf 1004418179181199434) (lf 64327403610195) (lf 64327403610195)) (node (lf 136355885498580) (lf 111063828348996) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 51129237020685) (lf 94567664025616) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 136353804124246) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138003542139083) (lf 945853783786012680) (lf 138003542139083) (lf 138003542139083)) (node (lf 16443613405) (lf 9002956961756329164850) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 8707800062571324244042) (lf 4630585349)) (node (lf 127005338443943) (lf 105564391079976) (lf 127005338443943) (lf 127005338443943)) (node (lf 127557309112518) (lf 1004411579695415334) (lf 127557309112518) (lf 127557309112518)) (node (lf 108807751488355205487591464) (lf 8560226075896518934540) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 95117487743109) (lf 3260753) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439150206995) (lf 900825483422728244) (lf 32439150206995) (lf 32439150206995)) (node (lf 62127843434569) (lf 122607492595762) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 8707755006783841157158) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371454885892) (lf 3408255) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 1117002666804346952) (lf 33539064487979) (lf 33539064487979)) (node (lf 64327672045589) (lf 115461539430482) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393833) (lf 114362765934666) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386137229) (lf 954842291477512208) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 107758515421192) (lf 1728707) (lf 1728707)) (node (lf 12839352759550854397980) (lf 1044943972181000200) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105595) (lf 8707746009480191049784) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 8560280157574954451026) (lf 11208351879)) (node (lf 12416524455) (lf 864785690750517292) (lf 12416524455) (lf 12416524455)) (node (lf 981897982089117834) (lf 1004413778987139114) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621220008) (lf 101165002326036) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 11745239183) (lf 3391835) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834773) (lf 16643981364) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080978823360086160) (lf 990895278490615868) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419314385) (lf 103366038880306) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159239) (lf 13087719478) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 13825065036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1098995421161226388) (lf 1044956066809110620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956185273) (lf 129756465823826) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778267) (lf 94568469331996) (lf 778267) (lf 778267)) (node (lf 47834057990151) (lf 12818939916) (lf 47834057990151) (lf 47834057990151)) (node (lf 876645) (lf 91268860657676) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 8560181066288524214332) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1138699) (lf 3375425) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 963864884029259820) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 13154115652) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 8560090972305744085012) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389081661512728584) (lf 3228009) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 7822284280641524072506) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211795902611) (lf 1062972120760156228) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 12348751928) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107389979) (lf 14631329882) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 116562057658446) (lf 12685107357) (lf 12685107357)) (node (lf 66526426882133) (lf 11945787400) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 7453376416366379712562) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826967) (lf 7822284264148849655836) (lf 1826967) (lf 1826967)) (node (lf 7896134315035445444742) (lf 765693306889125908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 133056612319426) (lf 134149814779916) (lf 133056612319426) (lf 133056612319426)) (node (lf 3318163) (lf 7748542345840383574084) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 9003056050843736145988) (lf 1138821)) (node (lf 1376388) (lf 95668786282536) (lf 1376388) (lf 1376388)) (node (lf 57730333810761) (lf 990873288258060308) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 7453376395475658784780) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3195211) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 116559910174766) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 15838576703) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 101166210285606) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161207443) (lf 3309941) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289750364200) (lf 113262583201856) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 51132995624981) (lf 990902975072010314) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 120959433146436) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127537679366701088780) (lf 79169937899536) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 869299194305118368) (lf 105013293342740) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 138003407855771) (lf 1098976173398310920) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058959936815324) (lf 1098976173398622258) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 10000375941) (lf 3424553) (lf 8707854105766852788298) (lf 10000375941)) (node (lf 819750800968704134) (lf 9150485872852442087464) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 50032947060747) (lf 1004423674323501094) (lf 50032947060747) (lf 50032947060747)) (node (lf 132506789404841) (lf 9002956940865608237068) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 774698310208405636) (lf 3277139) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619585683) (lf 981890277923356724) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535388905489) (lf 1099000916571226162) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 107763548586026) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670547) (lf 900827138327379996) (lf 117108525670547) (lf 117108525670547)) (node (lf 94902964506261946789871642) (lf 8043735289215570313288) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134705007206611) (lf 1004423677276291154) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305946681) (lf 127556905664586) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6936696433977169445004) (lf 113259361976336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926090784102505085681668) (lf 122609103093768) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 121510733455517) (lf 1044949469739221000) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105535) (lf 7748569360841078079544) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 1062970465587003480) (lf 13356032135)) (node (lf 127555698237606) (lf 100067101294636) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535388921925) (lf 122606955724842) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742795) (lf 111060607123476) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222791) (lf 3277149) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 7822320307239519846454) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837136) (lf 115460666966066) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12416458901) (lf 13087801408) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026781) (lf 14227767372) (lf 35738222026781) (lf 35738222026781)) (node (lf 103367511432038939215151126) (lf 1062977062656868447) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521933496) (lf 15838576728) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86441664369572614215221262) (lf 864776894657495068) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821732469624815622) (lf 846753702135431180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 97865930522636) (lf 942183) (lf 942183)) (node (lf 2105585) (lf 8560226102284798001212) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9597722763) (lf 3506497) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204810) (lf 116559775957036) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 59929625468997) (lf 14966931530) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 9002857866071852417044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87970662170764) (lf 3195245) (lf 87970662170764) (lf 87970662170764)) (node (lf 7010591510958326464662) (lf 7822320309438543102010) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 133605361377491) (lf 945864779774967878) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 134152767569976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698127515) (lf 7379400270195359711248) (lf 14698127515) (lf 14698127515)) (node (lf 12684992669) (lf 119860592590926) (lf 12684992669) (lf 12684992669)) (node (lf 1549287205854937160) (lf 13288128520) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16846332141) (lf 9002902918560800620594) (lf 16846332141) (lf 16846332141))) (node (node (lf 2214830097) (lf 109961632350236) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 14966489108) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 7453313345080875483148) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 936856480538820676) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 8560235114981610897478) (lf 1204359)) (node (lf 30239724199943) (lf 92364077432872) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455614661) (lf 1062972117538930708) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642343) (lf 7674755338759085572108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 3391821) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 136351119769646) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 16376127604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 111061815083046) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 131954281152576) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133264076869) (lf 1062972121162809418) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 111063962566726) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736230924) (lf 100065222246416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 127556167467103) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029609626) (lf 882808885621522440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1126034063100707004) (lf 7674692312553558081592) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 1062963868517204048) (lf 13221666949)) (node (lf 1035927981531652230) (lf 113260972589096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 1099000915765919782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803273) (lf 1098955282677694476) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 102266796662930) (lf 13422362676) (lf 102266796662930) (lf 102266796662930)) (node (lf 12396576851988690042896) (lf 101161445818424) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13577380161132323209296) (lf 11409227818) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 954848892909928580) (lf 11677319203) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 117661166649416) (lf 103916399648923) (lf 103916399648923)) (node (lf 134704470319253) (lf 1099000918718709842) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950812216) (lf 13959364688) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414155484147122316) (lf 131951059927056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853765) (lf 14965997576) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826911) (lf 127550328864776) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 8560280143281303289912) (lf 2056383) (lf 2056383)))) (node (node (node (lf 40133315338245) (lf 3309881) (lf 1099008059235991640) (lf 40133315338245)) (node (lf 90068884478223274941366282) (lf 7822284272944942678060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 1099000916034355242) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255266891) (lf 120956211920916) (lf 8255266891) (lf 8255266891))) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 12214435894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 50033618214931) (lf 945863680263340100) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 129754318340146) (lf 7852679251) (lf 7852679251))) (node (node (lf 12349259924) (lf 1597516) (lf 12349259924) (lf 12349259924)) (node (lf 35738221977645) (lf 14362001484) (lf 35738221977645) (lf 35738221977645)) (node (lf 135804116164759) (lf 909804095508938760) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255332411) (lf 134155183489116) (lf 8255332411) (lf 8255332411))) (node (node (lf 1564833) (lf 100066027552796) (lf 1564833) (lf 1564833)) (node (lf 113812943986823) (lf 936825694683004940) (lf 113812943986823) (lf 113812943986823)) (node (lf 942115) (lf 108861046964236) (lf 942115) (lf 942115)) (node (lf 17248952513) (lf 8560280145480326545468) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723179) (lf 136350985551916) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344237589254090412032012) (lf 14093639762) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 8707745989688981749780) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114359947894926) (lf 3342701) (lf 114359947894926) (lf 114359947894926)) (node (lf 9076653868811560468630) (lf 12482871354) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929206034056162730178) (lf 1004423676470984774) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316468) (lf 114361826410556) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14698111115) (lf 7822176171160722800656) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 117661971955796) (lf 516151) (lf 516151)) (node (lf 1549304248486494280) (lf 720904) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 16846266557) (lf 8560199075189475590194) (lf 16846266557) (lf 16846266557))) (node (node (lf 10805813393) (lf 954848888547278876) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 882786897200971796) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 7305757406889440149516) (lf 7449944167) (lf 7449944167)) (node (lf 3260681) (lf 945863679793578052) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 1044942872669519940) (lf 286725)) (node (lf 319523) (lf 116558702215196) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 1004413777510744084) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 7674728317161321299980) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 7379562416274619760686) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929432590) (lf 14765514844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148748914294828) (lf 8707809040083765051412) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 5570207763) (lf 3457393) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 7822320312737077985344) (lf 35737953558569) (lf 35737953558569)) (node (lf 1744981) (lf 936859779543466058) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 129754989428796) (lf 16712114419) (lf 16712114419))) (node (node (lf 33537051025429) (lf 7379472327789397770256) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564847) (lf 119861129461846) (lf 1564847) (lf 1564847)) (node (lf 104576584825607806998102042) (lf 891810587452260360) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248919773) (lf 9002947954557074407474) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1089541) (lf 3359007) (lf 936859779073704010) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 7379562412976084877352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362699792580) (lf 882796792805621798) (lf 114362699792580) (lf 114362699792580)) (node (lf 108807751488355205487820872) (lf 8707773006888699510796) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 95117487743115) (lf 3178833) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 900822184887795764) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 1004413779524010034) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 127554489745446) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622825) (lf 981894675969966152) (lf 16711622825) (lf 16711622825)) (node (lf 64327403610133) (lf 990906273606893648) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 127556637229126) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 109960827043856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 1564680) (lf 1614019) (lf 1614019)) (node (lf 51133398229021) (lf 107758045659144) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 7453367412465659838520) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 990907372917162066) (lf 2617319431)) (node (lf 57728185999369) (lf 136350717116456) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509461643) (lf 1004410480452206634) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117024664621465768) (lf 91269397528596) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5301985295) (lf 3277145) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286643) (lf 14362001460) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178546321) (lf 936852082962071612) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347177) (lf 801734198066298922) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1761431) (lf 548916) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 954876376337989708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1098999269653364932) (lf 129749620613208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303956283625) (lf 14093582418) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778273) (lf 6862963500321660567580) (lf 778273) (lf 778273)) (node (lf 116561454579844) (lf 134155384815624) (lf 116561454579844) (lf 116561454579844)) (node (lf 1827031) (lf 81373255860236) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 8560172059089269456956) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9740205152082650513412) (lf 3506491) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102815948431499) (lf 109962706092076) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551710733) (lf 12617244732) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 7748434233061047418900) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907356971112272592904) (lf 3342691) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102158438020456222074355730) (lf 1004423676336767044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 111063023042616) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 14227767363) (lf 3959660571) (lf 3959660571)) (node (lf 12953559227) (lf 16643981388) (lf 12953559227) (lf 12953559227)) (node (lf 1108007568553853078) (lf 11140382728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056411) (lf 7674674294856513683506) (lf 2056411) (lf 2056411))) (node (node (lf 1826971) (lf 102265050841116) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 1044912086343999500) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 120955675049996) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 8707755023276515573828) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3457297) (lf 8707854102468317904964) (lf 155659)) (node (lf 11544100996) (lf 7379472340983537303592) (lf 11544100996) (lf 11544100996)) (node (lf 57730333745221) (lf 1004418175557320724) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 8560172032700990390284) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3293511) (lf 42332338626571) (lf 42332338626571)) (node (lf 15906349229) (lf 9150485876150976970798) (lf 15906349229) (lf 15906349229)) (node (lf 131405666967751) (lf 15570821224) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 9003001981259928535060) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 954868679756578880) (lf 66524816023605) (lf 66524816023605)) (node (lf 48933972369429) (lf 111057050468426) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 114362363281476) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 9150359758868735950864) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 131956025983066) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 121510733373595) (lf 97862440861704) (lf 121510733373595) (lf 121510733373595)) (node (lf 16443613373) (lf 990889780731117618) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 8707809069770579001418) (lf 1409392645)) (node (lf 100616656707719) (lf 9150449844055423057960) (lf 100616656707719) (lf 100616656707719)) (node (lf 127557309112516) (lf 909818390569893926) (lf 127557309112516) (lf 127557309112516)) (node (lf 108807751488355205353373736) (lf 8707800028486463782924) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 95118293082253) (lf 3162451) (lf 95118293082253) (lf 95118293082253)) (node (lf 63225878437907) (lf 105558217064500) (lf 63225878437907) (lf 63225878437907)) (node (lf 44535523123217) (lf 1004423675128807474) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040714415) (lf 97867943788586) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981059645553156100) (lf 3539327) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 67624059232307) (lf 7822347338732888768584) (lf 67624059232307) (lf 67624059232307)) (node (lf 64327135043605) (lf 115455096979538) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295513) (lf 115462277578826) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 121506572181645) (lf 9664299024) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 122608700391432) (lf 1613893) (lf 1613893)) (node (lf 1567303803656110108) (lf 1062958370958917640) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105591) (lf 7674737348549831868472) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 9003002015344788996178) (lf 13355835527)) (node (lf 15637749927) (lf 94563100688428) (lf 15637749927) (lf 15637749927)) (node (lf 1053955576127045770) (lf 936842187357421610) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 103364025614356) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3178845) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299827) (lf 7379562420672666271798) (lf 64325524299827) (lf 64325524299827)) (node (lf 131955422773392) (lf 1044938474623066172) (lf 131955422773392) (lf 131955422773392)) (node (lf 9445818464107210014928) (lf 107764085456946) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642887) (lf 13087752250) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1080977167783411788) (lf 1548349) (lf 1548349)) (node (lf 1098999269653250196) (lf 1062970465587028060) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410315284712) (lf 134154512400466) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 188431) (lf 7379481341585722294300) (lf 188431) (lf 188431)) (node (lf 98531217821735768226848834) (lf 9396019212) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942181) (lf 7305658327697637818380) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 7748542341442337062972) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2885787659) (lf 3408193) (lf 2885787659) (lf 2885787659)) (node (lf 837765199746654346) (lf 11543347244) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 59929625501773) (lf 14966882372) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846250187) (lf 9002812830075578630164) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512712200) (lf 3260777) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135802102669479) (lf 105565599039546) (lf 135802102669479) (lf 135802102669479)) (node (lf 133605361361107) (lf 1099000917779185732) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 120958627840056) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361555) (lf 16107724912) (lf 10537361555) (lf 10537361555)) (node (lf 106115557073053) (lf 8043744299713359953998) (lf 106115557073053) (lf 106115557073053)) (node (lf 66526426882121) (lf 12348489736) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250203) (lf 891810588660383794) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 105563585773596) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 1004396185324437524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 8707664920497642422284) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 909834882774548548) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 9003074065242245660740) (lf 1204357)) (node (lf 1409156) (lf 819747494782468136) (lf 1409156) (lf 1409156)) (node (lf 48933703852041) (lf 1004423673115541524) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 7674737324360576057356) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3244363) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841409253391) (lf 117659421818926) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 15839256684) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211047) (lf 103365233573926) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 3342709) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719529) (lf 116561118134336) (lf 106115288719529) (lf 106115288719529)) (node (lf 64327135158341) (lf 1004423676739420234) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 127556503011396) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280084) (lf 954842291477315600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151800) (lf 105015977697340) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224371956933029675210) (lf 882806686598234120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058959936815292) (lf 8560280139982768406578) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 1155205) (lf 3506473) (lf 8707908148962381332554) (lf 1155205)) (node (lf 1035927981531660455) (lf 11274911784) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 58829979639883) (lf 1044926379995160614) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 990868890010189836) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774704907479523466) (lf 3342675) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133603213631667) (lf 12885426228) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418129) (lf 882806688410271800) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 108863060230186) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312389) (lf 10469269532) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 116561655005256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330785941) (lf 1044950569250971730) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621024345) (lf 129755928952906) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 8117288054694580748428) (lf 116557896908816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681079912863791333380) (lf 114355585286152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853149) (lf 1062963868517138440) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 8707800052675719594040) (lf 2056439) (lf 2056439)))) (node (node (node (lf 891803995751956615) (lf 3506487) (lf 1098999263142838360) (lf 891803995751956615)) (node (lf 1400875) (lf 7379535393577343860780) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 1004423674591936554) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742763) (lf 114359142055956) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3293533) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 109963377180726) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033618231379) (lf 909834883244310596) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804368) (lf 11946098738) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 101165808402580) (lf 13423370312) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064504365) (lf 1080980466318344268) (lf 33539064504365) (lf 33539064504365)) (node (lf 103367511432038939215052822) (lf 1099008066416705644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315186360) (lf 16375513176) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319067) (lf 900805692213329948) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 882782499154460684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843811) (lf 101164465455116) (lf 843811) (lf 843811)) (node (lf 2105537) (lf 9002947960054632546364) (lf 2105537) (lf 2105537)))) (node (node (node (lf 10403029131) (lf 3522881) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422538) (lf 117659287601196) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132458639373) (lf 13959299135) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 7748515297854340235284) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155233932) (lf 3244397) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925158) (lf 109963645616186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410953375891) (lf 108858027212870) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 107764756545596) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 7822122127965194256400) (lf 12550627475) (lf 12550627475)) (node (lf 864795044787617948) (lf 131955220676686) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1549304248486510676) (lf 13556596744) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846332125) (lf 7674755359649806499890) (lf 16846332125) (lf 16846332125))) (node (node (lf 4362346525) (lf 8855337961075482624028) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453701) (lf 801722103908155412) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 7674674273965792755724) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 8117504248913009967172) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 1044943972181147718) (lf 1204363)) (node (lf 56628540203047) (lf 11274715176) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 1099000914557960212) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642341) (lf 7748542315054057996300) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017453136398098442) (lf 3490125) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131403384971407) (lf 864791188308672564) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 16375513183) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 114360350015526) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 136352327729216) (lf 16711622839) (lf 16711622839)) (node (lf 64327672078421) (lf 1099000918181838922) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 114362497499206) (lf 16577880279) (lf 16577880279))) (node (node (lf 86322065875085) (lf 7379562399781945344016) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 134155384815679) (lf 565315) (lf 565315)) (node (lf 9224371956382669815962) (lf 936852081955274760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153055660864929980) (lf 7748479288848530505784) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 1613957) (lf 3309867) (lf 8560280156475442823248) (lf 1613957)) (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 99740291233316286277107722) (lf 12819185706) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803241) (lf 8560280119092047478796) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1140973579) (lf 3490135) (lf 1140973579) (lf 1140973579)) (node (lf 133053390700723) (lf 622644) (lf 133053390700723) (lf 133053390700723)) (node (lf 12396716465226540187664) (lf 990893079467360312) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577380161132188991568) (lf 120957688315946) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5838921751) (lf 11677491246) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 119860189937736) (lf 138001394393267) (lf 138001394393267)) (node (lf 134705007206597) (lf 120952655151192) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445145505848) (lf 120960238452816) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615890572) (lf 136349106503696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 116561655931074) (lf 120952655151112) (lf 116561655931074) (lf 116561655931074)) (node (lf 778331) (lf 129749620555784) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 8707854095871248138296) (lf 2023663) (lf 2023663)))) (node (node (node (lf 40134926016521) (lf 3326265) (lf 9003056064037875679324) (lf 40134926016521)) (node (lf 90068884532266470469812234) (lf 105564659515436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710789) (lf 12819251250) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255266859) (lf 127553281785876) (lf 8255266859) (lf 8255266859))) (node (node (lf 9346855575561) (lf 3195235) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950966136852) (lf 1116992771199696950) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102158438020456222141603906) (lf 1004418178778546244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 134152364916786) (lf 7852679219) (lf 7852679219))) (node (node (lf 12349341846) (lf 136347495530531) (lf 12349341846) (lf 12349341846)) (node (lf 35738221977629) (lf 1117010363385823308) (lf 35738221977629) (lf 35738221977629)) (node (lf 135804116066455) (lf 1044912086343319560) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255266875) (lf 129757942218856) (lf 8255266875) (lf 8255266875))) (node (node (lf 1826977) (lf 7084387479601361141788) (lf 1826977) (lf 1826977)) (node (lf 127008023060679) (lf 945832893937762316) (lf 127008023060679) (lf 127008023060679)) (node (lf 106994141370981130044981282) (lf 111060070252556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 8707854098070271393852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 900815587817979950) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827885064449117683724) (lf 14966997074) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429734148749317144620) (lf 9002893894868871446548) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114359947894924) (lf 3285391) (lf 114359947894924) (lf 114359947894924)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (node (lf 8043744303020015894674) (lf 1044943972181205062) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724918087124272185396) (lf 115461338054716) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14698373275) (lf 92368640737296) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 119860995244116) (lf 516143) (lf 516143)) (node (lf 1794139) (lf 14764703752) (lf 1794139) (lf 1794139)) (node (lf 16846135485) (lf 9002920932959310135346) (lf 16846135485) (lf 16846135485))) (node (node (lf 12953329821) (lf 963856087936237596) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852103) (lf 1004410478975811604) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 7748479264659274694668) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 8117513256112264724548) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p35581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31406e802b004e002400090a10fda0e9c465827905220a1c3f28e571cc2392485283c3107610743f1889b1ca51f961d38027001200043f28f4307860f1c20e85070a8a3ca47aa8f630c020f4c75fc7310be242ac44347e58bde42cc1d3802701660f1c03d85410a8a3d7475f8ec51e721f8432b84630fc942ce2f783a7004e02cc1e3807b0a0e150475f87e12152426410a4ebf8012000c41c8893214a3ae475f865508c610f2852c0070006195c12e50998e621ccc776824d1d45226e44490988fdb00b40158027000e000c7288e99214a09e414882871e323ad432b825d107220fc3f087ed121e226c8598f1b0166009c0048003003e01ec09e8f0d0a8610f42318f14a1670a4478c85ef051a3bdc059801f042a093409e8ee30a0e1ccc16a8704a1631ec43dc8796a15f051c0f9485f8fe2217a856c007000609f412e88390fc21f92764c6570caa3b22855c7e1215323a44878ee4a1432a440e880c301c2017406280290056009c427909104f2371c6f08dcd2142374c14482851bd6376410a83a7004e09346eb90a90cb637b2854c5ef074e009c16a8733078e141c3828de5214f24443f188c30af942861d380270012001400090a10ba617641e183c7083a141c29d8ddd1bca378c1e98553111a138c45ac7e9116942861d38027000e000c12e883b0fc6222484e90a11bb942760048001213318041e950938c5623ae3f188ea9dcb18ac2ea86fa9523074406180e101ba02f45484e178aa6138a548c1830056009c23f88cb05220a345098a2f12073d044818e9e945f0e9c32f80b3078e397c6498f5f00ee01ec2a0853b0a8a3cd47ac8f4b0b32118c2c08a91145e1e7a509c02d004e3c5c74c8903849e0852465c183214911fe014802708fe085245cc423083a386223fcde9049e37321e2c7e31111074606180e100ba016c06280dd03a2060c23f860300120004003822310621fb444783d3005a009c1e290a5050e3ad475d90a31d6d0f1630180090002001c11188310fda223c1e9882d0fc223a401680290056009c8488ddb074e371c6f08dd31bba0a2420e8deb078a17bc2a2862b1bca22763988dec909f00b40148dda88ff00b4013822101760a1c75a8ec10cbe3aea110c02d0052009c6f48ddb0cbe37820e8c0c301c2017402d81d303a2072c0e2802d005200ac00380030002424c1108603044620b441787e10fc6233c474883b116211fc12e47e591e61a122c3c68504b7224c49188f28443161c84982570306030c070805d00b602f40168027000e000c848825b05220a343f28221105e1f8c41d825d0cae3c643facf5f0cbe3d0a110c02d043200ac01380070002088411182e10c0a1fcc3fa865f1da6395c63c8f1f021e419c2a282a1083e08547a28a7f04a60b5477447f59d9e3c3c6358f0b1ca20a842108a7f1426421484e82d51e351fce78b8f2721463d023f2cef71dfa197c782425b818a016c07080c32126017401680290056009c0048007000600043f987e504ba096c2e685d30bb20d64111882d10621f843f6890f111e0f4c3fa8ddb074e14c41e285070e0620f66e385451bd91f96014802d004e001c000883b0fc620bc11186050fea376c1d387e48feb00a401680271c3238b48518e0e8fe700a4016805b01c2030c8499091004e001c00180011bd2376c1d3872d0cae097441d87e3105e088c30287e58a620f0a2c3d0930186038402e805b017a001c00180010b0e088c41787e31076097412d8657065a42443f2828d05223c1a3f2c0290e5b37641478dea8b0f086400380030002174c2ea860504ba20ec41e87e30fca20bc427822105c6161c848465f874e108c1e1465b8a8a0f1a2c3c257005a00a40158027000e00142c3832d05660b3c10a909d074e197c1298ee91c9a3b9477a84210cb5197e1d38e5f1e4e3d047b0841d0cb715141e245878b0e0a347708c651dfa3be41508f0504a6108450945879bd242646ed8531142616161c382a08a63108c20f8e1688ff17342ec86570cb6197c33086290c561f3435d890112061fd43f988cb1252207c44e88b90f56065423f87110e5e1cb42c285310b0e16aa852c0270175428e1d390a1883a0f0a84fc7ed1135427678b82531dc5426e491882ca133094c6eb5097909e246441e50958c0618aa2c2c1d30396002400284e709c616942c2509384f242460138216901f2424407414f8296053c0124149829a0524012508f82860504012439987020e62846c76702ea166a845c0c301d9422602a823a87230de41c84ad3821e0b02517c7b50f62098c1524a25945e0c3c180830d144928be8448ad3060628ba844c3050622288a843c35715d9421608790838dd20b027ebc1d903c206ea7dcc1fb028a057a7d3c17102ea11427cecf9d1f6611e47d34f9d88ce11847d64f6b8f6a1ecc0d081a903e53d9e7b58f9d1ece0b3c7dc4f9d85aa0b1c7c34f6b9ed63e741658fd6a103076c0f181baa0ff0fec209840f1b5541f62f182b7047941ee3da87ad04ce0d2a83cc10f004a17ac1614fa39e0e1adc7824fa19f421adc7d15075a0ea41c45949077895a2d3283acb65168241ce25a84a7136941c625984a9166541be026906d80a207ca835c31b028a0572834c039078d419e01a813ca0cb142c28e8e84a0c70e7c29283b4a0ab0a0413e8dd29c6f38dc71d847720a938de23c84751c6d) (ReplayFast.packedGroup 6 0x39028a2d143228a11747085149882617cc1dc5147849a0be411e514588c6450e7138e2308ea38128a0c47108da116c7f8513f9ade03946eb513d8f6e1eb43ab513b9d32091478b5139828e159289bc46508c2403a89ac031225544ce0eb81e102b144c61c186e50dd20d1a897c20900e6097a896c28d224544ae2fb83ba907311e42fb8657073e0824037803104be20e41dd488391b2220a894c1d703c2057a893c03f0429449646c881aa24700dc10b5121910a2076435881ca23f00fc10950898c2e422288ec125032d446e3eb879aa2331a6c1bf80c30531445e1b991158fae0e62889c20507311e7e05780a90f3e013401251119bb60a3477b506d80de41b2887c5f50d09443687287d30f95442e1d485c90b8e0fca884c7450e9a1f2a426c527025503fe491884c81f303fc0ed80f8a20f00ec10a41618402033c07b415d82ba07640b0510582361412172c37d05c9440e01683b700c644063fc887ca1ff00b40148e06a1fb00b41db50fb8752013c06c83f2a1f30ba484442b9804a052415c82f8a1ef3fd423c8e28a1eb0a1c879c037042543c603d844ca1df21b4876c92b108d207e493881ea1d7080c874c14702bd439e35e88a191722282872c7650ec617b205dc66b0d6102de05b80150175436603d844ea05b3d0c22f8f2c9c5f38bc7fd90d91fd538be816846108be38ba816d02d08f23872871c66f08961dac2f6439b87020e6a870c70b0c8d437e3a58646a1bb072c07550db8ece16dc3cd50d988ce117c70350d78d361af286ac69b04360a6a24fc5c901b2127a869c07b08a143463b584ef0b35433e2db83750f3943368668ffb08ee38ba866c47508f6381a820ce2b208211e47fb50cb8cce1a42864c3710f2d431e0a282030632057a862c76102da0cda861c3830ee2430634f87caa17f17141c187730f9542f601e83c2a177085401f803b0a9d42e6379811b058106fe37185ed0e321c320dec1bd03ae06fa75bc5df1d6e1a12856c2d10a5e041409650ab8c0a012c1ea50a98402057a3fcc9250ff1429635286d48eb31da43e547558eb21ebc3aa509d8faa1e5284cc24500cd424623d8684a0db00a423980e501393b26859887a9d7f177c75bc8f31246237270bc52d0e052a4632a8680945f195c13f8680903307ec0ad47e991021fa440c812694270d040f949cf876e240e34288f790fe221e48c88f69073221c41c48938e4e054417c48899126221e491887a909f17e4019852f077520ee36386c10f9520ce28d8107025920be39381510ac920b647f88188feb1d043a387ca8fdb00e41e147e38d461b5236cc1db03b20a9c3df82fa8da71a9415346878ece166a02ec3ab00b91a0e028823a8a631a1c2e6868283a305540a981f281c31b4c3d886d8817b1954231868480bb19cc042844e800f001c002890280b7043408581f28013031402d805d01c2030c05e8009005607441d3802707860f1c283853121220a447a18e61083a196c7aa8f291ec63afc84e4531804e424414887f483a300b401381d1042d11fe4268923121d0a863158221952220b20e8c2911e3100260148de1109e0e9c01383c303a200a4015841d1bba427444487e31162371c01383a7078e141c32d853b001200146f68de31bca1b7470b41d1909e0e9c014802708fe42e429883c2817b074406180e100ba016c06280dd017a0a84110449f8d5e127a152c38705491f960d781ad0f391f862e486af09451e7e0cf81a7015207cc08587e08f3b1e743d6879e8fc302cc012819f034e41b2150c02b004e0a843f683a70fca1f8413c82871cae392485283c3107610743f18e53111242723f0c02704260e9c2f783c3016a01e403d8e551cae392432a841d1066394c72d8e470c02427412688871c9a1f8439c88e90c551f968488279050e0e9c33b80270cb60f0c1e38507105e1f940cf81a7015204d410a8025139e1f845098eab193a32848364a138bde426485449cf9072221c852909d1d76107475b482f8bde180c855882d105e1f843f188e9107618ac8528ec50e623af23f6c02d00561fb472849038dbe0ac2419c5ef0012000c30190ab105a20bc3f087e311d220ec44a8629214a19f421e47ed805a009c4198279050e31ac6378eb5214a20ec3f1882f111242ac84e8e990fda3c2c0cf81a701520ea402a81f302160092419c5ef005a009c05d80b5035e06b403c807b1e2a3bdc7648eb5215a3c323f9c5c9093d0a860158027054220cc3f982a1805a00ac728802d004e085c1438f171e1e31ac6378a13043242e41508f0b075210844e781fb033e02a484781f29067397c32f8e568fe31fc441947f3874e19dc016802b004e085c1e183c7051a1fcc85c8903074e197c5178c8f19263a9c0cf81a7015204d40f98051004942e600480070002181411183d3216f20c4447c8d9111d1fce3f9865f083e3c7a856c4632159088606180e1018a088285ac7ab0d7a24a445cc92b120120f64918892844300a401580270442213c1d3883d078d088602e805b004e213c1d383c3078e088428385f50052009c0048001117208546f09099083a3774854860107a642ce3f08886917300a430190ab105a1f84474862b0e623792298c8b90a6238b2855c0070002180c11150a1910e2a4649188e88cb70e9c32d48cb924620e244dc3c51129074654881d10306030c070805d00b6)) (q (ReplayFast.packedGroup 6 0x3ac477188391bad45263f58828a28f03ac35d88139026243289bc6a3094144d62fc91c0a2570f642b35103818a03b287ec6a30dad438e6ac8d8304fe35a2866cde91ebe09fc76050c181a21612856c11b0de60b0a848c013003a04f23cfc0350f3d422e1d59184a0db451c11c42b9870a0ae24e7c39f139d3b962f88ee4a0c70e148b15041870e454a70bc40722d524be1cf9102909b00ac426492d8bea385a495c5f5212124a6866904082db16fc0b6492788ce44da492c4792269248e0169148923b1d9486043c787560f1a48cc37f22c1244e1cf912a92130e7c87e490784fe41b236cc1dd0db1236e1d590e291b300cc856439386f20e4a14cc37f0531097e104825e84bb082412e444187461102452c1f921150f3e1d083ce87ab0e841ea42e786fa0b9a112c2070449088e103822285370dfc14d443d874610f2159c20b05650e3e1bc838e871b0de41c6438b86f20e2a1dbc39f076d21e6019906287670e7c1d943bb873e0eea271c3a509c50f461d083d087a70e841e943d787420f5a26fc3a509bd139e1d284e689c30e9427044858b86121243bc87910ed21a643c886890b321e442c484b90f2212a409c8791025075646d81d4904b236c412489f91b6227a435c8db1149204646d8810802321ac008480d90d62032400c86b10011fae46c87ea91af236446b480b91b2202a47fc909120d2116484884490a7247442948bd923a22f2466c9271199218e49388629087249c42148e39256238a3f7c92b0fdd2186495886091cf23fc48948d591fe2352463c8ff118d234e48c88d29157246445548979232225a403c919100d230e49288c29153249445448dd924623723efc9230fbd22be49188ae8f5724bc3d548e5925a1eaa471c9290f55177e47185de91c323842ef48df91be177a46ec8dd0bbd20ae47385de905323942ef41d590560752413c82903a91fbe41381d480231fbc00847eb8fd600423f3c7e700211f7e3ef8010a3cf00f42a091e2866b0dec19a433786f60cda19cc37b067115562e085548aaf17042ab44878b86121a83bc4b320ed10ee1d1843a887f0e8c21f4439874610e2272c3a509c941962929064a36717148d951a187064682343c5c50d0d41a61d39068a2f70e9c8bd51398b8e44e28b7c38322dd45de1d69176a1f3185c87c512f8cc244ba878c3ab21e144163799104a1a70eac869484f873e213a862c37b218943661d590d8a1570e8485550bd874e42f23f6c3a70fd943462e290d08da70e1c369508d8b6e4232151c3870545128e2e484a2a3cb0eac83443c3874e0f0a2cbc5c50b2d0f061d383c0a3c70e9c1e343bf874e0efa229c3ab08a511361d5844c88970eac225449d8b92127224dc5c9093512862e484a085ef0e1417b42fb870a0bea17ec38505f913f61d684fc869b0e0c1a6434787060d1a1a2c383068914161d6850489ff0eb427f43f187520fc22b4c5c70ad1159e2e385668acb171c2b242f5870a0bd217cc38505f10fce1d483f287df0ea41f743eb87520faa1f6c3a907d9113e1d5844e88a30eac2284503875a140a2b0c5c70ac1158e2e38562872f0e041cb439587020e522cfc5c50b3d166e2e2859a8b3317142cc459d8b8a16727d3c3ab1f4d46be1d491aea3570c7c8d55175875a45d288bc1ff222d20be2e3882e91270e1444951e18072197a32dc03d0cb5477e35286d6a3bb03f40268238a3b7072c0c951d9a11208ec306842aa3af044409e51d580660ee28e9d1210771206e46c881b025520d648e8834a3a3051c0ac48bf91b622fa42ac91d10a911fe23f82b0a39f1a9436851cd828a0ca40ae51cb83f605628e4c20101f9471e0b981b4a38b08d48e1c0130429470638091bf877246f64418914a37704148c851b984060e628dbd125122946d634485eca36705f434351b180aa10aa8d7c0550c2e0fca8d6c0d501a200921dcc39f077146ae1c2871d028a0be283dce5d1e06062c6f34e8382f641ea73cce790a1a149c2918e769cf33a0c28d85171cf13a0e741852f1ff946a63b385b70f3114061d68500a34f0e1c06686d2a34b051c8c551a383ee0d540b381968b07146c7ff416d82da1d8426b8582a3431da41a3519f8ada2c628cec60d0c95466e350869f0bd946661c2814505e9246e48e891aa32f183432351959d1e404428c904ea3271ebc3db8794a3230e7c019812b22420ee2280c6f30a01463e0b880a9036946363ea868f0f2d462e2e3872307be159a8c4cf1b1cc614647a74501823614028c3c7d5218245cc2f65185885610bc24483f2a3070eac33985eca30300dc148821286930e0c1a4517f83ae45f60f08156908321ac420517b807e0f1a8bcc1fb03c206e28bbc1110a0545d62e285c709f945ce30a86110f950ac610582b0a2e30eb40888500a2df1da41a450c18faa43028b6c3ad0a0145ae300804922d318ac8b3c06722cb23c43ffc8d90ffd458e0a282fa9173183411b48479172211a8b0c0c305350d2e1c1834aa2bf0e0c3b4834aa2bb05cc0dd515b8ce6021413a515983fa02bc07d42a7870e0a9a8abcdd31bb209f46f54227840e011c11351558be618aa8a9c2a322a31ab435485eca29f154c2bc43b5873e0ed28a6c20900de097a8a5c42f0856123c1f95145934627c40498a60a00f451480384071fc920e613f8838a28b104c1fe901ea287450c8a28e0d08be) (q (ReplayFast.packedGroup 6 0x20ae330882b225d4e5e123802d270947161c2838723894e560098216a727199c86c51bb8a5e46ea9c8c73315994e3e37381110a7a45b29c6c04900cd4e2e037809ca7134e141db536780924d9a9c3c673010a09da9c2c8852707200403352bba57618aa9c0c7ff00cd4dfe330843ca6fb004c8f1537b849a441a9bcc5e1089d4dde08282d1269a46de8db884ca6eb0e0c1c29344a69b17c4168934ca6e70f542ea84e2a6e3138c9b7c8b511194db62f887311c2d4d3636f934ca6d704149b4c7df26cf1fdc0335365a0e62ccc25589a6a6c71ef40f285390a7e166a9b0c385070e4d7e30b805504794d7631e874ea6b706b43cc53598cce434a9abc01b01654d56244805ca6a718041e753518b12434a9a7c07101414d3639885270e014d2e29f9068858b0e0c1c2811b0de60b129a4c4c501f94cde1c18387266d49461c1838724a14d1e09591b70e014d1637482bea6870a44891534180de028299fc32721514cf6373870ca67706bc83353398e622b3299bc07904dd4cd62038601266701241ea515587f618048aa53318c160fc2997c73515994cb6370810909c52146158881b10a14cae0f581dd02bd4ca6373917682b707ac0ee815aa64f07ac0ee8158a64b1a6c35d5137898a44da991c7d1244f07e491344f98bc60fbc27c8568a6431f6431f86d0a4db1bc493652c1804a46b4960531f812a07d40cc531d854a0a9c132822d0bd94c6e34d84b90d794c660f0859ea4e3031c9385317916a177a90bc7f30942110c90b53158f5e1efc368531384060e52988c40f22a94c3e023802d00ce44041da530d82fe1dcc2cd530b8fa61c2c3a953098192032c0124845908a0e4a983c36b22bd4c1639282fca6071c5409f82e691cb0814191930290c7218c47253038fb60e6a8f6c62323d94c060a88568a06b1c4439e4ff1a286249c7f884792069045608c811503e540c68188e3b08c2402297fc4e90ac138de71b9004a5fb004c00d80b8a5f726fc2558b78a5f30e0c0b981f2a5ef05cc1a54b93972626fc2588b78a5eb1abc06c84a0a37b46f437d524b827e492a979c07925e14abe95783b6a42b07f490a52f18cd209ca940c36d25014bb697689bea5df05cc8b752ed972612dc5b352eb8dd21c32974c1f922321f44876886d07254b9e0b485a5223924064718900a1bb07d4408882521b94b96099813b0049203e40780eaa5c713a42b252dba5b605e415e52e1808e0892965c6af25954b7e0f482fca5b742e496d82bea5bb04e40dc52db8de2166a96cc36922b94b5e17a87210585431615590c4a5ab0aac19b52d3821e0af2968c1510acd4b3e8d682a6a59b1edc2cd52cb81b20a9a925c71505c9228e92588a2a5931674963c1e30fe54b1618b839b25871ebc3d892b8a583098c15252bf828e44aa95ec1e30b394aee47588dea56f08a415185850f7e4ada95cc229054e4ade0f482fa82d705ac19b52b584c247a606c91e8a5670274958c80d11091fae3f5883ea55f18ac956c8eb10f94aae10c861b04a94aa60b7813103714a9e3de879aa4df1dc4134834a9fb70e0c9374fc587b2126a739cfdb1ce614bc7e252a583c603f2951c61307e14a8634786d4a53f423c0af502da05a3c3a94ec5e70e194a261339288a5370f64212529983f606ea94bc391252b0664949c82510e94a4606280eaa51f01e401b80b4a51b07ec0da528b8faa1a3c8525289856a0092943c17f22bd444e3ee9112a50b02bc917528382de05c40125115828e159a413c2052229203e40788269203240435d51858c4a017c8c2528182e6457a93fc7af0f6e1e6a93ec68511fb203447e527b9bce376c22e8ddea4f3093c883527788c23c6293ac71f0f9549ce21992718d3a1212937c76d069249b637687caa4d71f741cc42998d3a0a62934c6690d21499e01d8216a4cb00c40505263a4c611dc2328f0ca4c73c542308f32a4c319c413b525f8ee20d2a92ec1fb02bd496e061869b228d4966371870ca4af1f748dc5255818603aa929c7d7237149463348270a15f171c857524f826e04c4012517fa2fe06da926c1b102b949260579248a49722f42ab5249819a48ba923c4e9227123d647588f4a48b047c17f815ca487161415386a904e9055e1008157245d490605680f8a47f052417d523d818e121a91dc7dd243d48e63b9859ea46f190436b521f8406487a91ac0ad014e0092919c1db02af07a40ab523187961c5409f8556a45f080407a522d828a0be2915c0c3244d48a601a80b2a44f0e4442280eaa4471db49115225819603f2911c17705760d32910c69b240a47cc35d521f86420e6a90ec199104603aa90dc1db243307a40ac521787b617b242bc82510ad485606780fca1bb43740cc52138c1a08e2908c1750b39483e34c8484a41b185c1f840f783c603da905c78f0a9d482640e88c8a40f05fc3b9859c8f430f6425086bf8f7e159a35cc6bf0f421ae2902c1f724071f441c84845902221d2141c391050621144395201823e05628ffc14502b547f647f86bca3f73c542368de6a3f301ec05c51f788d6376a8fac7670b3947ce43b890ca3e3026433e8282a3df033407a51ed8d321af28f5c6a5054947a635782a4a3131a7414d4e799cf246228e0c28d21e5461607688130d7945ae0cc80ef1047203c4115163916a22028b0c13902b1210644188289057210441551539de6) (ReplayFast.packedGroup 6 0x2d8c2e4843716f12d662e285471a7a16045c04b538b8e1714a1644dd8b8e17142ec86db275650b469e44db806217cc294943d1102239c26d85471709136e29485f30b8e171408885050db61bea1e6c0bd1926345c6a985f1087a0f3428384db09ba339c23083bb10fa23ac6a08731262208fc85d44dd9926354c2f887b30f82514469a874f1a821cc426e841b1781137621e85c70b9213742a98cfd235e30d45e0883f808e09148b444dd8b8e17142e48b8916e610cc5af43cd879a136e0148bc0879b354ca158d350dba324c2f88d1700e220fc26d895919ce145c23085c70b8a17245a88b53168e0eec26e8437079a21ea4acc03d23c520fea158d351aa2119c6a98c930f661f043a78d410a1a1cc45ac44db8412517462b443d8b8e17243018601186a46bc67e40bd817a20fc32d8c431916136c67343cd907a0e8c1e6843c89b711840188c930be645d469a80710746171c2e285c9194e2d445a98b4712b20eec26d84dd086e21ec1e6c7df11ba01041e69468994f45d469a850b1a81322e62187bb1916329c65791750a3a34c2657c46516a9329e2889400991711948ba85c528be337a621d1751a1a345c66c851108ee2d5241fcc07182e45d4607858108ca17145b040bd97ea141c0448c9303e2079c2a2853d28c6021c6218caf1a3a09fc32b80bd28ce0cac8a68839107e337c66c8ce7213e4eaa05ec6570bde01bc104853d0a8a141c645847b017a343466c8ca70dc200c41dd887b110a22bca3740bd817a337c2c093ab113222d49e78ca4817b11ec01883bb10fe221c05e4caf9926141c2a2853d28c6310c037820928ca350469a8d1719ce0e9433085f3006211841dd887b110a22bca359467195e042437084e3002223742a9804128d317ec8858cfca8cb324c28385450a7a518c621806f041202240f381f1010e1eeca348d0d1a2233642f9803108ee0eec43d8885115e51b42ec946f28ca329aa37c53d1a1a0e9468885070212138c0088553008233cc1d492e4a8db22bc1d2806f041251aca338ca702121b84271801111ba154c02085fb221633caa35c7bb03ce51aaa34c7bb03ce1984a348cdf0b024eac44c88b5279e5194652546ba8460d2aa34c66108ca17cc01883bb10f620f49d58c7ea8cf1ba4626c10f0585310e3dd81e7188e31346288c570be600c42c0945310f621fc4578887279e02f46218c5b28cb1ba408782c30f1e0d2aa31c53d0a8a141c2e2945d1a3a518c66f8cd919ce16044938b60a8c7322c1cf892510fe221c64985ef18ea02f605e946184f2499a68ec5c51a3a354469d8ced08c2517e2c08b60a8bb0a24933545ba6824ac44895459a16622bc27184e10baa10cc1e75457809618141e947e7916a1f9aa2ac5b91405514e23083baa8a314eca1553ad84fe4eb2a27c5c70b8a1724226844b003e51362f38504a7834f04442544b8526499aa24c5c50b9202143398452a88f1ba416154458b8a1724226801523c5510e47386faa883508c9a181b6a87f171c2e285c907d60fb42f0801b08a550f623b83ba8533031c14c543b83da077c0af54398aea50de461887ca86b041c36e9148a86707b40ef8158a863201c3fd542f8fa21a640fc84b11a8b35141c948638ec2218c86251fd808e24ba6a2d1fd10e52ef60f685c703be17145de856f0ae229045be8b8702b2057c08f813905fe0c845048ac7163205a40fb835f0f9e0e3c43a8825032e169c5ae4bbd87ea171c2e48d45177a104c2038ce319f20fb400983c2a85b0444282542b8b8e1714a1451758dce45d2a14c11109fd509e1d69104a84b0a3c1085423851e499aa10c5c50b92507e333844aa76b195493dc5f72769498e931927aa83b371c72a84611ca1506e10183250735483602a920ca833130425054178fb21d5a3acc7d50eb1505618d82faa8274ab431440f783ae03da9fdc81b27f5504630693e6a75701c423293aaa81f0cac161540d8c160fba404c82d1011502e3ec874f0f7e1b3aa04d36f09bd500626a85a12801501e19d8274a80b1cc42b954038ece165aa00c5970b0211945a953ff8b022d4a9fed12527f7245438153f98e4617b29fbc667089d4fd639886faa7e719cc22853f180e2119c04e53ef82ea167a9f6c82f05814f86038865527c14fae300840700920f4a419c2d92766062c48a912510654fa632b827f22994f9e174823aa5c3180c97053e58c02101c31553e380d6025409353e188ce10f29efc2e905814f760a38562a7b711e41db53018e4e4c029ecc01b089d161e038865508ce161c21e53d784ce05ec1a253d5806a04f400f80b8a7a716248bb53d1803e02d294bc1f7252d4f3e08486e109c94f3622f86550d094f2e1718314a793003c15953c78f9e1cf41c9892190ee24829e2c8e711f14f0e3e78392a78320740954851820a00cc42847f18fe222129ded3bd225a2f329ded375277a19dc3de87b50f2d4ef69de8c96a77f0a1c99b53bda6862f329ddc41323214ee632b8680a76f005c00f80b2a76b0eec47b86809a5b149428c8d2ca767146c36e8702a7630e0c1c292d2a75f011c03353ad8cae24aa9d5c581087d4ea603293a7a2ca18a29d2c7390c554e8e3008628a7431b9c8b6539f835a02e20adc385070e22e4128815aa73b4e349cdd1010771471601683b922020192611cc23238a09349954829911e20a29ccd10702b1)))) (q (q (ReplayFast.packedGroup 6 0x2e040f88c1708f6324c3e287b309aa13742a4803f10821b3c60586b716c921062e383c3083a300c2a98b5c89bb2e0423d81f1017a51245f7865704fe324c2f7944517fe00c426dc3cd139d07c66498b810bde02f4a2485c50b922ed40f88b5f09ba240c4208c4709b6337c1048657074a237c1e2844d0896006c2f0910b19aa100c2a983d500922eba420cc93017a2e045da81f1120613745af9449140221042858c50908351244208c5d0bde00c423c840f076e220447393f49403324c5c085ef006211e405e8bb503e21374207827f0cae273a481c4dd16be17bca2485d90db6240c0188479081e0edc43d88cb14021b743708841196a3174087940f27d128062f7803108f25124628827f139d13765af84dd1a62512436e88411a95240e5af87bb03ce337c36e86e119de32943c8834b28cd1376671944918aa0e7c5af85ef2892082432b8d311082352c28b892510f62374301860109b921060448bc08bb7195c13f8479120507c65da8c9328922e240f88c55188e00c462b847b0bde171c2e4840f076e21f44759107047e1f048aa8603189246bc610443d847e441a0f8cb89176a324c2f7820903e2176c2ea86db16a610f46509107047e21046718cdf140223a431583f5080650fc66a48418db62d4c2ea85ef006211e43e08d310dc232b4a338d410a221f2619588388f83103c98892ad076d07c65c48bb519261eec3d987950cae08242f79107047e07c45a987c119be136c5f583a5140250fc47483f50c551f0632b827f0bde00c423c88410c0618045cf84dc83e308fc32b82090bde51243e487c503e207b43e085c50b92178c2f386e70dd2114c00d910b17d621043018601178d21062f7884097d7337c26d8ce319aa0e9446f840321252f1e61682a520d9210623c839f0cae09fc1048eb6887b195c10485ef17d60e7c5e3843d1a6a145c36e884112492fae32b827f041217bc66f84db17d6339a5c4cbb517112fae1d2847b0dba3ada5dec65704fe11e40188bbc971351246498b890e6231546718d41178f0e7c29493ad11ee24925c4d44919262e2462a8ce304fe00c423c8bc707ea0feca1f8cf8978f195c5dec5ef139d2e2664985ef28922e2462b8ce704fe195c0188479173f103c4e74b89a89232846209107173e499c13c847b19261cac2f782090cae2e245a9870d0a0e1a1447988fb11060ecc66f84db074a28025cfc23f17792e2636d8c6f0062103c32b82090bde0e7c1db887b10fe2374443861d0d012e066498c1d170217cc5da8cec9703324c05e8c1d289e34eca248c5b17122e0404485c50b92112c3278bb519da00c45cf887b076e0ee423b85171aa2355c5e0c79128952e7e1049461173d2ed63dd87b30cb6479c3ca4ba5803e04f25c0c5c70b92180c3008b80973f0e9446588dd229a1b8436e832b1966519c6ab4b8987ea50fc68184031a912d66442880d2715280632b88cb11ba4fa437086dd06563294a338cee817b02f4a198a0123ce00c46374a019402326ca199461017a50cc8f38b5918de2d7c64985f118ea31fc03884610dba145ca1183bb18d221ec44288811196203447380a124ce0a24620912f06b21c0a5acca01017a326c3c68ca0940350cc05e8c9314022d642a18ca096b317bc63a9267007609e48f18b9f18de2d646424a01817a28045c48c75192617bc32a846724fa119c03885c50142060c2dd4b9f88ce19544814b89940250cc05e85c5050231a40d885ba94031bdc64985ef017a50cc5af85070a8231bc63a8c8518fe280439886dd23792e1620989088447180c023824504452e0668191af18752dce209939696c719a413a4b5f8a6e50aa500ca0116b3118420783b69403338c6888d4b1a62145ca29483fa5620eda397c20b11ba1b8436f8c0f0a6a307a32cc65d0a7e307c60986dd0e624aea1e6c413174902f605e83cd182e1964603465d8b8e1724301860117d646bc601465988ca307c64987b30f82304c3a7873116cd10de20d8ba4879b02f41e684370cb2197423287b30f821d3c5b3465d879a02f421b865908ca5144649865d0e5e1cc469885810b8a1eec3d981391402064466594230f291cbe2e2945f1a7919762e2865d1a9634f42848b728cbb324c3dd87311a62144ca0046599926347c32e86590e62344232ec7b30f821d3a32ccc931a22514468686590cba2d0c20d8bb48cbb171c20e8cf30aa62e3232ccd0908e22d9a26dc5c70b92180c3008c29235e335221bc0bd086e324c6778ce30e621f043d9874f0b8e17245d780290836136c61491af08562d0a26dcce3083633bc39885f10c0620fa21bc7c1017a1ecc3a783cd192610dc26d87311909136e5af84da89bb171c2e48c31235e33e221bcc93086e180c3008b58886f324c6a5840f006217cc5b1943d10f620f468f84dd10fa23ac442880121660e7c3e087b30e9e171c2e284db0e6e1cbc39c8cc117022d4c2f18659075a441465a820b11ba10dc9bd8c3c886f0f242e29457086e10ac59f4659973e426c64985bd16b2341410388dd0cc2196432e87ab1096442c0208bc7048a18a4032911904452e062e285471a7a2dce2c08b7e96c714a428e8d4a96bf00c42f985d50c0618045ac8529237a50f25acc5c70b9230f48d78d0489b711dc01885f3073e171c2e284db1a3e352c28e943d10f620f426e8b59075a441465a820b11ba) (ReplayFast.packedGroup 6 0x512c984545f87fa117ca29c5f71a3951460fb835f2766513e9498192a52b07dc1af9295276527a61af835113d1512e2f582c0a8331f1c3dc87c50f625062a24c66b089d254606784c8926b254449a835f1285352e03b807503e5284e3e387c5053a0a7c6a548218f8e1f1441091bb1425511601e853b23c550fe009801501b550f608b833d057950ae02783eea00f1c441e590070aad50863368272a8370aac9255419a2e608f2a0ac2c305f9504e2639390a54b075c952540f875a0e9c2a354018db2153207dc1d901f547768ee82fc904319b413842dd82ce1be409282dd1042064a9ffc6f705bd4b9e1af92e6a79b086c98153bb90d621d2303c6070c91486690c922ea76b051418d90a8a76707dc1af838ea74713d437a4a4b8bc6179c35849c7938e27141aa8a4a938f0d7c1a889c6a72f07a407e53918c82038207dc1e901f54e160eb8398a67f499c0ab5329847a095298ec7090f294c5e2478566a62342b441752f38c0e191a970c6070c894b4633186909d0f0f649084bc18d562f0273ece870a1639f2962c019004202e295dc6d926014ab60a3933ea4e717b492ac3ad0752158236cc3ad0de617b218bc317258a08a436c40a38612028a921c145063e42a2915ca7d0ade29da910c4eb227148462758560a4030db43cb51bd88f6382a88cc567223215828ddc07d04e5121e2cf81e10ad104fe063813f07961c542435175a15a15328b4c5b72421458604a89caa26f054417e48a391ba1fda431c13f0aa90df61be8862890f228c24351198296140a885c59d0b2e05e48b651058b462c6a803c1cf090d355e8038d569a97352c0f94d3b809234ec9d15101819e130c8e450d587b21ac2860c11703e53e767ce8dfb1be2117c6fa501ba0360ff47fa50bb88be244a84fc17f02ee140a81bc15105f540860d98b9e9b5f40dc72184612025070608b8d52833b06746df8daf07f236a20cec19d1fce1014804419d87fa1044810419b833607040ce508d8a6e4cea839d1af21f61612836c001076d3f9603d80b49d6f42b417e4dab80aa08e26d3d10100d5088e0238d1c8443180c11182210c51355e6de907f1b4d352e0f18d4b0b09354e19e82c29043214c4104d518f621efc3ab4b5f819e130c07e488f8fe22d7a418c831111e42aa6a5c3410102490a6a4c04727093426245805d1a1135062dc80b69a7b07a407a4d3ba2ca0192102c205073534d635784ce9a631ec43df874e9a3f08a464940a38e261cfa04fc0a30006027a68ec02d00ca44044844d1785aa4e42688c0cd03fa03f2686c1d703c603d2684c6b12182113a682c1130581340e0fe81b499fb122c86c4cf985a246ea679d413076d33be32a89ce841f00ec1074ced801e02823e0c5f30f81339e2f993ba90570e8c4154ce3a2a24c7215cc5eb0571273e2fb89ce981707e46054cdf8bea1bea66cc2d9276520ce2fa883299ab117c9da4ccb8fa24882660c1f9245531a62918c689853181c6144cb58062514a5afc5f316bd11fe168847e8eb30e0c3ac4cb3806250f2657c5f7279932b60639272994f07e492a4ca586fe435263ac27f18e9304e3ee839a829b05346094ca186c2481264dc24525c1324e0a2941499171a8ca0c4925873e2492491c39f12450a2e14592f2990b14f49944c7f819e44da2e2c5c521192e162f98b8498eb01bc32b825c98df104429283b898d317e420883b898bb16242284c5ba48609ba62bc03b036204f262ac05b0279314639392d09893181c30487ca988716d462142e58e260b92623c07900ea0a92621c4e91879310600f801701e606ac0594c3d82ea166a61dc1fb22c130d63df87b90dea466a1fbc3f7081a10047f243f79b560fdc6d34c3183c207640db44f9803a052c27c4c2d8cd6114a614c6630bd9308630783ee983f013c0f94c1da0e626bc2578b4c982f305c4de84b3135d305e25c84b516c9304e11782fa981f3cf46be80e51bc9302e1c590ef1231301e0fe80cb03e5300e93682c28b93172406781f297ff0ea430b90e497f3234c4594bf58b822e325f7c35106aa276a16ec2ab05b92fae33980850b6e11425e8d0f304a62f1e9a180e0904f0dc44134bc18d4e17b25dec7b90fe52ed606284b10d32121a5d7c0830b1e11425cfc7b10f721e525c4c7d30e9d2e063ed941a96bf0fec8ea4b53915e138a500d2ad2621240e373850491bf00dc40bc24d04291eee00083b88f674c5c271447f820a1b7c23f934c8e5f043c09e41ed85ae4e420efc1070a1e04aa05ec1ed03be480405e465d849a449a32cc7f9102d137608f80bc89b7141c37d4437835a419a1e6c801112107c6288845d27fd02f65fa80bd268607c405e81af0b8a16ec0f880bd0a861ecc3dd912d0f2d02f605e8bd083e302f43dd87b303e21e6c8968bd083e302f49a18bd0817b02f4a1081f1182607c45c080bd19261eec3d984db0f2a307ca248bef0cae082432e85ef07560f3426e8533086e303c1d286590bb708fc89344dd8a0e171c2e28bff0a9a0e7c492910510f61cbc5fc43cda8922fbc2f7944517fe00c41e685db0a460ee226dc0bd289207c45f78c93170217bc26e88df181e136ca228bff00620f3428585db0771136ea248bef0cae09fc2f7853f17fe00c423c84da91bf14d48ba44dd83e22e0405e944917de324c26e8c0f22ea14e45ff83cd1779210611f821489bb)) (q (ReplayFast.packedGroup 6 0x8ec36955539eb63ccc2338de6aaa31bbc37587caaa9f1c7c3e586ef0ad1553606882a4aa97034413a5549850a5512aa3d40d0c1650ac02a86d2aa8b094c10855438dca1b8c3e5554184a2467281ac1f90f9e40d41c9553f8ed20d32a34c96b28d146260639188aa7b1a7410d8918aa771a3c07055398e321c5c2f655378d1a17b2422c1f9108954d617d91990e42313275bc7271d6d54ce18f9062aa631c6ca97c3d9225607a4250552d8c7a505a422c84501d954ae1ec842caa5318dc87250d78e162e22652c7d30f29211e31187cd0186435c4238ca4aa4f1e9c35e552583fa340ca91c793036d54866358c81190e319428e9086a42b131490a551f8f7a4c9c0d781ad0f3554763838b88aa3714e48f155198e36159a035c4fb0b3d01a6035800100d1545e2fc88d90dbe4ff2a2dc47928b5545634d80c3230941fe83f8d7d1ea6104c78955139eae3d7428e8f1aa0ff41fc20d840f1ae551b61f5946d2a23184c3e5550f98921912a86c0e51bd9542e1678ed6aa1344cc0db550787fa3c6aa82d20d054e1abca36550383f252ea481c54f12061522a80c31b1f7153860fc8390a957086460554958f9a5252938c69d24e2538414d54a9908a03aa843d087295229441a88a58a9530d741a98aa8a10f29748438ab0a0ef41dca5594a8a9ff178ca1554c9a9923c547ae852f1cb953f62589322a9f73c547a485191cb953e601e83c0a9ef19bc22554f58b721e72a79c37124a553c63dc87ad0da153be3dc87ad025e1b42a76c63321c94c4698888929d6f0544628882f1b563adaa75c7ad0f6e1d3a7d1cfa31df953a63dc87ad0da9539e31890e4a9cb051417e54e3853249c4a70c86b109104be31a90e4825304bc0028128a9bf0c9438654dd831a06447274e2f875238baa6dcf171bd2118479a4c6f805631ba66cc5f519b120ce0178832a0371f3480d54d98d824b82908c71f242148f634e923c89f31c7c27c4c69805a31a28b4c76722d1488638f9220a06f1c9c81b4dab8c2e36aa67ec66b19f94bbe1b692ee9037041c40d5185897246128a5d48f2295528ea518b429843123c61054d78d82181a6fac47308b237d27dbcef31dc611e46eb4e2f8c1e17b2713ce2f1c4e11ac23984591c093ea67db8fa908d611cc6f84fa99bee11e47d44fb79f6e3eb42368dfa96b32d641db54d5a9221cd439c8f60a947528c59b5077a952409e29185251cc511fe7aa8e611ebe3b7423f8f629feb092441a88709fe719ac2254e279c4e116c2368ff29c4f384422a8e269c5338a481384611fe9129e83b8b6520ee129c5bb54d38b565346469887e9c3b117470e54cf8b4e2dfaa66c0830b2606028dfc5f9006614bc8df8704a99711c423b8f0ea993532473185291ca15326296852b1e35531e36180f8a98b07dc8f954b9a9720c1c1898ae8a9870d5457e46118c2208da510c53322f527065108355138147ce8f99492a98335bc77882451d2952fe69e90a8a97b183c24786b0a433080490c54bba3e6480aa5ccb1f06162b428f9d1f30d754dfe039937ea36746cc9fb54b7820e14648c854b587ba109aa59c02b26d952c63088238a95f3d8c2978e60a95b11aca2954ab9eae14bc72d54a99e363c4c2938e50a94f3c8c78983fd1af90fdea5383f6a937526ca53d4a7082e10246b954a79af21044787549ba9363cf2a52cd7d1ea6091475154a38ada2cf2a50d4a11af23d042098f0ea943528420584191ae552866c0840d1e2d527e9cb92a501fa1724a15529786aa4a5a838d0711651527635390d328dd3ae632a8eb8a93735f42068f12a933124c05d4da7921200b46d35051a0a2402480b850d20014146a4c850b0a464142a4cd05d0a2e4122756c049008e3ab2a4bc049008e3a6aa40c6f329012bae6ab8aeb20ff36042088f1695d7106c83f8d7294b711642358f0c9397272c4f58a5b06b62baa82aceb304fe3c1a52bc27b20aa3b0a4e5c9cb06c20d5452b49cb93960d4c4f0529782ce4a5a7d9cdfb08b63ecaa4ac6210d7941c68388b409d0b3a1428b8e7aa9271f441c946bb8fa21aea0f8cf511e263cc40f88f46a9233bb47a987331ead1e968f9920286731e9419c548f87520e9c215548d87520e9c213548b82361532a44c28d124d4c7e08886f4a1ab183c86a527382ce168498f486986ea436a42cd22124e50dee0f081e9010e423a172c66b0916112a0e4c37b0e260c1415587ab10b221a417281c9066d450e2d98794a067047c0ae4ff19c7a119c8194927a2863fc4493847b08ee3fcaa43c04b04494c7e98f8b10a52b05a494a548589562dda81ac9212069208e3dc87b105220a343cb40e79046039aa41c3d918a14aee35383d92575520608d8502a8ff1ee43d890c89d0f1efc7438bc0a8fb0f7402b53578cae452298ec01326ad43063dc87b12639121e3dc87bf090d354e3e387c50f7e0bf40f990c11aa551ee1ac8af0a8f30d6457550c18f8e1f1408990c0a8ef099c04354758fa20e3aa39c7cf071d51c630783f2a8df033c24e501b8f9e2c727e3c0cb00ad36767e3840f083636727e3cfc70822368a6d9c66d04ed0fde1fb901b1b6551b630783ea9a7b076469e546b8036004c117814900ad0ae60a682b8a72f07649cb54018dd25002a34d2e502b15196a32897095b70c3c56d514ba296183c215546592d615bc4ab546385260d2413b544b821e) (q (ReplayFast.packedGroup 6 0x10ee237847323c600e45f243c7993e10ec53486b70b8617041e3857b097e12f42378bf91a5e1054398851f097656bc2b9457b8b82338466e84150e621434a1b8572897f0f1ca02843b0d6e327c2e1929b0af634bc68791e71822146cad088b1115e22a448784bb097e336423980dd19922f840d988ad807201ec059457b993e15ec293850d23ce30322bdcc9f0e6210ec35b85f114da231c47785db0c5d12f669f8d33082a1434a9543c7993e10ec35b83c7082a170c25e84bb115a231c2bd44bd88761adc1e384152536327c3988a690be211bc23984bd19ae33945eb93510bce4f4c46388ef0c5e08fc468c037042912f621d847308de12f45108be4897b10ec237803923c614cc64443c7993e10ec5348ce1078e11bc2398d3f11a22f821e3cb51193e10ec5348ce1078e2f8425e8d3f11a314cc83444bd993e10ec5348ce100721adc2e18bd311a222a425d83f507850f1e5a88bbb193e10ec5348ce10d6e106425e929b115a343c01f88d517a634fc29983c697a73f14ad34b51993e10ec534944519c129a62f8840b08d656c4ac088a910fa24245dd4a618b8616fcad648a78a3e339225ec5c30832298221dd4050876326425e917b193e141c5348533114e29b446088af2b424d0c5ef4b3581ae0092534c507074e327c4538a6d118222bcad08a690a962f7cad9803d217a56fcad18b3507ba0f6c2f6876b21a2165c086808300492cd645590d90b2e16643db81e10ac929a664f8507114e29b446090b326a6230c48883a70c36129429d8b3517ca2f245ec934d14d22f4c22b86f3007e2f6c1e186670bda0f7c1ed88aa966b0e9c01c87ed085a56fc27884ef09d222ac1ee8bc12b0a0092455c5c30b822dc2453d34317c112f6a02843b0c36327c2e184a5007e45ec1e18507085a57044558a6d1a7e2eec2388b5101ca14ec25e8d2f2b6a229a455d5c1094a186c01f83c3085a45ec2838c9f115614ec5a88c889157230445795a1118a22ac2e1952b166a2ee2ae0d17b0a0e327c2998c8314da230445795a118f956ce85988af26a6568467a55af91562312ad1c6650cce165aa95cd3f1a6629b4a1bd58d2b414fe65dd85271745485660a85271a7d2d4664f85c30b8212942d0847114d20efc7e28b512a562d1a7e2c51f0a5a3042534c5c10a9629a47e28b5ca3f3199c2f64fc58b8616fc1ec84e9169529a62df85c114d12cd62388a6181ca12f24ffc47117d110eea028c9f0be231b421d89ff08da29824ffd40518da10ec64f89ff0a2e568445888c30af6351a4ffc5f113fe346c22a8a61ab02351a4ffc5f12b6610c469c85f11a9e568c2c485e72b56306c01994371a8d10ee64f843b14c211b4234829113fe31cc2528be5166a2f7c28b95a11162230c5368be0966b17c430d858917c2148ca1b8b35006614dc5e44a61993e17c4ad749ff852217c422a921513f700c45bd8889076d10ee64f843b08da11a422a8bcf13f617c44ff94371a1d27fe0199267180927ee2f885bd0756199c9ac90d90d2247e401380352b4a4c9c9fc89fb26a232224fdc5c11a6630342d9852f16f910ee30d8c9f0b8617042528a61087612f425d80dd0d661a4496886672b8602dcae08093228a27ec7e289feab8716fc8b48b60ab8317c490ad58117c110ee2f895810b8616fc45388a9107a21f41db8027000600c421d95c10d22343c5f091f9a3f201ec86c9215016957063338d0e80e7170c2df80730cc21102adfc5c30b7e17045c383d916e94fe634886a30faa1d9c3e5871f27f156f62f08690ab77003c04d55b99a86105c5e1557bab0655ecad34caba90232aaa02c41508322eea94dc5c308b2560c25d88a911292c9e859935319ed15ee39885c10af529b62e0940494d32c942748b2694c3170c2e08a6d14c24a6c53455b7850214c29e9c5c10e6215cc28385270a1a2ff49e98cdcab6711a429495812b660ecaadac8af2b4156ce43e88a91a8e56c62e1846b0d6e12eaa1bc5c10a461cc4a1b83b8ab5f560464155ad911642cc44b887b0876000c1db55818b82148c39883b3286f50dc2b94b7b8b8616fcac04b6b8a4614a469f4b358b8616fc2e08b3516d64a6c5bd55ab8a6e45daad4c53727a5569e2df85aaab4b145c1dc91632b41568e6a78be91a364d4469c55a18b7e170436e84deab3f102c2048d42ab3b33a420a8ce097f316fc2e086dd0a2656745fc84deab3b16fc28985aaab3714346705597ab2e566667084171759565e2068409177556562df85c10a2e1b74489916309bd564e2358d46ab2315d402488c121660f42ac7c5c10a1e15d4abf958d915e2302ac5d36f2afd56269a9857b2b0f231c446558580ea01ec3f955838b8616fc32a8438a75f00ac9d753538b8617049a9558180e210ea2d6c18d0b5955fe2df85c1020e1382abec43b2af720f446755798e3644e2abbc04907a155d614492f0887f195421f5573805201925b9c04716e555c601f8216aadf0844933956d84a60572ab5c5f50cfd49c60639270aad312c45605567a6ca2ca2ab2c7071781558e1c2871d0f95558634585ecaa2b1f44a8a53f3810a4fcaaafc0552abd4f4631885eca0df005c9e849c5a0de08f24c1c9c5130602644b949c5812a025c4e25161812e4582aafc61707dd55763918566aa971a94369954b0545556e2f0864aaab349b415f555787f235d2aaac01b01a2) (ReplayFast.packedGroup 6 0x17b422187f303b607a40699468889310e40b084eb0b8212941d384490ab613d41ec83dd16fa13c427783bd004a2f0422280d30fe513d61d385c109ea2df427884ef077a14cc5e092bd0942111459a455b889210e40b083f509d60f1c64f85c30b8212942ad841f18a62eec6978bd319ed314e2e084a5087205841e384eb0892327c2ad841f07ea170c62988b12b422ee4ac88cf498a717040b0844907ea230c2ba455b874e0fd42e08d43085a34dcac783d907ba0f6c60c8b7d21a2150401e92c70b3611149be44498892327c27584390ab60e9c0b083c7094a48549fc841f093651bc24e87bf18a607a489584390d461704a958b8aa7f3350c2938c18a42b141c4ac4c538b8226e41ec84f589ea4b82224cc9f09d610e42ad84a50892479c963455b8a0e478c01e8fc5242a1624224c4490a4e146c697444998221434606443982c254c42ad81612b32107c2e183c709d617045b88963089252745b683f5193e16fc868959309ea17b432793f919ee2eec687804907a2222c44b843900e6116462986691a8d4fe62e189630b822dc42758c9f078e05842ad8449293a2db428f95af27f2479c5df55af8b860f1c27581610b822dc44b1855b089252745b68c9f0a4e147cad78959242956be2e189630b822dc427583c702c2156c224949d2b32107c1fa906923ce2f246008c0508b62dec024889b07a156662e183c709d605842e08b7112c6156c224949d16da327c6a1851f0a4e35348f38c18ab27167c0f08563083e350c2868d36a93b0fd427483bd0d9e0f7c20f90d11a8634dc2cb958f0a823062224c55b0b86258c2e08b7102c20fd427583c708922db427483bd0d9e0f841ef841f21a2350c69b958f1832479c2cd808326fb05e401244498ab6170c4b185c116e2058427583c7193e12949be8d43085a14341f083df089234da9bec55b0a0e170c4b185c116e205842758c9f293a54c49be8448aa6317042e191a516e152760b0855b083e4d362e185c127ba2dc2224c4f709ea16242f68449004a00f498ccfc52429156e2e184eb193e4c645b6855b24234844291851f0a1a33942c48cdca423338428b85291a5e162469f455ba69a170c2758161094a10bc213860b0b822dc44b1921109ea17b42ac855b0b7a2d340ac81dd040252729a6c5c30b822dc4275921109ee4c649a6801522d204f2a4ec9b5123a12dc5bb534d8b82170c5b884eb242213dc4b18161094a109c1f0803b004948462e18c9f09d60584252842f084e182c2e08b7126322db44b190d10b3e07842b2871b24214c662e185c116e213a4956c5b30a8d4a4e91085ec95cb2b946a1521196f21be456046cf89d2484497f85630f6e1c8c0f0814f0bda11242cf41618b86058459986cf07ff4a4c1ff841717614a4e67b840117751b3e2e1816116661b3c1e3860b2b711b3e2e1816116664ab41f7416189d6129436783ad02c213d49498bc125c215641f285ed08861fcc0f780cf134e4c645a084b716514c662de891ca5c32f0424d84a1088607a4aae85ec914f229c670529382c21b3c27584e9077e565a0b0c5c1167a12940b046cf8b8212949498b3d02c329b45ae84b513724b8430586cf0fda0582970c3f1255b004c1e19596977b07840f48bbd0b3d4a4e27584a515324a4c3df87b909264c642b25293828e129454c83e5075213ac2b287b70e3e2e6c3f98c39888617b25cdc1e3092a167a275c5c30b7e170425284eb170e2dd454c95bf167e30e4ad98b9a987313ac5214b9b8b7e129427585c1170e170c5ba8a992b7e2cfc1f2896d0fe62e6c2b287af0e3e17b43338b6109661b545c74b9b8b7e17040a38b869533158c2b081e90f7e1282521c5bf0b822e1c3df9138871f4a4c1c746cf878e350c2048ce889d7170c2df8b750d9e2cfcad98a990b7e17045c38a430ab2170c5ba83e50d9e2cfc1d684a50fe62d8425984b5171e26ec27585ed0cce2e6cacc8c278fda03e25cdc4092b2513ae2df8b61167e17045c385bd09d61bbc5cd8b7f077e2e441d887d926992e6e2df85c1170e13ac5bf85bd0ae22e6c3ea955095cb148c6744a998b7e17045c38a430ab21b3c59f85c316ea0eb41e387b10d462f045c784eb09722dfc4dd8a990c0e4ab49704a998b7e1d3c6a185711721290e2df86cf167e170c5ba84a5148656bc2504a438b7e170cad98b748d9f16fc2e18b750b822e1c1d684a52b7e314497a8ae5153252745bf84ed1d0e126c25081e9019e01fc06b955d225626ec2288025047a1ebc5b084b70cce0ef45c786cf0c82290c10d8c2708d630e2a4ec5bf0b862dd425295bf0b822e1c64f8b612a622e3c25b89bb019e12843df949d01f6159aa98c5c30b7e2dd42e08b870d4654c45c886f9159156d63f995b3819e26ecad8c4b516c14f4e9e98cdd0a5e30329e9c51727a556be35188a8ab5b126c24e87bf2b4b07a42b455a3893612743dc81e30b3d56064dc952b896e2d72a02c7670b3d4f4e28d8bfca57b126c24e87b925794b1e2cb85990f724b1a91cc17f24714d365cc87caa537335c2348d14a2b3115422b8ce4890f121c24d50d18ed61dbc2f64bd3809256845ced36f07a12d462fc95a494db170c2e08b5d16e22cf425984b5171631fc4dc4a698b7a182c3098b9d0f9522a65b084b3171d15ee97086450c16128225fc7bf092615a225ec0cf22b112ee304871f0bd9))))) (q (q (q (ReplayFast.packedGroup 6 0x4344275859c881742cc1e743c788161ebc2439255094a10e421d84250f620f1c24a85ed08861fcc0678497982e47e224ac7d50815121e2e0896b0876109420587b1094a2d743ea8b8b096e12cc4dc8b3d019e485a21dc40b0b7e17042528b87087610e459f443b881616fc3ea88a8884b10ec2df84a508161ebc3d881610dce17045c3842507b22cfc2f38b61096a26ec06787f321a61ebc25280fb0ac910ee0b086e708161ec43d687af0b82129421d84870b3630f40f08495092e15949e98b7d141216a4699850f0a16305432d8ce4892f102c3d681610dce121c2cd81e10f5e17042b28b5c892b1c240b0448788161e0c0b0443b89362e6c3f94425ab4a1282205c161094a102c21286e70dc610ec2438bbd0ac9121e0b086e70b7a290c2ad443b82c21094373840b0b7a12942ad849315311096252840b084a121c2de843a890f0eb41d583a9090d10ee5e083c725c243442f684430fe607bc62987ca884b1094205843b02c216fc2de84a512da2dfc29a853f15320f641f28b3f15ca2f042f684950f6e1f0c38d950f0fc613acada44958aca07a40f587f30cde1f2a212c40b02c216fc2de84a5084a125424b83d907ca124c59f855b09d62a5a24bc40b02c2129424b86e71531125e25285bf084a25b4205843b16fe2f0425081e9092a058454c955d0a7213ac59a8b60892b16fc212896d0816058425284952b5a126c3738bc0892b10942df843b16fe102c91084250b7e25b45e084250b7e102c1ec8b3f094a56d2212c40b02c2129421292c7257a1b9c2ac8495184a1fca24ac6a71c5d109620581610b7a10940f78497092a550ca3444258ece16f40b0840b084a12942778443075617b2212c6e70b3607840f284bf2a85102e21d81610b7e16f42e084a5170e25ac5be84f50e121d9c5e092c9088617b421284a107b6184c5348b3d0f96102c9b18b98884b17044b5843b16fa058438485bf170e129427a876717824b2422185ed0b7a078c0f784950b3631245368539084927fe86885ed0886167227ac43b0b822df42df85b3170d112637286e7187910ee2df85c108922e1c27a872b0a0e05842de84a50ece10ec4ff85b70f1a2d745cb8b950fe6126c0f780cf1736550c8b68017276e478c7134b958b8216fc5c38b5d0b6e28240b0878d0a0e1d9c4b584a517821b9c563859f024a05e45ca933b0cb6389a5cbc5bf0b8211245c384a502c213d43958507087627fc2c78b5d0b6e28243c68767172e2e5432d92eb06922c045638359198611ac6684b978b7e17042248b87094a058427a872b0a0e10ec4ff85b7141204945634b9582c2306c239846b17924d2c5fe49ff8b7e17045c3876712d6141c2de8b9508862d744ff8a090b5233345cb930d16020d645634b978a0e4cf24ffc76702ea1714373938f0bda2f040dc81db03ba5444250443b8b7e17045c3876702c212943c8878f172a2d7459a91e5087627fc6a74b95a2161b9c96344f58892141c0b085bf0b7a17045c3896b17ea13d45048ac7024a2e5c3b395650e0e1e445fd910b271e110c5ca8bd497f71d9cab287070f221a1c88581e508862f560df87ca839b07343d182ff28a203945d14b978b82112427a8a09158e04945fa85bf170e141c0b085bd293a2e5c5fd938f194646ac85f810f0402419c4dc8bab01ca2f52651c5bf0b822e1c571908519460aac580877382fe1dcc1a450bf8e3a46ac0a286e9189a05fc91c90bf092e07ca192c325072d52761af8b190e0e537c1cb44f5889217042de81610a0e16fc5c3896b17ea07ec27a4b8d9a72146467544f582ea1d9cab291690b8a16dc221938f037e06e40db87cb0f1e547a224c44903d2033c27a8b8d0b7e26ec5c892ad2b622cfa956c71b22552e3627a844903d2141c0b085bf0e562e3459f925922552e3627a84490b7e56ca27ac449171a309495684a518a6126c221872309ea0582a37c9210e7551a61d584a525c14f4e69f846908e233848f28be0a55b2e342528449184a314c54c51f99652269c25b8b4098a71edc2ac8b9a984b07bc0f485bd094a1f2c61283a907ca434261ccc17165130962b4859109352e3622481e90f7e12642b34b35966a2e325e9c97f096e29125c6cce508d6353a59ac46908de33aa277c6ab07ca1282224c16108921efc2778a418dce44e2224c44902c216f425287f30942156c1ec83e514812b96acf959c9483141c1df8a410cee16fc2528b3f152f2d8425987e3171d29061d591f90a0e33ac6a385250a16306c8bb8d3889d70eac8fc444989d611222add5430dce156a224c4a509420f943f98443075605842de84f50bda11242adc6e303d6159227ac3ab0dce17b2275c161094a13ac37384ef8f7e49545e044eb8f7e2a642b284931779112686887cb0fe61c7c61c44398f621ebca9743c78bc60f94970416189d60f1c64f85c1094a058421c844909de141c572855b09ea0f642808a41171a1be45634a4187b2484424f86431b56190c2e08a97148246ac571821b1849156e64f84eb089213bc9088439094a568c2528c9f09d61124277921108724f4c0b085c107520f641ee83db21a22e6c2cf87f302fa05e43518025171600d407b958089df112421c816109d6170427784f507b24ab45be44f5894a0584224842689df11240b084a5084e0eb421c816109d6170425283d907ba0f6c5be84ef1782) (ReplayFast.packedGroup 6 0x3e2a3d9d17b0bba14cc29f85071f2a3e340088d948bbb139400a917b08e611ec7c287b31f3214e41e18d911f1e17747c447b388f6364423d84731f0a139400a802f09ea108c7b68f8e89cb45ec017847308ce11ec27285e10f6622dc29985391ef63e147cc8f8f1b123ddc7b84d89883a362485148b79ad63b543d984e50c9e45ec017847308ce11ec1d28107116e3dbc02484f51ee63e3c7bc85ef0c0214fc3398f951d8e1b74104806f22913dbe45b8d8d1edd22de3d984e50bc245ec283846708f63e1c2ee83c3002600447ba83ef09123dec29f8f7e8023041c1d2802f0092101400845dd820e0e94283802f07ea10747ba80490023154c45b85dd0baa0f54448881d10020044093808b00c53dd67b8853f1ee93e1e3d9917b0a0e1b746c684f507ea3b4445bc107005e01242a984e324d622da6c6c41d09e936260098d8789120fba6b5c4731da51ece2398d8b22f611ec2728d910a6614fc327850708ce36346c48d951b1e0e94083803f0ce617d436e83c3214635ac2118d870412364c2a986010f6513968bd847b09ca3e1c6c885331b193e1e272917b1f0e14cc76a4f8788f6119c23984e51f2245ec7bd8f89089e14e493a84891f1e3dc40178f7789ea00fc2118f6d9f2e21049b644e5a2f6141c239846708f6041c2728f7b1f0a1144227857f090212246c88f711f1e2e7602484050aa62e72272c10722f6141c23984670a7e13d41fa84e51b16108c20e8d951b1e36246c98d870dba113c30085530902496c27144e589ea0fd48bd853f020e141c017847308ce13947bb92b31f0d139627a83f522f614fc083850708e6119c23d8f6d00924a6c36e84e51ef23dcc228844f0c0215fc24083d326de0ffa272c1070aa61394271936f26693db627a841d22f6141c29f83f5020e00bc2338f6d1eea4ace228857f07fe22dc893881d100208fc9f1529b80923dfc7ca8451089e154c202857f09022e765ce84e0a4b7496c45852759efe31747cc526b903a2004093809500c53e467c28f7718ba3e027c1d0b327d53df624093ea9ee73e0c2118f9089cb0fd4211841d1f2e3df47b98c5d089e11440248f8b090215fc0838553173a139292dc3c5079d495637392478b12140a91cc71d2a6548862b6873ea42f0c8498951e583ea025492d51c586aa4812192c7db064936766ce8d56a2b314fc8bd50f780e2064423280a0a1b30e0c0ee81e507020a3ca918376996714a465950bf8b123212830c033278141262f38502a087178c3254ff986e20e62745c2ab1ec939f62e392749c6b0dc49354ccd896252ea19ac16706690dbe0ff836e9947153c62e854c838b1b74083934681df14fc8f140e981d207140774c538f9a21c4439891b11fe549c39f4c438a42147c7314c25818a53f260bc37126252f465e880f8840b1f741024bfb8be6104c8e248a1914232b23e2c7b90f8a1ec462490de97eb3c6c6f6846d1e892f56238846f1c212ef65de846d08f2410a5ded01308e63fe25cdc66708a12e6631f80e0972f18e42f645698f6e15a2454c46b11512e562fb85f30bf241825bbc57115992dc628585231c692cd687b847308d6382a572c5e10c8d2a5e2f2864694db17843224a698c16107c3254a43a3361b42466c02f0316028245dc6030c5122a61d7892908da11a472046cf8d9e3a2c804851920911b3e73e85250a1e400209fc69d027d1ab632b8684856353746e3818f1bb1089630182e3048618ac474909b01fe089400682b08b7b23f49a044f5807e0f0a277c20900de1f7a25fd2b3121112562a99334890f00d49cf4439820e146c1ffc6dd09c90f863ee86d0878f1c6c2b041cd919a22ea0bec3870d5a1f2a0b0c1fd015e06ea07bc3c702c2170c2e08b7107fe03dc1f083df02fa051c0e685650dc61c6c38641cd8b82170c1e38b7102c203dc1ff83df07c205f4373870d0b82170c1e38b7102c203dc0e681470c7a1d2c5bb90a9136a12dc5a6417d8b8616fc5ba896321a217045b884e912c605f42d9859a82fb05f49729132839b0f1c2e185bf16ea17045b884870e36491c2e183c701ee17045b884870e3616fc5ba8439094a44e427b81cd085e00f409e41cd8b860f1c5b685c10b860f1c5b88147087228140ac815d1582080c1008125162a07344da44878b82170c1e38b7102c2121c24a81e10e1a1b9c3718564892b0f1c2e185bf16ea258c2e08b7107fe03dc1ef90d1097e167c24a8015090e058494e844e897f0584243933c892b121c07b84a523c610ba243c3c70b8616fc5ba89630b822dc41ff80f707be43441f08161094a13a4217853f077a166c07dc17d26f903de2e183c71666565c1df83c70b862ccc2e08b710b7e2dd40b084a509d214fc60e87ed01f603dc96692e287ff170c1e3848707fe2cca243c3c70b8617045b88161090e1b9c3718560890f0f1c2e189630b822dc42df8b7502c2121c24a81472a321c3224ac3bd0d9d121e252842686df0dbc93544398b860f1c2df8b750b6e10e42e183c712c617045b885bf16ea121c3f6803923c6310c36783df21a1121e0b084390cb6170c1e385bf16ea10ee0ba843a887305841e385c30b7e2dd4224817512c617045b88439169a2cd4212878f03763f5c0fe918b26c910ee0fd81b6887305841e385c30b7e2dd422481750b860f1c4b185bf16ea2d3459a9159084a178486c929a884b)) (q (ReplayFast.packedGroup 6 0xea41c68c7f12c60f2c1d38f0b082235d21c6c3790bca255c1c68649074e0ea4575438da4b60de4a32895724aa25a44b7838d24b60de4a32832712ae25244b58dfd004200644ae84b31f5e1d840598f2f17020eaa3b0c8e5276a0eae7018954871b0c9c70a87bf0f6205742a1875286f3496c4b58dfd01121684710896f06f24b1c4b8856d12d20e34a478a97276a16e44a4894d12724b1418288270b66255494a896c871b37f4710925b12d625bc1bc89710ada3ed44b4437980420064935893b071a24cc059894106f217041d583ad036606947978325129a255438a87d103f20c1c1c9887110da2154471924b0eb60aa49f7834912da1d844a7438da4d624ec4a083790b825234a479243094a186c4a68b810e2a25543e883070d7a42d4482890d0eb6215443b924b29260e34154832f03ee0d3c4a78939034a0d227dac021003216e40594faf87520eb47d785531f6938867e18dfd0042006405985b91c413f0e1d383a9098e109a710c96924b625ac1d383a90ada38844b84fc19dc63b9c22f8ef29e5f06bc0d5914889cf1b842734e3383f645f40da4e1fa25245ba271d14f0aa60424370958d09c5386e93582149c2b0ea41d584c909a6382e06784a29c070c044a64dfd9c16496c4b585b912ba24e470187931bfa006410b894906be53cc4aa4e0b9c16496c4b54e0b92d2382c701895c9c270c9c0ae4e0b874e0eac1d6878d1f86384c797895d08c23c421bcc379256538263e886bc92831a6434d8963208e2502701c3a707520eb47058e151f82119c7018e089c170ea41d68e1f1c16118471985531c35380e2a98e029f830e9c1d483ab075a3f0270ac47908be385270fc3a707520eb480085531fcd38561d483ab075a38542a98e1e9c4318f42154e0b87520eac1d6902f0aa640626fece0b1bfa11847104fc3874e0ea4285850d0aa63fa2709c3a7075a2dc4704850d1c253f067f685531fc538861d383a9075a3f0c2a98fc09bff12dc8f24dfd87520eb46fe85531bfd382e1d483ab075a3f2c2a98fce903f207c437838a832f07dc0b4819683cf079c3e5494b8e3a0bda4a1c7551599139e084832d0566425c897419b8b8216fc27340e7833607d40734931900620f49d54805827215223fcd0310ff23fbc2338e0a8ff3117c4984061900a1fe4030493188f238823edc7db072d210632a845f0d0117ae127823a8bd315343c88548873b17a42f58023073a0e9c00c83a907560eb46be8f131e8e529c7918f31009200b4498929b047e21044a5821712860b0476b810905564d9c13c88cb0fbe44bc0388ebd050e3792420cd7d074e0ea4a53929b047e3c4c0168f23075a3d1c42085f90a2e4e7249ac4611bc921062f483a70752529c00c82171afa4a6c11f8f13005a3c8c01183ab1eae21049c690c72a02200449a813d110a3c042838543076a0a3ca444841a0d64a6a2f4c01910820ea41d3842b127619044ae85e9074e0eac7898f3126ae11847aa8de505221a429abc3a707563c4c22f8f309d933b241dc53478bee09fc34088f712114c4e3db87ad0ea54be63029486a5c31d44966c7b70f2d4b26177823aa58f25c43e6896e86e707fc1b98394a5674acc4aa52bd87560eb4a0152b3a4ea4a6e00c8214a5271f5c1b3938522dd49d63eb921ea4d7190ca4750578e16503a823c6af07520eac06c84a2a00b411c802851720ad496e1d483ad27b949561d685710ad625c4abc896a8fc303643f051ffa88e42b408b8686a3a7178c3188a42a2c31bbc27e5149863e47fa89bc1fb25f1428e10187dd06320e6a7e4c7870ef61f2a7ccc48927ed3e5623689a29f235544281436986d2471a7bfc17b28ed344e23b84611a25198e33186650f950e667bf83989eef1a947bb4f8fa2a217b433482a49f1b1dd43bd854e9f171e043c3854e9f1353cc194414b82963b427c3c7d30ead39d637385029ce71c1c2f64e719ce63e1c73885231ce93e1e29285271f91390e139826f0ce20d22707c6130e360fca5decbbd1c862ef47168bbd08d6383a7b8c6691ee13e162558b149f030ea41ef92929eff076c1534a3d895628f27bdc033076d3de606780c9089d33ce01885f30c0633ca7bbc7d50dad3dd63d787bf0dad206e287881a9ee70cb49e4825e9ee32d8c138807d054d3dbe35194709edb3d1479e85231e1d3b5606682a69da31c6c2b24ec786162a7a737c7d5239d39b60a28682844b1b7c16582249cd7474c0944a57869e295c8ab4e698e4e44da733cf631bda09fc7624e65840647fa6c8c0471b213656a0493348023143c0084d938402133a6c8c24100cd261e8b089869b1f14d492a4d8b8912557a6c4d3f323d211326b5c07f091a113245bc3cd271917762f1864489cb11e476784f509ca11cc23d85dd1f0a479c73245dd88460fd42ee84e508f622dc7368e6b1cd217bc6b58e6707aa45647374d6b89ca11ec5108e6a916f108c1fa85dd08f6196c8f38f991f2e3e3c2fa83d5288a3e221eac5530c021cc428686dd116e00341ea944311191ece2a094f88cbf12241e18013002a4de41f744e589ca177627a8d6b083a3b42272c4e5002a45ec283802f08e6119c2ee85330f6613d432f8ed50c0217d41d0806d020e1b7445b8f79010a363c763804904124d5a45bc6dd0bea154c39884e3115e243c37d465f8cbe3dcc0088d930846362a32fcf810cbe) (q (ReplayFast.packedGroup 6 0x315626e8c54980f13746034c4989ba31223acc4dd0eb1468e26e926c822b137408a4fdb89ba3f6a48ec4dd12393f9e26e8fe68f3f13743cf510989ba44227e7c4dd1f9d1fd626e87f49077137441d50c389ba430a0e8c4dd03a1016e26e805a8f9713743e541f389ba07ca4b8c37502ea16dc94c438f83ee0d541c791a2903f07dc1af881f12e145fe0fd917ea70341ec3a9537f89ba307c1f7537da7820ed297dd2fb16cd0f5620185f107a94de656b821b151924be072846d125d0ace37082b2a6e715b4563536f884e182c3234cf98bf233e29b3c5f923214d964008f8ea6c70a1c891535d8bc61c329acc253224d223e44792f8879b0f34963535784a2504226ed43b09ba50ca972c40525c94d260098238a61309fca2d45eb8c1a17aa973c60b07e54b962a992c726de4cb296ec60d0c9113768da84dca59f106c03386598cb2049a735c0331cd54b1e2a990aa887f039425f43ff887e003c1ff52c585a2545a960c5f300660eea830d061109d4af65b98b84a57701149b452b38bce1a42498c04912614a8631f941702ba499c38c87170f7e4104990529f863e1c7491c87570c1a08e40ae8fb9212143de3ea92a09ee736ac62849318aa6041c2ba88c1216622bc9b946618cc224c487b47038dbe17d432b8703121e232c07f8f72a537034c06b8ffea52b094c88f52898e62103c1d98ee5910221f447388eb1dc94a0e23d8f18a46f1a8c2609236a4e70254660526b8e361d4a92dc5b508a149563438452a49f1a149c088faa49713a42b152439f86056260fc053183d48fe04a90dc9fbb024c9134fd19fa2118c7ee5235810a19cc1395173a6b21144337879a817b45cc30680bca3cb035c01251d38156340a8e4c0a501563f0a4abc5b512ad46d61299106a35b14f4373874b0e190006000800d025520a641483d29b7f36fc804840d2079466e306860b230f015c012517d8a6e45c28a8c375037920c641892f8a2871b9c29c916c8c5f00b445b93348c5b18bc2e5862ca25f0a14ab84f8f8056019a0cbc60f2a2105b60b68196803300647c74e73803239ca886c0192a6d439600c91d2a1b300649674b9780322e5a212c019084927fe00c89fea1a3006486844bb803212ea521c019148503ee00c80faa18f0064a7750b580324a0a097c019025d425e00c9528a11f0064a73507b803254e2839c019247d41c600c9564a0af0064a76504780324f42820c0192ac140d600c929e86f700641bd503180324a22743c0191d0d40be00c946a978300645e04c35803230d2614c0191851406600c92c0a00f00649844ce38032338a800c019249d3ffe00c92e49ff300648a84fef803248d27f6c01923693fa600c919a9fcf00648c34fe3803241023cfc0190f3d3f3e00c910c837f00640df4fcb803243920a4c01902913f0e00c908e829f00640a74025803200922f6c0190bd9362602e8d891fe655327dac6dd275a4f1466f4faf8c46314a797c0310769079e0f281e69d1707e41c948058a3e2012704c69b1c1127ee9a190d89153129445447c58f8e1f122e3c46113f5156e2e3855a9ccb1d9c8a14c1d983a559a509c1f92a2920865098820996717e465943198632399273dc1f9292501ae0bc806a9c431c5ca8e465f883a197a604c0f7181131ee07b8c7a99b703dc66d4bb781ee2eda694c0f71a51349e07b8d26995303dc6544c4f81ee313a5eec0f717b934ae07b8d2a9a0f03dc6834d2181ee3482691c0f71a45386e00c91ac9c2b0d6493942dd860a0b72701c5e3280137f62b79006894f129c8384d4585fe5352410c66d10410ae639082b8999b1aac95d482b841220aa663c5a9299d2a5e06b947c92e307dc97340a38f9e028a4b7d1e920e525b677f85111ded25ae25b80970cfa451a4b4c8750715258e1a883011d15257607b8cc692af05d40fd92dc8d7b188c35e4955828e54624a7ced3065a3aea35dd53f06ed0eae18986230d7507360fc83aa82db07340b6494d803203e48e480cb2469252635794489283033c9a4493b835e24e603d922892671b0c36595428fd300cc3f4490d9cb6310c72e48e58066041c3f4c7e90771238ea7c8158914348a48e8487783d2076c9cc4863805a273a402c5230a1a3ffa3b0c51f0a3a142480142b1856241ea39ec1f703ea268238acddf1e1a11e479b46bb8fa235122b5c5f90771135e3ec935c832f1c540cb43cb8d36228435d43ad907a4dfa1d3c7b90f310e7637c830f20690e560169388871b1da41b5918c86fb1c4c184873c86cf1edc3cc419789ae218a011c2031c69008635186d080330e7492d81970ad600844b4838d1272008c00c92bd12da16941e54197929225ac4b8856d12d2065c4b589710e2217041c68021074e0eb42a386f71272519495e896d291e186c320896f258e25041b3895503ee0d7c187946f28e50d9e1018321218e0e544a6834f06ce0df44a7419792e20e3401083a7075a1d842a4811f127224ec95e92b312da0c440fb835f28e621d441281970b4e25723b0c96b0ada25a22f2c303279915ae010905689671f5c7fc43cb827a00841d383ad0753419473d850f1ffd0e361d4896b071a00642b58e1b12ad0e361c6896887530e341d4896a87571a6466643a992d215b44b8438d80420e9c1d6880486f3142473b402186f2255c92a89690b7237f4010801901660de44ab925b12d6) (ReplayFast.packedGroup 6 0x19407c8bc702ae35c40328efd081a03e41d680dd047e09e431a824f1d2e011ca568f070d8202e21d6c15700ca3bf406e86b3047e31fc77c8d7101f210041d68f051a76120a1d6c1571dfa100402480dd047e09e412791a70cf24e4c3f694731df63bdc1d68eb28cf33bf4200804901ba3c1ca5684838fda3bda032c15701ba1acc11f84c7098a13d477b80651e0a17cc1f783fb9df2557c74b86031ae200b4209804727510fbe06e823f07f634ec6b8406582ae131c27a84c501ba08fc13c8635049e1b2436286cd00ca4e541f740659dee3c1c2fb8d71005a3a5c0238207073e319477c93210c0a0ff446d806528a61f2c3fb86792166426c46e90ab25f21b6ca4743ad89060eb2a20cc5d1cf14c8674b8f071ae23bdc77d8ef9008e517a8ddd22f26f246ea5ccc0f926862e62872c63f26421a7c3ec90e5262a54da928d315282d1e263508e731a61055e8968156851700dc13c821682af0a2c13c9251247648bc68694c72b6a508c0ab82170636005ca20878888ab40b423684551bbd494614580dd0d6608fca0980f9098a13d4ae690cd245e032ca5f824d0682438c4109251082654a675a8ddb04fe3c62928d3a700d120862f985ef1e310d062fd86030c020fbc74d428b90424944145807904f20d0401b9528a4a3208413c8201245e34f40669250904344b410082791a7a2084ad995cd84f25514a5f44e59baa139476e55cb8e4a0be2609c20318255726392922cab8f18c43a28fcea5bf09e410846d3a5be1b4a830c52f20c1571685e815cab8715643e55581a72e0562a4fcc4921bd4c168ce9304a18700d40ae47718f9a1cfa1a6c34d0eda1dc27fdd385273215326dfc7bf0f621d4a6dbc60b2ab9301e8619580881336fc6038da9081236da603c411082e3fea05cd523254a4e5c6038037293e07f4a069585017156fe3db95bea4a34bc41a09251019207caae0d07b0e9d388e22a8e22ab7f19d439255b989ba0fca179c2f3234556d60ee81ef01e956ce3ea86d084df09bc00a8216a6234c448d755b189ba0fc206dc01f01b556be9c2870cab5b56946a5818085e70bcc1768254938b02f44e254418f26510260fcc1f124d553e3bf954eab4b03cc07881f2ab471c943e5559f809a08eaacec0d51ffe0562accc7d324d9565e35283870fb241ec3e555938a5639daac6ce770a5e4652a20c1db03c65102ac3c6652b031db42f655679cfa1c8c2f65465a8ca2c7aab2c5e704e938f62978e3c87bf0f7c30c5563885610bc26091aeaac307a40ed815e8ee31dc42f653a3a1a24e8aaacc03b02b1554608a916caa9f1e2c3e5478986ee1e248d1953e8e4b1c9439085ecaa9b03ec2ce55438cde1f2aa9ccb63085554de7398b888e931d0c3a487caaa6742e49ee4f719ee20a8aa98c6690bd954be267842c96c70f642674341868202045b1552b8efa1e243e54305959e0c145865529870e3f0c9bc5527825e1e6a2afc0530abd548e0ee81ef01f94ff63da87c70da104b69fe812c9a7700b42f98d3aaa3f1d8c2f6551da0f61d424bac099012e25d2112c7330be20892a8bc253085d340e6868d02aa2b017471355118faa415c3cb52c98c2a4b22a87d26702b953f68d7842aa9df50142dd54ed849e0842a73c7d30f2d52769a180f89a23078c0ed81b8988f00e43528c47293a02d468880b8a6cb149463787e9110a00349b254dfa3d2133a7becf7d00b952763f684c729394a8e6348731254621f215dc2bb0bd9537683d8fcea9ab1f5c1cc54cf8f024e12a5dc4a3099d3b9639885231dca31a2a4ec0390169523e17085510e5152369c285eca8e71b0497886691ee20204a395489808e180c9d45487949630a21d6c02d00ca1fdc22a83aca8fb02f411e54779a9602d2a39c6350d8e3f6c2f6546d821e0092a35c7d31f961e52a34cfc3103151961828ad0a8b703ec2cd5443a22a48aaa1dc087004950ce8688596a8531ebc3df86d496a7050408e41df820e077c2a98b53102950467808de51eae3d544198f46a81f1ef42ce5409a61a4e1aa00d5870ae54fbe46385729e430e841d28f2090074e2c2778802a347468c1604ff58cde114a2cac59503cd23867fa83928bbf42b4903942687ff17d432a83a30b021b7447085df112e22d41ff53e38aa6041c36e9371258d4f4e55e856f158d48ae9158a6682f705ec9e8c17700491c5e3a9871705814a8e475862c8abf157c95152fd8a720efa603cc0725f940b66ed8f0f08b63c3252dd02d14b63cdc22a8f18a79b13143f153c98d36525294fc385028a07ca354c31f0e3a1f4c9858f870ea618dc3218e731f9e1aa494f5379840203340f9533b867642b2610c7cb09ba30828eac489235d0146028804d03e5046e08d86f327bd448629b9428887f00b4236843ea12b17c484a4e8f8bf2475246cc52f11b244842b54e8998aa067c0f94e858a864cea73fc387070a4de46114e779d0a39fc74485291ced39fe28885131cfd3a167428e8ea78b02040f95185818a1a648c24c1f889e1134337859a943337a46ed84131ab1285e5128a17159a0c2450c44dd89ba307a0cbc4dd032d24ce26e8932a7831374aac466389ba198a7c8c4dd1f2144de26e91369f9313747e4417d89ba05f29cfc4dd2a9d300e26e8c02a73b1374a874d4b89ba352a9ccc4dd2aa14e1626e9542a5331374a3649c589ba2712936c4dd2ac5)))) (q (q (ReplayFast.packedGroup 6 0xaee0bb82ba94730ac44fe4a2983f6463ca3444c780664df2262cf551dae3d5c3818ebc80cb131483c91ab098a0e140328a39015e02b40a282010faa1a3c26380e129e21b440ac80f12b4a3a2467e810d1fce56b41c6836b1fed131e032868f040213140a2907915b628a42638633251638aa7fbce850f353f9e73285b30a7a165a736c4751e7d38ae83c8adb098a50a48ee414982920be251cc0650d1e28e2589d001251928e668684c5070a34f451c907915b64c54a7882fd1cda178c7f34457814640a471584611fed028e22b80a2947341e456d84c501f234f42638a29a60a192a50eca1d14520c3ca158a38945328a41888b12943b2874a158aaea0f32b6c03290c3098a05140328adb20f20ad4100922f2ab2401a83cd079218702b410a50798402051491780cb0192056401d9078a0071454ac99002a15342a46f591f71bc142a68548f0f08f23d0a854c47308da3c626d8cdb11dd13fc600d82389f4b3fc482e4e7f86d642b42f44adba76a1312182c30506022b6a73ecb67157e0c3c5884e23815a029c81a467f91ee19fa6fec4051f4936c6779846b1dc529de9cc8564898b019453b80a7098a08045cc42bb85760d2a6aec11703e5355e64b847917992fbe3ec875294ef34f426290a892833ba4771846d1bad238e4718941156e0d64577494197de0d7c55548e393de2fbc4f344c5928229dc3ea80650d1e2504a0990e5040248bc69e80c9019605647ff88e304a61312689c9f516862c2457b8cad8f9e0e3a262d3cd28261b44a2484c520fe528c3fc8b28988f36142088f1a984339fc5194be3a8f62b3253bc2530402019405680a70d1e1f54a9d94f127fa03c453b918d0f363f0c92185431d1129de1468064857709a415d834889f3179c338828b0f95053e0a78564898b03e426384c500ca03d4106900709f2290a4a0c065104e250453b832917a3423c3a5918c928347044a04a7780ca1a3c41387d50da253c4194869f0d4237d24a0c0652b6a03e4413832912821b14ae3494180ca1a3c4138789065122f634e8d5d08be358234ec47908c236c2040c08104ed160e3889220840b4654ac685831ced068e2a481151205031e6898be281474a5c8a08e2280cb0804063820500ca1a7445e861b034619044a09395276a29f452f8a6714e62954051891f117e48c48748a76917b1a7410080c700ca068c12a8941117a131c27a93952abe355c03288bd098e299a45ed12301f11a7606392a10345121609787ca827f1f547f68fcb1cf903367f487ca818f01940638bd1098a131caaf81a304a204fc066922f188e531a09fc065018e08645e884c5098e557c0d1825106361f541008c2314ce04fca7889c515d61fb4686413f80ca068c5e884c7094a131418d8327018e0864aaf825114ce1f541008c230d861a24a4e8a4914e6295409f8a772186355a1bed5670f95068e03281a2834b1f54a3e40c7818e019491d81a3a95a2842063c2ff295a01945e884c7034a284418d8a6714be131c26284a5234e01945248a5514a629f45398a6f0f9e1a7406389cd276621c443a88bd123621ac6fe923d195a29dc1e48a79028e068c1be86f9249629d20d1d24b28a5031e03291a714921314539869d018e29bc53e84c7094a30840d1861b0146247c4358485195a10c48b48a788347131c26287d52ae254949fe94f1262a1b4435081a315d5308691581471876514a0d2c3271421068e0fe81a318421e6c0d28d0caa4b4d0c9338d0d2a49557683d90d69cdb39b4100805126f208e2aaac7d50f3554de100814502b154b63528610a98f2bac53354ad847e0842a4ed22b28861edcab3548fa0f657043ba87caa913020c2265473867e300a7bac63d1eea54b2a2fc1f70725514e53a8a670ae229f2a15c30d06262b32a07ce210e16435c3db87191fda0fba9d4c7670f953f4e3dc879a9b4336847ec84191fa54e7e53a8a7d0ada29da9cad0e924554cfe10c8237017b308c05e4f73a1823fa2734cf731cd14c860298158a5f317c45e352979fee450470651d3a9ba192a4eac1e5281d274e0f0808702910d6e1ad89d486a70d4c1b089d2a3770d2c0bb91a3068d455e01293f700d5381600f93f6834750ac9bf81a301e9115e238845708d23812889cf751711430e0a390bd02b116965b08b550b4a280a82ac7cf252d3ece2d38b289a4b11dc2368d249d8f4e7caae85ec9c4b1c8c30c43df8e460f7a27dc4fb0d0d28961c181f291b7289446d4df59ce61e5a69dc03518a9014e029814707e531fe22c8e24978f0914a444b99a18640d252bcdf51f65285e77b84111ae11e263ec86d10d3e1e224e5ce692abe314246dca17159a0c4c76346798826360a241cf051ae2091474b406580ca4b7a200ca5720aa455a145c6090e5109c6aaa827080cb01949a1828a80cb03e413c912300c90fee2dc854e82af31ac5d38413191d019614586c9098e13d483f828b0d861b2c26381572226019413c8d0d07f6085c93391d322be272a1fdcd0d00ca055c889827924ce085c6818015139655d47ed80cd234e08b400c43ef8faa1e5a145c28b00ca09e469e8d0d2b6a295c1f79315123a46ea1f7c27904a64cfa1d6c27b1d8102e66f482811ebd01960328b9902ae019431f8f0501ba1acc11f84c7098a13d477b85f307f60fbc782406580ca02e4a4e9412817301940ab80f90906) (q (ReplayFast.packedGroup 6 0x19d4af291931b32156c35985071f7d5796ad495e527b957860ae840d2bc22f52af4d3b720cd13e6af4840d17aa543c14286350d921b14366932b09f217b49c28720abd310345ea950f050a0574af0c6350d921b1436687212bc2156a998c065263a4cc26d8ca5f14fa0c2452a47219f961e5a206cbd52ade1c846d88641182657a420655ed89ba07cc9bf80d30049519626e81f300fa0092574d46506020c3c574440d80ca1032af5c1fb01522e626d8cc1317aa19046d891230e4257a6a4d83049b63448c13c8291050e36c2820cfc300ad1c8683187210c124104a144cad8e4a418a596c8db18c12bce5828b2d13e232b45794b25960a2c8c4d18b2d164a0e7455c53d9a0ae46328a2c0b1015251a2182c30522894f1603e93c4a28b2b3455083091559261e0878c02928325048a2497587d60fb42f093d8928325d44c3440da27e10344a089a28ab7156c3864db19b6210347718d6f1de63ac40168657139d579e7f486d4abcb122426555cd8e325732905c48d03e518fe31f8bd49c7b11e49054dc99c7a3722aedcdc701ca395aaa8ce611c9209fc6e3440d9dc610346b754f7835e48a2206c40d1dd14dce3208bd49f7f3b8c7798dd71f7e3ac293dc25517a941ce3db9072a41700c493d4fbf8062195c93d49d391ee0eda17ac2f705ea1c940f4866713a537ee0f489d29bf3533c3ba81971fd936666cc8df908ee11e47df4df99bf611d46fc5187812e02644bc49c98ed20dda4c2c9c9012a26128b3d2f7250e53da61ed15f250e5222278c4f118793dbe26e8f6e947b28f451b515b8f26482a7d6d1670c513eae01d813c9bfb1c242f64df19a9602ca6cccfad1f5611ec6f84a779b6e17b425d8a769b2f26dc4dc856d137d2f56883815c946b36646fe8d96944f2f54588467f8bee19fc1dc4a1babb6289c50d830f14693f6e566937315850dee043837b230d28f651e897e9bff1f446ff4e2f8eaa357632d815c93fb460c7ed915a92ef27f404c809712ed27f64fe8093135915762ae95509483357416046bf828e0df435f87bf148238baaf1c03d18a957862a1853d24fe44e22afc55f0945577e03284ca97a72f4c51b55dd884252eaad8c60b2b61576ea158b0d06222ab2aecc20f02b9575e06b9212a27f44fc77455d58d6e18b2ae9cc490bd9574639282faab9f17dc23c8222ab9b1c6c1f855bf8f96065c39454859e323bdc1408ddaa7df00b403150658cda19c43fa500f9b56109a382c8810e624fba37fc7050b9e1bfa7c2c7411f9d1a0e29f83be8c2b20bc84485610ac618543414d9988220fe46cc4e1d8c161922706d1a32172043c2a54929896e2662454cbc109350ea65038b1706aa2bfa1bcd065075214841bc48318aa620c222bc9291152115a703c4b729092f567c289a088af2f5480784731c19028e05184571c3a381a663ccc7140d568e2548b6ca8f751ec3079308a8fb1e043ba947c9c3b11dc70e519583c24652ac9c0fb0b3d56363df95be94970b0c5258c02aad3393c78482d11d99400e72b82d91e8913162628f5504fa3af26aec1131ab90f7e1ef8fca9cef1a8430c4205840a39dc29690028e9f1c743a75567aa12112a923c5e70895317662e85e7248d556672f8f6105a23b6aa26c54d0a9e328c2c4944caa87420c3748a25822e044c51282beaa775424228534f9c9a3bd41688ecaa5074d3c72a5277a4ee376c9418f14a4ef49dc23a84771bd549de7ad84791bcd1c5693b8714aa4b19ac337910915c91d463e98750aa3b36fc97953a98fae4ea2a89ca4b2709542633595429feb5424a644c2d9fea30b493655098b1239e294bce531e560b6477c44ff8b1213fa7f5d297006600c46e34e079c0e11947f554c7959655a44cc548b8ef253aa763c10f29151afe35f8ec688b7531ca84845b1bd5542623984591bbd531e6f08f2d08ce3d0aa4ecd4525d9116e22d8f36a9231f4ca8e5029831640a2a47c7d30f31521e0ed84a2a8fb0e14ad15413803e45b29c0c7d3270149dea0992771bd551ee710910ca827117ca095453a892113c226876f0e9150563e68dfea827119c6ed53cd9e26379423c8f54a79316dc0de523184ca48c29d9d1e922b61f829cac5e10c914bd697a805ca70f26bc5a684b116c91dce9f98773270d4df625093798f7e1ee437a8bc0a6cb3c041408de4a68f178c323504b8a22412a51cd4c914714c16a8993051e2614a47a853098fa6523a982c5230a3e3c52621cc43121a149c7ae4d459a8a524477887311de94b165e084a0a5473fe415352979bb600bc728528f9e1e3b4c7a288d91cad48c611985eca4431c9483951f79b56185c4b751ed9e023d5c16c8e5aa3bb516440a51a79e363ce42308dec926b3cc449a8f12a32b07640da514188224d92772c4131dc9439620792a28d530e14354443f881a10fa497c40d125d41e6202938c9fbb0d847ee49c7828a5052381c2cf0e050e762b6839c8cc309ec33048e58a3223921e5c4a90795146e23c851a814712940514353938e0d741a9503d89724f22816c6c1290d236601988d8a05314bc9624ff780624c22701c5e71c053f9e143928e93f70e1c9bc476ba84627ea035c76b00d502f610c80bc897f00b425f451b8cae4d1a0e2c51b03890b761ac82dc9c571f348f64b3583f65422110c2450441115622a902d1e5a11846f04adb966a402471d846d2079) (ReplayFast.packedGroup 6 0x3f2c37a47f18b72454235fd0031df917262e491fb1e7d1726a658ddb08d237822d2c7f11935159600c849183c6076c0da43cb8a123c4211ac42f092210aa08cd4df085d03461518fe30b0a1efc3dc8e1b021e4c7a035c1191c060834126823f051e0c9c068921b245e486c2c29133251a4c9c346867700d610bc4f98a3920ee528c3ba87810d7d01ae8af868d09a6133ca72842b22c2443424494bd00d6533c2dd90771f290346701832702320834126823f051e1a3433b82ff023e05540a980d1046a56d49178d0d01f2172406480cb1ef2401c2649001022210ac2b2940507e616ec2f1870d0ec20f2a11ac68d0b4a10bc51c94a31396044409e897122ee32142f1871f0ace27c40d095ed18d631e411a8bcc93e306ec9828fa708aa2c8a4e5d1390f8615922d2c4d3099e53942158a97221a122424885a5026242d22d2c13d18aa488c0358c6b190216ec7ca851d190d03468f48c3905463f8c2c2842f0f72078c06880d522be2c4c8ab80a30b4a2bca08cce03049a08fc4e5828f1c0a046490c868d2aba44cc94693270a0e2c142178a3913e227e43c682b113e927e62a68bf52172303c55e89f9161a0d7cab44b059f161a3426994e52af210ac886854d297a4e6208cce03041a04cc08c8935a00e48ba08cce030d1a04e41268507047e0a3c08c87090f1a1e04abc853d085e27c422a8d25221643f494d92c48233380c4e5868d02a604e41268e050a0e08fc1478935085e27c422a81190b662ebc5cd941f01a607446358bcd08da31e208cc547074e42e48d0811893e327c45828ab906be38a208cc13908aa046469281d1299a01fc9fb4d2598d634945e64935826604e42838677094a134c26794e508564a6c54b910d09123ffc36d8f7f057a429c7808f57126a542c55f50a7a052469ca6d87310be2429c37d5029a3662c427cad26311c638a674b8d71261e3bda702c58503b607a4068959c9c07272c70191070d1a08541948013002e1f4cae0932722661e343ba87490d7e4e84343914b20e23fcc26495e09c07272c346955d0651303e3988e5f1e2e37a476d90291e09272e18d89ca9473303c6f28f131f2a3cf24e5c68d0e4a0e1488389cb21ae2e24710947b261208543c6877520e210ac628801522a238142648b29089e165c05149cba20e0a3c3468215002600540a29133162605648af81db0402380c4e58eb7147210bca5191f91e7928e6392838509a653948a5908b1f9251f49318a38939747a461c82a50b0a252421782e9183a272c59494a31c51380e883828f2266457c10a8013002a005c3468725070a3e2c7c687cb2be252c48b68e03138d57c661c8949085e578622a8b289b27065c1f94c39a3d2364c61c54dfabc210aa61cd1ef29bd18461e48bb4846b11b461c404d9b5608d4308804d094557be84290b90a9142d685a91609c0f479425149bd89622c52254ce07136a12a44de443f8bf210fa249c4930851479606991e4abc3198ca5e87caab63124ca0f55ab827245424f0c35113c105de8d0930702ee420aa66c13902224a6c0e894cd0fe555e66fe94e5a986134a8d9cd9923650e9e3d883a6a16f326c85b93eaa3e72b2c8f98a8286cf1ebc1b351b396ca2a4c6658a02a2db5394194510ba366507a712c3e51c49381627e916d1c0a442aa62c0bd2219482e5d7920aa87705649b9c1a9034207ca7fec6091f912016ad5858b2b8620126ffcffd151527ce4f98b0716722c8c5458dff134945861ee8491091250ea540c99715622a0456281f923e5412e9698ad30de24bda805c76722c110fe037843e87bf1ee41ef4ffd96722c1c4f9869b298920169cc91708ec320143b0900b0a523ff2805c7612096402a84fd5b1157d331e66385a4a09f07ec9b95011aaf220bc1944565828e1594802c7af2bc11bbe94394810ddd201680288052022142c82746ef868e0d14377909ea20b441458851f38d3647caaf2c6230d71168e2d285a30b52282a1e5cb1716aa2e0c54a8b7f07962db2a61c42f298610aaaf0c7b70f7e0df2ad8c5a31591530e1ed84cea7132b4c160814102b14dce0de915d18994cc694392da82330464a66527b812a03a287ec7090eea065c886502f8f6e1efc3e1837c944b28941604ffd8a263ff27dfc1970bd924a64948abe81472e6c2dd80a2925324a45654fad937e02545064d999622530c50149d393a61a0231fd1451c650086032802101c10d3693d863f0699344e01680472711008601084ca94ef130487e4a3589f229ba31ac0470c063eb22b7c255220d156e4c68095139913e64d7809314050d361a6927a881b3b7c79c8ec51e9e0b1c273434d869a05740fd932b027243a47dc9373225256c460983091b323bb21a6c40d0d8a543c1a6838502ba466408786cd180601945ea90630e4a09a436487b70cea083409e93732ac2132c2238489205e3ffa1a6cc13069a0c265748acd156e0c24551434d9dda44a4995855b09f2057408f840d17aa18d460986c926e61b1436680651f7e468c1a6812f0f960a2c371909d0b42132c2b78489146a344a2b7c40d0d924dcc0ae855b2a1e13e4ab08a77225a3e742b74fbf803a04cc1f88d99946a528a2b7cb2916ce15bc5ae4a778d924dcc362806505264cc426589390945156e27c815d081a2f54a8782792bc244b40a386c926e61b143668065265629dc2f3812f123a))) (q (ReplayFast.packedGroup 6 0xc84ab892690506045c8d08a4c85070a0c73c8e71217245bc1ad4aa5885e10ac267848f07b256fa00cc0d30422034cab8932720d6486c06995bd25663e2c7c6956f0032046208bc2c1057e045c8af4a4daad241dc843435b86a62a941ad8a4c850727645288997158a2ac44bb81f50fa20d841414a4f8126293a4b9c09712e52d8e9a18b6282db05b4564d09f158505b67ed8ac315562b24563816d154530e64c684b714f52d8e069926715012a7e6268ad3028a44da540d1952395046608c842f0856530c5b18728929f1ccc84a479f9c363fe4152463f929e3bf2214c21918461e7a0b8cf8310f5034e61c80d3222e3be2069cc3901a60a4414481fb0c7e43a401d813922f610a2069cc3906e61a340b8892905220a24940863f220e034cae4933894971ebc81741bb8b7256aa0b8cc3905124a0414883730cee06ec0fd89711c6644a48748170837730e4144928105220dcc71991072a02034c99c417182723ee40dd8fdb0b420c245408a9f23e607e44cc40d3826204dc0fd8c4d25a60ae41c2817103764a7c3c380d314952e4650685a7172130e661c9223182d498e21084a298733be461c8bd49f5b4dbc2174c399df244a461c93870cee0a44144915f11c63b848358e7d24c63eb45068b1f06be1cb29ced58706954e1e1448ef918722b340ae9263870a3514894824f1926466465687af0f7e497c4c34c399df20574ab09129051230e4931933922be4b4a931c677214d30e6144829118720a948f383a69c9b498c7264c3998721614127842e885330e48f480d1235e49e4214533986124ac2402c53710094cc68f3815ca63f00ec62a52b19dc23bd41678ecaa4c7498c73182d31e11498e16a82d71c9d39367708ef505b23932911d4f31df147ee059807700ea07428fbd1f71b4147e685e87f0a3ef105420b8da2a38715b45ae5029a436128a77cc06b06ce1a343e9912704a65702741c29d2425310e1228e46921b310c4868f570a5a3d4255acef909a50d9e1b384f3a24e01aa026d0890fc201321b3c28f09e601ac1b38253052240a2279c4f3049a0c6c1b3867705222ad490d9133264e0a243f8858522be133c2458e83214e238cab444f3851e13ca8d9cc79273913ce14884f306ce01ac1299029851245ec3f8913322be40a435f8f411e7a4ce47a25029a5da24a447190fd23d913ce14784d3052201ac252824d06ce19dc20e8ab5243644cc01f82890fe216141bd915f099e128c5e084f3214e4a5c8f6902911c61cb47278d7100223bfa586c49f1b562c32741d0b91d064f028c5cd631cbe101c729515d8922128a785c4a918f1374e6b48dd301ca3aea741c7870a952ad68bd806a9567486c1524a9f954a2ad454f816d1565383620e8e079c0e133a1b3c367220d227644e8de88cc306446f44367a36a0d9a273d29b09410f6e1ed83f2845708ac80c43db8e3e44e21b3c28f00d6511401e91e30786479c34683a702660c6c0a9824d05220a241b393b11c1a0af49988e83004a114454b84cf095235e477e8f3f1e5a378479d8ebb005219821b3c2791e160d9c20e83db221612a47a28efd1da63cb479d8ebb059e139a85bcd7d1ea63a8c85b8f229df31074a5d483190623cea37acef91d2e3bfc76692e51ae10d9e1b386f49e170e9c785510daa1a3d1287ecf050e623c22785c3670c321bd2392c72506513b5600b8e1da7be178c9f340e7812a039a6ffd1e5094136de1c182bc9a7b3c5c72f8f6119f23b6a681c78121f927ee79595071b0901ae03583ed1a0601ac1fa860b13f61912681d07f00d527ee03583f5064e38724e3cb0526bd0fb6a5383ed0822555a1f6cd73080a3c2a06cd50501aa03641f644bb89764452358cdb72a32191227ec2bd0de20d2a102c775293d01aea79806b138e08141ba80af236a340a102c291138e03e425295b5221a01ac33b82ff040a1934a6b92dd0e961d1476a8fc9260a46d427e8dfe840b271c07c8d0d1a7a56d4886868d00d6130c10287450c6e3f3c4fd86b0840b03e42618d0d1a7a56d432392f3268e18248c58fc9236a13f410293f72826442a102d1f5040913f62a78f8b1f1a527a102c4fd22ba1c34102515da4c62d52714c7750f024e725cdc1af264d271e88689c706ea01ac8da8291279206f43f891b50f1a41dc5aa8215158600545cd8e28a083470c90949c7938e0dac03591b5051244cc8af49f1a08200924e3c06b221a271c32694d70c92134c8fc874d0e8a31e46248fc90ece3cfc2d191b51f19271e035910d138e46d41478215002e1aa43a5872b057a238c4f849c7a32e191c9a383290c12271c8abc01704294436129806aa1f3168c79f406ba9e601aa86bc4fd1cf10f7e1ef837c9c5327cc71450b5802a0852853cacd1506276c5658abf282a2662801cfc71fdd3e56058924281b7424462a80db027920169cc88049eff4ac45c24e299bb23bdc2308efa810306ec8ae80809c0b47a49f987e09c070de4a7d8f470a223c4a035c28900d5349605480b103f640049214cc7aa261c32607caa7155a0d544eb4bf5a41a20bc9af406b852201aa2d1c5a3198d2c4e5588aed06b227b2392c72522d92c3624e849b01ae52c24fcd1f713f12c168f4955f1fc653fc2c24af380764dec0684a39849a43e2254c4a9270d27e67f185e312dd27cea0e82d9234d27c6ab48f091c9e46fc77b46f5a21a) (q (ReplayFast.packedGroup 6 0x490a03cc951051a254424391c112a201e403b801f002a0bf419086bb06ee420c85c833d0a99121e4a8848712a2080401b92429ab7163ca44495192a24862629cb1106be280a61ac7af0f6e49fc2a1879682e305c449149bd956e294c1b089da8d3f3c6475491fd1b050d6e032869f01f10d4e1a9835a85fb26f401c8217137a080417e8e22946b1ce470b42fd84020bf409d8133146a401c07e4a3585fa04cc09d8153146a107449a92670cba400a5b1c5f127e928d617e813b078526f617e8951826604ec49a45a794f2169c537433d87060cf480381d08c431884629469f92a203d227ec4fd27110bf610081590286050490d803f05f916c60c685b089af1ef43cb42fd842e3fbc07a41c19e323d8c76e88d91cc106064de80190faa399434f84d70db21e5c3ca853702aa04cc17e93b10302190418d93150da210aca1e91391edd06069d881550362404419482ed2a9e46d4174842b2296070400d84dd056e060217ec69f0faa006436c87950a6e0bf43208c350da10bf634f87d5137a00640a984d7065246d417e49bd8d3e008e011923b041d0bf617e91cf1cd11b6682b94f08d3f00644de8b6327221f542a680e10daa4294319869f201e1b6451a872496c718f4a054a3580321f744de80e10fc618cc1019321084d26f65b1854f0b7202dc00c87d51cca15342608d5b058a509c08d90b90e4e3144649956708421c5451a89bd146d356e00c84c11ab619041084d5b816e1f549fe93152ace1c5451a8aa5157d0bf698a956305f92d8e00c854f0a9a356c3ea8e650b72135c5b193b710461904362842106524c9c7fd8cd598a21412411c7d510461b425b1c54d00321f547328d5b09ae2d8c32086c508420ca49938ffb18a2455c2824b6389ae15341c690ad0faa399413c84c10d66141c1fa931527fa473cab38da5047e3fac38a8cd5157e09345b189f31a7a4c3c5b387311e353696194916d1d6e558a6c9c2451ec133567f58f311eaa33547894d5b803251fc1b893d907c1135e31e84d697ff195c71e4b639b0635dc66a8d7288d311a478c49bd9a0637a226bd31509ad25be6d48da508ce356a3a1cf0f12de3cf21abcc512a650c8e05b81ab28ed0bae321842e823308a496540198032545c7f1401986ae13cc00c811905d61e343ba87810f1e3f8c279864306461d0c383842b1f7e0e0ca90411982320c6c7f1411980321c2c38487750f020d5c27995bd25a22ffc27589bd24364c9caee8118937b0e1c385878d0eea1e043c783571fc613ccaf78c3904a226f200cc019064e3f8a00cc3571fc600641299538803313cc93383571fc60c6c279932716c600625ffc4f324cd2d8eade92b325a21ca4a954aa59b8e37b41688dd491530f6445449bd89e62a921efc9a1137a2c721abcfe3064e3f8c32084f30faa1a2491b842f08561b0c6c98bff24ce0d5c99383de86af085c00a93f7002e004c89192670faa0fcc2f186130eb20b0c76c870d264e2cd4a95835716c53b667c6890313aa065a5ffc42b0faa2ffc76c4d939fc6190421786c308561f5491b868909e61dec933821700264c9c1be8d929db310acab1936106f936de6db91a293e73aac72382d11d25278e72e8ed905a23d721abd56913e629bc1ab836313c53efe3318fbe9aa747acacf82a285d74acc38641c18f8e0bac0e08d5309ba1264a384fe389e60842552d2b315493f5ea1292529f1309147504d039ab209146e6496f8a4a395a279c28f02f9081635294b082fb1a3c1028387251213cc34687750f0205f438694cf0d5e45ec26781bf0dce44e42f1828912de109a279d1670e120a247f1417d9ce641ec0be42058d1a4a2410293d1251208142798d0329e61dd43c6828905221c34373913122523f5c2cd85a311c63c0a681c68d1bfa459c31d82548deb1e043ba868d2b9232b437494c489e72f54102c68f251201ac32d82051c2613ca102c20506364a24347806b0cb653cc3c6867705120a4432e917b02ee06f428387090a720afc9938d03214e1aac47186f48d574f2478042058d1e01aca7992890f021a347c4838528fa081435592eb0e1a478c39285e326914f46739907b0c6e3e1a11ec0bd04791aae346868f251237f468186ab2a5d4f2672d82cd1dad0aee00f82bb04ed4ea6319861708554e1e8bd9516a5134a2434780d2a7030d149eb93d0a6df07ec9215339826a10a294fc13108514a26944868f064a3be2944c68d2701488e9738426a43b06bcaf451f38d1a53727ebc1fb1fae057a03fc07f2589474e2b68a08a2e7190c3aa51678e121dd43c094c487ff118c1ff49318a1e24c242cca4b10b1253e121894ea26f01748b34c3d80ba30f23dcc28504211c0e3d687b889f709f4381417982f213ea712c6ab1c4913c62da84f0a20b0e049d4509fa9ae474a179c7af05e5421e07995aca05f07d490e4829874220a21ffc51307fd077e28781de9d1300d47444fdb80f645ca317c4030c5d1ee63dc94729beb1f4c6fa4f8ba20a2c5a7c1d4fd04a93dc631d85ec80af108402b4c39854e3dc40f1916e93bf024c4ed435386c60d4c1ab89de96c70ac4a6489d8887f3b8c6eb8eb11ade3bd421f8ee885f337ec17c45a78b4e27324c5c095131529362f885232511045e61c8a6e81a7034c9338116850744cc21591d12b71045e0698211003300645b180d3256619dc899815d20d6) (ReplayFast.packedGroup 6 0x510a1a9c38306a63192282c4d30f2e132c3518689231a499c3cc85b30a9a1414711c017042d157e0f4855e9317262c5354b9197222d9a710c7d50eea1a2436094cf2ba5384685c930d25b536ee96595469b0f01940c04d3b8d921a4262ad5df0991310e10c92ca98730c9c95046218c4239ea60fc7130df24f1a607c3870faa1f2c3ac8fcb045a552a096c6df020a04b25fdd223085d2e6670884111ac12e56210940c96e30af415f801f2ac92d1617b86e90bd92ce632b825e907f00c441f926496571e947044b219b7e47ca56ccad91c6d1d4e32686490c121f4c3e587750ea51ec63d88fd296170dc4a6a4ad995b246f48044af98d8a1fd4ad74ad988ee11d471d4aad8c1610846c3474d8e9a1b343264a51814e02ca520c6a321ed27de3e582ed278127ae1df89e184a6093c1a649c5893e1f8426080d88a0b4e641be850486870a241a1821093470a249344343851249a44d18289042e005c12686692a961a9412983870d9627141a182f30f95271612686a51871268e1298f7689632cac4d184b1164125be347806a92db0f942b345698fc2128c0f181db03d215a44e249519c4a43424a6c3e510b108de1778236832b07d404a8194926b52bc78c48279e3636142098f608cf319e478c48099bda11e478d478b8e622de2307c60f29311ca635b8bc68d3f116479943e98a66478a16ec71b1711080675b8e5083d700a40178d6282bf17d42f78f6081fb195c75c40cfa0ee2d52065c5590c261bac39440c98c9a4e54a6b907b1f9102b69a3870c814f01e405380af2245029e0538079026204dc49a40a780f208040ac921b239248ba03cc0c92a460fa403c80c903d501e6064820102be032c06480790402019407e8253272a0b7405380ad248604f462a8111021a033c7bc9405094e16ec87c40fd904e1a7c06484270196032410080fd220248944a6921b25ce0444808469f84a6032e06583e985ba01e49ea80c90402560216ec0c901f1032e06482010196057e9cb815e8197032c064820110ee03f20f5c079040203f44ac921a8197032403c820100ca4ed49208321064e03e407e92a50196486ca25813d02224e1c1e0806b29420224146828706b64e044048fa3167227dc5858ad915f22d140fb82dc8193032499381eb00f24f54ada41eb87d203240f5820102be15fe8da9326890f057c3a5935d21bd0fa60649327220e080406481eb02be4c9c9d88c8103de1f0c03c8327245e419c848934322f60444146815722720fa4a5187bd0f6a130c1f9935d0f2d0fa60ab81e5070210ac1ad8c6487b71ddc3fa40c981920804ab0815d00f234eca5f435ba2de0cf207ac19707e103c67109388819303d407880c921e50cf660789eb06be2782078c079040203d407880a7015a34ec92140f58192080443b80f48193080403c80c901e234ec8918201067905de2ee870c8193032410080f524ce486a064c32700f20804032922f06b6440468680cb24360fd48bd806b01920a4c02e8253041a10ac8038111280a16ec2d18927090e4d741ed870c81930fa4129806500d608041ad83f5245e486c0648d0d220247bc1938079041a24d40888687183e168c0bb8487847e03744a88f1487d3094c9da922f243601e41b592d304020194193878b23de34342dd8767138a15fc3c8806b06b60fd4065910104f208fc06e842b18ae065c080811107e6272c2a8864f12da0fa45ca8487006225bc4e7869e890f2e5406e8b711ab2121c03449d7808e36924b7c03108f241441dc887b110a22bc40084e100d236ea1f4ce6907d125b67ab93cd16ce2afc37c8b54917b22f44b74951972a369c6bf4457849a0a1c2c240a38b76028c22b48a38ed2539a415ce5f1886358a404cacd15762ab44eb8c0f154e25b482a44fd86be29421f1c8870d590bf67e5948e82ef1e1466340ab81b23812052c809024d01e603c81390402254405580a5248501e603c8177220d01e6a9b807882ef4ed403cc9510402388c05380ad1732490c8da807912a2430c711407992a2388c0538079040202b49218fff05fa01045cc850701ba08fc190828717f60f8c0bb88e287d33b3c78b8d731d323c4410580690c060e9437088a287c7037428382fd00f20fa41fa80651c4608044a880a7173201ac05692431ffe01048d8823f050e10ac1f18133129a401c8808fc304f2022471e92d3277a290427e832b250e1b6ca44882a9cd339a480a85f5202539a62f78ffa90573fbc4158e691b4a35f46c08d831aee117c52643e992a2388c056821512a2388c0538079040202b49218fff0266253403282fd173201ac7e18287049a0fa42a1853d02ee13247b78ed887d3254471180a700f2080405692431ffe3f0c5cc824d1f8e0a1c8da8fe302662534020900700ca0bf403582790112141c06e84c909120fa471e92d3277a290419586db1d693fee2f890169d6b3ad47f7c821172a3c5a75ac82b1b4a360c6bb845f165120ae7868f171d3220ac75a4e3d8e421ed471e4fe38402254471180a7173202b492182fd236a41fa415c603105527aea3c89ea97f73bdc6b88bfb1e093dbe3da92a69db300747e383e9210e1224a194eb79cbe104c6b14e699b0a2fec7b04e3d8f3a46842d9908691ef17d434288f7109d388e8918950942f285c780407992a20a34933807902b936969f78487805a4e6a19ec0ad014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc82583448ddb04c41c192ef210a0b046df85e30dda3f3a37ed0850e2d152e6a89308870f195c75f93b8846f05ec8af40418016010412e8295047108b689384bc82ff1edc3d780bd046d03663d782ed1b6d02ae1c386890d86303c80280d90d9647a496580ab138a4ecc116817f13fa3fb43c986eb0d0d151e2a390bd0a95084e36d821300ca13cc37e929500311bf6032821309e657622b0d0050ac1105e20b87988d8f4bec51383131479105e332951e84271a3c10943f795ea298c4d28a8b04b2374a109c4f5082e1b2436386fd1c421df484f87670f6e1d8c3bd860b2302083c10983f70a9e06f400a8a4101462c8a363c4170d8e198caad87452bb11bf6363883b189241ec3254417882e18f436d838507020ca41c083851659105e36486db1902105c61046db8c8213d44f04417974e105c63c463b870e36ec06c93990c290bee6fd958d05f517162978e8e89e3093c96e4251972a09448f4921289af107c27a44bd9e661932259c4111b21121e05384f288ab03943944343868655d221fc0a712750dce129821486df16249f942fd8a4a104473542898bde18a447a8a2e84770df407a41b98f5e1f748b641abaa76007c7c841719ebe360c0b88f28829f4a7438681bf0dce053a0b0c071195e23f493240d18856122421740af894a129c25e849681430dd405080d109e602bc0d591e71a1a05820d5c0a101a213cc057837509224a12050c375014206ac0dc934b0476056a0dcc1ab0fe245ea0d5c65b014105f63ce93731ed6135a050c37529ea45ea040d0b12b6501f61ba80a101021e7403e81ab035e04d60548f9480fb0dd409a80a1010201f4097c7d30c721c8203ec37500fa04d48ca8253103101f61ba80a101021e7409a829317d604bc0be807d0372035c80041b983d21e747ed81b903fb029c26741b9a3ce389c13c824f04a60bec07c84a903720fd414441b9a3ce17743228ad30c163d9c4f5417d86ea0284040879d035212cc8f3829317d63f6c86794f5025e05f405384d30bba389c322860b22320fdc592417d86ea0284040879d23ce0a4c5f590b1025e0fd408992850952133c13c82888227498c3f9408182fa0dd40dc908101421ec409a82930226190c12782a703fa4a7404041fd82fa06ea0dcc375026a02840be82930b6e4fcc10680ef026a044c32185b90e1a1e0c2db817d06ea18ec7e580a1025e09e4127825306e60a4c0dc81fd24922d7cada95128373190c38686e30c764a745a283f50e2a4cac3e581b90d5e3f4c25482888373095c0dc89ae8513389c6bc8f431e1e3cb487f8cee83732c445b2830925d22a4a0bec135015202c40fd82532069044e050813506ea05f43e986390e963f2c3cd8ed902fa02841ba813502261d2c149932b20c905f6097817d037605da0bec12f02fa16e40bb417d825e02a4058864506ea07ec0be91791ef206e20bec13902ed028609a812f06ea1a3405087810eea029c0be84d3092e46cc089c707172d028605380a081a30dbc1df40a1826a0834097837502fa125c26983c312de0a440508279051210fc77e82d51e8902860898375026a18e417e868d20f604bc0be84d3092e0f0c148872b172e1b6c63c8fc90fa646a413c8183049e0a24050858501a21242050d02d09023c3c74f8f451bc23aec2fc86fd006201bc48789152166202c05084552b620fdca2b8f1e82270a441ba817d078625bc097849709a61a3432294d90bba1824306860b05124a042438f670586044cae882be890f0fdc63c8ab91f92172209ac12f06ea449c68880af026a25bc0be8752826b344405480b1015e449c09783751fc613c40d781a70f622e6c572864d0c8e182c09a84870a7a17147d690d31c0d121e68884f1034e04bc0588fe30152121a09ac13501592e6e38584879f86121a278cd1101623f8c05484f10e9651a2278c375025e449c68880af01623f8c5cd80a915ca19349798647232e21a430591791f5a133c7bc8a97037200940ed84a321a61d9c27880ac97372e6c7b74fe386ea3444058879d035e02a49b74fdb8f5e4b327e9c4cf084238123a9c60709a6125c63c87529a230dd48838a8093d70fdc55c48698f061ddc9c295d286df1fb48fc423ba2f230ea0adc0b123c504be1ba87d50d1e21a482b879b0b7245ec09787d50d1e0dd443490570f3616e48c686330c8218f41b789eb0bda1ba410a88d10026465411d872502b6484c57c928a8477572c11d834c93d70dd44349057231a1f54347879b0b7218f494e48698d1e1f541ba88692a4e16e44f54869825e34441df88689a2323443f848699a22019443484cb25164102688c375069a2f44821870d10d21a3c1ba8065099653a41f74a41a232435a434c12f06ea34442dc83bf13c221a4468849090d30dd409786a31a2216e41df8a411fa61a3c3ea88690c96556c30584a317d6434c1494fd38d1e1f548478bd129ce2be40ad834c9a231a8c34787d510d20dd43cd91511f963f6c3058d11094504be097865b1f8d04be347837507de04bc8834fc793c2441a7bcc1e302de466a799d19d06993b660d79144810307ec0404eb9a11e53c275bd35d29192d6e2e085bf16b53ad664291770ec61e52734d4d10775042e08595a49c7b01c441f4e37a68223f4356494da08e53aa282c4d30f2e1b24a078689231a132c92b85050f8632041a9922b129a) (ReplayFast.packedGroup 6 0x3e3a4abcde91d82146c78b4181a22e112c4d283e10d46038498a8c13040601944e0913923a2255c29e818118a9270622589a507c21f748e782030d460e0403291d10076036a4d2cc1329e655124cbc11127b9255e01e853b23ad112e92b923b284901fe228807f08952546ad18b82846341f42f682310581245e0538ef8811b02343ef4397922e1f5c7eb8321072d245e1b887d7243e0842481cd8101ca3d0242fcb430f9e2c22281c02f076e221440e8503107d1f0e01788cd0316140e0078126822b4d442c485e71ad6140c62081148e3f09141ca44bf882617cc25f4717848e28d225fcd1d001612fa282d1092bb10f2e053801886b72784070435388ce40aa17bc95106f904fea6c8ffd0c89031e09f84f5018e16e409f93430faa1a3c109806505ee1b5c35194a1183a25046f042f7818e1e4c2dc877b0f1a04fc3ea80650a09031e34780c724ce456a063c7d50d1e084c11f9343027e1c7c42f86d700ca132c34482f71c4a031c9338352818f1c7c10987d5047e1a3c9a1813f10be019438b831b243e1d9c4ab8e110f32031c6fc926707da44cc4a0835b1bb10d4e7118902818f1f5436b806509961a3c3e1838318d60f2c1bb848906a6275453785a7018d0f2e34487d50d1e1d641e5861905ed217e03286b30d861a8ca5085c9183a3c3c6f08f4119e63a7a38fc24d0e2f1a3c38b92671f191c5e34487d504261c5c6fe80bd04a91c5e3ea87992846153a09fc7010faa48dc0328019042610bc215834d1f061b0c30b9361027d1c06347957089f723bc4738b62898b039497c44178e3e4e8a206cd2d17e10f2e1bb83812a550bde6fe8416857346bc17b429182b6499a0d2cecd1e120b2c770415ba20e0a3490b80a881af10341e58f12815313140d282b9220e02a48da828705220a340f7815302aa0c6c74484fb1a4a412c38b815b01ae013c21584cd015e3d0c7878f3d1e7e18fc28e847515f513ee15c95e8898b0ae490e43459d2e35c40238344857302a40f789c6815302a401a82b913f11036288851d1e8d0ae615c85450a860a1c148828d04f210347838eb31e0635c450b8ef70cae11d4431440d850e44a498380a911c50cc62088330868b35c47838ef7142e0cc62fb8394815300d40d380a920690ae6148828d145e00d41468287081a0ae41a28f091dc23b341658eb3034a022408f84c5027a044477f83310a2e144c88891e71e050cc6554899715622b144ec83310fa253840fc944e898b0a3478482911e0e17d4883823f0a0e3c2436f8ee105963c0439a8acd0e021d5448b927910be4f2c74b42b9881a441c143828d006a269415c84fb081a131415cc10f051a3c24883823f006a4b4c85682c30bc6179c15c80a900ee27ac6568d711e02093c87e8f050eaa2e4478191e71dca3bda4d2c10f006a2692206d107050e0a3401a840d021e27a44d2c72f0152412c4e089a493d31034883828705220a3401a8c3529ea4c74985823725a6418c1278d45159a27a45f189ee89f7067c054904b2672497c91044c5a20e0a1c14681ef006a20ec0eb81e11be10d168948344881b0a34148828709f609e45118507069630d4a7a879d127222b498584c5265e1032517c1af0f39288e148828d243a1e7227dcef50f3a479c45684fa93fb0b544a149f9a76e04f24f5d0d10b3e24ec2cd44fb9d623bcc7658ee31dd6145c27d49c782aa00d40a981391be1270601a80a925ee4a7c839434ba5620b1c16a8ede834b06944e0834b052227ac98a922d01c20a1c893834d253e4c748ec89c6834b27041a5829113d64c54916828729e207bc12a929f263a55848f581a4938f271c49c931d2ac247aca0c84a318a927ae36d80350429270614891b501c207bc01a815302aa352c914819f0272400409881f309ba45ec8f2842b09950d2e1a589c1220d0d2e1a5834d224e271636d8254869744a41468287052249e4a78834b28ce46324e0c03502a607bc0aa8287051a0c6c8258df0934b0ae4161483b869620ec3b68ad2925349fc3d88fce91eb07bc01a91fa8f8f029c05b41ef8f8e07ba456c111211907be4948c9d11ea07bc4568c6a91eb02249de93bf11ea317c6328c3f09f6270464b48f592523272456c52319011f1e04493bd051a23d20f7c0a703de24a43de87b5035e4d6a0f7c9a50f8e07bc4569229156a561478549a58f8e1ed44d293430da127061489266934b46d43e387b504261b548f08c2304320d32494d1071252094c9954929934a029c49449a587ea1d740ab4929a4ce441c11f82911846323c5d38c97008e17bc32d8c6b072a117c23a8c711276321a001c8e911e2232c3ff825f0006019a47ecc2307060e141c08c5f18ca0b8c4e08a2291eb4cdc0f28381035a1aea3aec54529f10abe20d85d50b9e091c9d242a1848a0a8464d416b8eba0abc0b541738706075c0f18173263d20ee1a2926f056e17b41188cac8e5300eca3385430e5e1ca497547f19c4238a2280c3570a011df63be83750fe12066893828513f210aa3f9c7f30a5614947a847f39cb6147472e47f18efa07ec8c78f9515011df670982108ea7029c49446ed9d9e39441688f1a81e307ec37680f102b10da6651871481e303c437683692add1d1601c8fe48e5303c4376874b02b903c60fd86ed229203c49774369828607ec69283688ddb1bb4390c327220d1bb67dc86ec8e2f)) (q (ReplayFast.packedGroup 6 0x63c0dc81070cb1070646882928373106c7c7419d808e106c3989573014b459451740418082094c8938f188083360c1b28253224e46d402080a5033a3d5420881c0833b094c1b2821111a2449c0ce807d0f2249dc501419d8e96094c10888d1224e0a4c0ce872522da0ca494e82690ce60bc461d8f070e2a36620cec74b04a646d4993821106e600544688293033a1a740dc91b8833b1ec493f916d22362c2c9499260814b02948da8253264e1f141088373002e2344893819d04f23d8c7aa8a4114c6104429292771e0e3cbc442881d101a1f0a0cec373002e029402082530f8a0d94108827900262344893852f0bf23d54754841111ca011c49785031e9a3d0c38a92770b1242e43798aad19a90296129809b91a237aa020c7c506ca0dcc009825311a2449c8da860d0bd64d5c90982e1008238ec5cc8def0a4a236408287e91c8a173c86f88510d4a0b347009549156501061b9801326ae009c129821104f20d943e2804101363e4c89389e111a22b6c0528293081209440ce88d881371044292809a8813094c468912715b21e4482e40a580820dcc00985eb04a6484c3e28365042209e40139127236a3a0c91885cd0812026e2e8806300160034052809a8ba31ff43fd882d100e56ec093440987ea06742048a3d0e9a18ea2e6c6cf295d0106129912704220dcc009802706ca1f144f0846d26ae18341cf827911a2023c4268f550a4a2a043f481270b9a174440a87df119601240208ec31e523d0c9aa87149503041476e49e184f221347aa852510f2221440e880d109f33b4093484d88223d52367c6e70d9d1f168da8e608d3b094c3a587c486cb46d473083730026094c46891271eaa0d94427884d1ac236a4168810519f241840ce8409155a1a72426c2d1020a2134416888118d23c62427c9e1109d1f163e28ae510d1213e12988d1109e3c1a4f0c253042223441a7872d031a3d8c3c88f5a86cb0d9476e91b504a64c9c1b98017042223444f08f6314c70daca2349e193c229047f0818b1c89290606c86e90f061ddc3e58fe9293d0d9612988d106ca213e0c58dea86cb3c1c76e8f551b060dcc009801704a63874aa48211004e2344893872d1482061417f81f501be025464c8f19192a3b0c754884f073e011c43d84ef0206048408381d51e9a21d4856838b06ca2aba520c5271e323aa420885f913ad28f61fa86490c16067251ad1051b3128be12290949447094c3254a1788ce2a42507c7311dad27e6293802b103527ae1268dcc93d3093484449e193c2063c0c58e4093c338040c68fde882f105c2f641f783ee4f0a4ecc7311d4d05be0b7859320923e9a262c419098906ae2c482e503552756109864700d656f24e9d4412991271e0238245005a104c5e3867d1a39269634d829a8d7b1f3435e4385870a1c9c48e45db8bb618aa2bcc5510af125b630084030c55198e05384d28bbf17b47e586630f35116632b8029139d10ce6f4847306a63d0432f8f2687a714cc8f18015002e31720d8c10f0e5e31340d8913723ca2a7a085c1af02163a121a9cf3508ce118c1a98e3f225a0d4c79a846308be403422c903f09ea107481190531b8245ec2838fd107a63a340158433209a14e482f85f505b2206c7cb83570bbd206e08286df27f510ce024917b0a0e13d41fa81070aa651643fb843287a7118c23389311c7d0d4e1a983d28baf16e42db948087a73cd422f8f1686a73cd422c83d306a64d2c510904523ce40e4740903b1b6a10e48968fd48873041c16c91b719b10f4e79a846712da4d2c1e9917b0a0e150429984f507ea10746b28db91b7a37146d681070aa651644878cd9225a368a1e9cf3508ce25b401c83d30a8207bc0d7810b02790f4e79a83d31cbd10d6053931c8297052c9f643d388ce25b43f6841d00720fa4015934b07a6407c80e90250872206c48a8cd9086910e616c8435a25a3f32219c5db1f1d0f4e9a5803907d21fb41fa91e30a0e3d2c024802b0746041c4d289c720b6274c85988af087210d421987df0bae0f4a4e9c90f19b244b47ec49c7820e00ac2a991dd025526960838049225a449c11f89a50aa63e3ca2c87f6934b416c16c8fd892db13d48bd8a2123ce0fd420e85071abe38c46e58e391c3200ac083855328b21fdc2ed938c92af1e0c05393b71cea4e842c5807903b6134c62a86a32b86128a03cc1471a9601e2472c41111c9042e086810b276d24c6053829090830284ab8435386a611cc63f435386a638b2259c5f7108107a601684b283b307640f448a1880a24c206cc7bf01b1157e3df855e8e071c8c4b646d58f7a1c0a066c21918461f5406646b1875e296a179c7bf05e519ae3358d088abb17dc4e94383870646ea03cc0791141112e10986b0882f178c20b41e983d215721f0c2d726cd0d067398ca485071c2c65241818dae084c36a41598602266a0a0c7d50041014e3518c54804748ec893844b134a0f84350820300460e04351828302b2014c0a081430302428c91d952d24ae1acc57589c712ae27543dc83e10d461acc8e08feb21c64334a4b806710420d049d349d5a3821ee487190cd048a340c13f8e9092af1acc4ea882b294a47043dc89570a1e141c292907727423c424abc9571ab235a45ff8d7292af255c1228d031d222ffc74c49d59c6a283a4e3cf5f1b063ab47548e611042091445d89c1a2ca) (q (ReplayFast.packedGroup 6 0x28a261dc3531b5d23663c288d8986b486c2504c238a0e45ea610ce7b27762ed2609c153179a0a4a607c1fb231e490a603c1f9295107ce70d82631f8607ca601d1cd23952ffe0fd90e8956b1a2455a44cd814e13325f8c61b048513de01284f728b519664d290ef0cb1186693f86190bbd27263ce89c90f292f8e0b3833682af49dc5f5871480f3055c03c41ab82ae06aa4abc15712ad042e0ab810a822b055c08a45df82ae177a34ec1570d390bde0ab82f68a97055c2a5492982ae24a23f8c1570fe104fe0ab813e979b055c9e24bc782ae3ada434c15710d108ee0ab823a974f055c710456182ae15824fbc15713ed03d60ab80f48ad3055c2b44af982ae2be25d2c157198d2e6e0ab95e29733055c98f4b9782ae50ea1edc15707b52e560ab8fbe8647055c191480582ae20125afc15726e5036e0ab80da968b055c905498782ae261a596c1572b5d2c960ab946483b3055c0ec4b2182ae56fa585c1571f092bd60ab952495b7055ca844ad982ae514a562c1572b8d068e0ab81a286fb055c1be4ab582ae4c22559c1572a9d0bce0ab82f28e93055c3a4405182ae0142558c15726fd13760ab84dc832f055c0cb493382ae24ca557c15727812aa60ab8fc8953f055c6014a9182ae4e62545c15727092a060ab929894c7055c8574a4182ae312248ec157123928f60ab910893c3055c7e747f582ae1fd20e8c15703a1016e0ab805a8f97055c3e541f382ae07ca229c049072905e600f929d0e1a05e422949ab82ae4f1413b498b9f0e0c9c1084975802a2e924a8d46702b9253e91c94ed063e1c747c349259e0e376423c8ef6922f3e747718dd71dce245c77842cf859a0b3c73149178be638f2282c1570a0923f63db8c0691cb129c0328c1c91b3055c3bc949e90a3005400f822a867351d45b242e790e221b442a886106720b9a41dc24f23ce10aa256c4b9095a26aa115c22b21b120ae8ef821321491216347931509091906032864109e64c52242c1570d1e1f5424286d0856b005c15a814883031a8c0c047e38faa1f8a40ac48912e91ff66ed818b1ded1f2626992c48907008c1944243847e1f2412188d11bd1090e3e48243047e20eca6084830ba23d7a241c8150906090c11f912722762144140892508f2221440e880d0f861ff240ac7c9048608fc893913b10a250947af94ad124a21fc44384790bee09e414286ad1d811f2611f87c90ffb441c41547c9848608fc893913b10a2248c43f88870826091446c87fd0f9237349a191c121ea43cc75484831d2209e416c8657237e188cab547c991b21ff4121823f224e44ec4288923110a203443d8413048a239424194251d5233e474988fd020e205499d90ad0f923a4247ec23f11fa0842472c4130be60b640c58e6a91b3090c11f9127227621444918885101a21ec2f982450422234468188d91d42041c47e848303162394a5248fd84f200b41cf828f050a3aa4748847909de01649c548d9848608fc4688d03042209e410a8017224e44ec4288923110a203440e84130be609142818ea50f1a1e446c784830e2a1f0a281c477031a140a428c43d10561494a52483b848e090475348159f123d2a121c23f224e35cc883882b048614946be42439b0208fc6b38243298220542e88d82902b360411f8215006e340c1088279220e20ac8938d730be611e4492887f110e205424182850d5a35a240ac23f224e35cc4928885101a207423c821104f21f0a403c281221d1ff66c28d931d55099e0128267042d1ef64b792668f6b4d7c41791ae82f7441c933803b210a1ca40bd801b029a08bc910868d24fd05ee3748c4d220e499c01d817b10750d2e818822f06951db60878e848ed7413c397471f8e62398a15dc5ed04ee1db415d46cf806e0dcc0ae45eb849e465a2bfc0a7092d11b62458c548193055c364813f019201ac3c6863916411036053894087031a3c040434b84d2099c91042c592ee262c4e642a180764b4c087813d03f64b6493342258c060a820d2c34b034907be4a88b5483db3d047748f4503da395a0f2c2792bb1052e16090b9003a052c8a541dd8d4a34d2029c05309a506d62a986ce82af055c8bd81dd0f7a1ed40da876b0f2a055c2a09326836b07740ab81b518c2449cab8857f0f7a1ed41c085eb122e1e5a0eec15703ba151499341dda2f6055a0dac2ff2655055e40a87fd184607bc63082430c3631ac10c81dd03ca02240ab8255174e089495e8c9d100e4dd488381b511f90896635803103de31843fe85f3184608944a78c5f11e20b149d88883081a0ee20f7c1ef0e3e11b463581dd03ca448c5e68d57012e0254933876b036a2732236cba7014e1c7c3fe8c2318d600b430d815703de17cc5e386b322462f346ab846d0032134c63c41ef83de25bc6358d570e3f308c3fe8c6b0be6186c0ab8ba7008e1c7a40ac1ef1799201e635912d0ed6355a3fed327191e46d499547c58be64aba0f7c1ef264d1d3632b855c8d9f4dc499946598fa2517a31dc733048e4f922f5c0c701011746893896f042109468bd91590cba010429c85450a0e3d54893823f2ae239846c18f5f1d523d6c1288f4d008e0d3c896810706ca0634396449da3ca12722e6cdeb01ca3d0a204c53926790d9601592ce84a309447af40a5808e06e439880a485e3106c7aa42519b0639847838ea91eb63d547a6802b008e) (ReplayFast.packedGroup 6 0x12ee2e088b5118e56842b987311a6d112e67883d319f504a664f83f50b8617042258421025233845d68cd300920f44446888b118e225c9f08cd703a6141c293850d0a3e48445fe8cdd19ca44848bb85e70975074e2e085748253112c2108c9f0bea0fd42df8031025211e434485c7110223540e98cf719e2148cad3862719f5074e1fa80310d1221ec859847903a609e42e185c1079e174c4e7444b993e17d40e9827907ea170c2df85c1089633a40188129027e11e434485c719fe21ec43f8d192166221c1e785d312563534313c58916c1112e1fa8c9f18da00c409f868908822c9c43d41d38c4e0fd40398c9f03a6351c675841d084634046aa93530be21cc485988e912da08fc88f41d38c4e0fd464f85c30b82112c3608c6d084633fc5e1804907a2223444588b5118e225c9f08d190d86485421195a11a6e0f4c0e9847b1a991b0e6a185c127f215d2360c41d084233a2225c6270896107463646338912484492395a88897327c3138c830e620fd42e185c10c66334c2258573118220f445793e12b4233c467a83d303a611ec67d444b8896327a319cc830e620fd42e095888c4f04a41fa8c9f0bf2171c03985bf0c4e148c5b58d471a1e162423c8b608c4f04fc094803107ea01cc64f856b10f642cc0e984791a0211762b48bc483a717040e984c3098225ac5ae84e916a9074e2e185bf0b822d245a584e9168d04fe09483f5193e17e42e3803100e6170c2df842108ba15ac0e988811aaa346446a84792b4e122409f8d4c88bb01cc64f85c30b7e148c5b58d471a1e162423c84891695074e64f85f90b8e00c403985c30b7e15ac37f88811a8e343c46a84792b4e122469f813f8b122d2a094c3f5193e00c45a880731a721a2443d90b3019233d42108d37088234ba064c569177101ce9a18bcf193e03240948073027e4d0c0e9845d0cce1a442d6c5c300ca29cc2608b4d012e26d222ecc9f00e604fc2fc812907ea171c63941d397ba17e41fa85c71a0e199c0188b511a42074c6948d230883148c37f41d38d2218cc3ea8fed0d822a42039cc7b02520fd40649343193e170c20e842300e6074c33390cb0d9613046488c832b821e2a039c423083a0fd42e185bf0b8201cc67b8bd919fe01c4398844b0ae62304461883d122211042ec8b628897141c2938959180101ce2e185c100e64d4c0ecc3d100922f0a039c88d111642cc463889711d201cc6418c910c0217c42e087310ae6189c28385270d6625649348bec83a7170468c8cf11a1e1cc49a9888d118e15cc283852712b2301209fc12907ea03242e185c119b604fc2108bad19a601241e8888b112e336c3649269219631140398cd6827f33849a18bd719b6327c67487310252032409f80190eaa29f44df809716cd04fe09485c3098622ac16e8b78825304fc27a9343193e04a463685f916d6317c5f08be508ba31242df94d28253032464f934309ea04fc3bd812918c21e1c38286c3155229942d68bd717fa338444a81d30a0e143466e8a9122fa0764391844b2a6233a444d8c44912b3384334c4051759074e05389410b72074a2d6ca650bf216b45f0852307f222540398bcb0cd2310244ac5c30b82225441e83c510f629b63dd83d08ef72f7466d877b1a4529966698cf717b21dee2fc852318bd1c1627a8c6d01921e1c3618c9f268613d4094813f0ef620142d68be10e0a2f7a3bdcbfd0b5a2f22361c6c325a11c1664f85232686568445a8881189116b62fc8c5f0a46320a09fc4f518c203249a18c9f0b822f6c6838cd700621e8c68a8d0f0a461bfc68c86c9027e1e4c96892690ef61e1c5d98a3d198a312c935841104f62992094c4f518c203249a18c9f02522f3c01785ad19ae14bc68786ff8b821c122d6cc9f2686032463084f5179e04a42f88c6518d915de2df84650b5904a663385c118d604a45ed8be70d9234ec9348a6d17961cac0398be11132231c2bb412998d61bfc66b8d190d9234ec968866514da1e8c51e872b1a1e345465d879305ae04a46624c6b8a5e149c67046ff8dfe17e462f46ff80e233a436485c30b7e34ec968864f0cca29b4220872b147a226465b88e705ae1bfa633cbdd1a0e336c2fc8c658a5e317a630cc6118f51e8e2df8cb308ee1e8a630c667019234ec64f86911922320c36587312b822d0c20d8ba898bf11845bd8889196931762fc856b226a21f42ea9092989b11dc69f83f919f531266348ba098832f642df85c117c20fe459f8b37167a185e52592fe8647103c69f42f786fa0bdc2c690d10b16185c1914b8fab363372064d343193e029c2798bcf19060a3c63385bf019232240c8851f0b5e23544408cb314f313d463640c998f6170427a8c6d0062148c0648c910e0b103c382856a825317040c58577241204a23d1c52929a5074e2df916916fd071e07b87a90b7e071c0e987a322d22e3c8a389ba8fcf55fc08387e691374d4c44d807294e7170c03284c109e629ca4b5c7a90b7e071c0e987a316c229e44dd896b171d2ebe45a957e84b74f8412d84b28f3300c4344c5f727b515a62e185c100920ff41e8455f88be560a246c4c309e50c8e98085688477310434480650d461f2c26081bf0f961e648d483230476499c8ca423b8f960c8c11d848d175e2d7c946423b842e004c01d823b22b90c8e86980370abe0c8a620c77b2686499c0de4c3f8162)))) (q (q (ReplayFast.packedGroup 6 0x16be2d783bb19ee171eac78cf487770eec1f5888d175e34ba2d7c5bf180230541dd888d11aa16ba28bc78f005d119629083ea82032f3c2b9802f22b22f3c8bd841d005e170c2df85c10a0e14e428b8ba3182a30346088c0108ca2e745fb8101288e0d5c9868b868ae700bc2df85c10d060efc1e192fd0a0e005c4fa8517174630546068c1108ca2fdc374944705824c344178b3a88cb170c2df8109279e2e744598c01112e197c602846516f5145e0c68d3f2b1e34ca25dc439179e336c60484bb0a2e349c0c689f5179e349c0c685c30b82280c5028a0908ca11ec6838d2b0cce292c95f4517805e14fc60480ef077e005c691958f1a421b9c1e991431a0e22a401785c3169a1e342338d2a8977348c6048bcf005e16fc25d8d272b1e34841e9878d1a0e34ac8b4846716c112ee2d08b3488830eec5d6443998da196c017440ba6a60eec5e142af8b96102c460419b8dc204240cd41d9881e17cc1dc412d8be6103ca1c83b880e719943fa402f805e2f3c0968c23025a45ec641812d03b214cc21c8517025a00e463d852d193e12ec46189110e62106c46388ef145e11040398d011856337c40b82af1971145e64f812d03b214cc21c8441176204b40ec853318f601cc32f8bbf1766171c5e2443998f604b48f080731aaa350c6a685c71a32197c67f83eb17850766498812d18f647840398c9f0a2e07646aa8c191a8634dc21c912d199d07660968c7b193e16fc2e081d91a5e1b746ca852d19ed07660968c7b23c2327c20d81d90a5b10743f645179772327cad088af121e327c4988073178a2e8c66c912d175512ee2e085728777170c2e09576825b327c09683bb114e0eec0968b6b193d0eee29680a7025a17ec0168517052204b42fd852d005a327c1dd84bb00e6327c3138d3e877701cc64f8c150776306a2fdc0a7025a00bc03985bf17ae33ac67285c719ae01ec2fd88cf0c6517ee0178bd700e633ac0968ce50b8e335c03d80a70b7e17ec319c5af030600dc05945fb805e2f5c05388d7122a0a4464f90b318f601cc675812d19ca171c66b852d0b862ff42fd8cd30912153c5b645fb8b86170402493eb07a20f5c67483f50bf617544968cdf05ae1cac5118cb68a5b14b45d645c788c655ea296c12d193e2dac0968bbf00e6327c296803307762f12296c0a70b8e14b2313c3bb1a8d171e1488ba28a5b00bc5d043bb8bf20eea28bcc9f0bf200bc0398be917ca0eee23a8e692b4d04b60968c6c827f2e8c60d8c050ad2117c530412d827e31ec64f812d177600b41dd8c110a5a145c5a885c51a5e21ec2c490b321e215a42448cf68a2f0fd41fe85b119ed0eee5dd802d00e6351c63d8c9f0c4e0fd41fe841319ee350c30588ad1a5e145c1dd8d0f1276122407985c68c4f327c5a888ad1a5d176e01680331745171e6ad8ab08b63122462a412d993e2ea4291812c8b0f170c2e083f90aea230446390b3110229b2296c073193e351c6088d0f006614bc1dd413f805e04fc5eb44bb8a5e04b62e0812c8777157c44490ba827f00bc5f0802f193e17042918ba1025b31a420894388253029ca7b402f8252327c0398d2b027e34841dd8d270f46336c0179445181100be3d18cdb08f614b42d888d511f24eb4627802f05b255c4142895c805f14b42258d0708f616c446a88f9275a313c042867311ae24540c6802f0bea24b409685d9195224ac4038279280e25721ddc129193e01cc6958d230bea12ec66d803108f2148c1dd8881118e148c2e0857508222eda25dc13f1a42170c2e083d30a66341c32a846727c2226441e88c711e60efc1fa880712ba117460485270ae911760888c56827f04fc66d845d1a4e348c25d8541181213d41fa958e897704fc66d8d230a1a568445888c30b820efc1fa857488bb11ec5fc413f8062171a094cc9f027e04a401884792b2a31f464f813f08ba04a401885f508f20eec44088d50976231c2df85870c4e170469f8bbf082215d22c3c5f518be31ca2b9c731083615ca2bbc4ff16a913a62e188ab09d22db2094c12914f113fe2df85c116ba13a45b0445d8252327c283845d09fe2dac98c94f919c913fe283813f0252327c2bb85870bb61ecc088868919ae56a431984ff0dd64452344c5070b86195423393e1107a23cc62b88071985176e28385870bb6149c1df8bfc8bb70efc67045878a0e148c2978c110222176c23c83af0bea170c2df8b612422161c68745db8502315c66445778aee2e3c01885231a5e171e23c95948aef141c1df456b8b822d72294c46708f2335a22ecc9f0252147c29485071f8a53e4670444b80e2170c2df84652afa15da220c5c108061cc4a00935287d7170c2e084052b2104fe039813f19d604a427a413f825201cc64f85f90062351c291844118be355468d83eb1a0204fc5e28d3908222d421f5cc9f0a4617041fc94390ad504fe2e185bf0c1612245e283eb08222cc42748b2e825301cc094844b19d600c409f8d011a8e0fd40398c9f0a4615ac43d90b308b9112e1fa8073193e10742118d011aaa351c9a986010be21cc485988e90bb504a61fa8c9f0b861704094841d0846320c61181d90b8e1cc42b988c1118a42cc41e88d326a64f8425d844a8b8f170c2e08cff178601241e8888d118e511436144bb88f6569a0ecc5c30b8212ec44685c703b233fa2e3c5c10e624d4c2b9943719e9) (q (ReplayFast.packedGroup 6 0x2640db8065073626e42ad84c105ee07844d341b7979e023c04a80f708f2075c0a880fb18f60ebc01785c1014e0e6c4dc84d30f1a0f640db8c1b0b12110c5c68617136d023e0a8808f01bb029c4bc408f979e03dc0a88a0308f2170c50289370b8228240eb80fb18f600c41d7839f005e037404b808f0ab60c8c26981b70f1a0f642c48c1b1a7234045c687e700922f12191cbcf01ee11e423081510b8628142e08a0903ae31ec26089f503c20bde35186cb0d921a2c17b41d782a231ec07b8bcf03ae01941cd84c107ce280c4fa847708da0c8c3648d4c87cf0f9c5e7439b8b8628145a680951369075e1cd827903ae2f3c0a88439814e13e20ebc1d7219611b21cdc0a70872054463d8bcf09a60ec4279846d0736280a21cc151179e03dc23c8a0307cf0f9c0c68c8887cf03ec5f943b18ab629ba1cdc0fb179e306c0c68d4e82a303ec2df8151073611b421d8b60873703ec0a8851703790546017878d02a10df61fc8c8283c3346c2448d0107f2351a0a8c0fb01ee0ebc5e7802f0b7e16dc5b08479036e306c9f98c590b724a043c88b7f160633445c68525065a32aa07dc0f7179e00bc0a880fb08c211e40eb878d1a3503ee01780fb0dce0e6c8b8837d02a231ec2e18b4d16aa0ec490391f522d207840f1843909460f9c2ac8a3488731b9c8b887bf262d0f9e0f185c3169a00bc251855907b2165459487d30f0a2d9c2b88cc8876303ec2e18b4d022200bc373839b22e2054463d878307622014251803b23c90ec63df848f222903ee1be8151005e15aca0187770b3e07842e18b4d0ac60f9c01d80fa87370df40a8802f0b82150c29e81d70b2e16643db81e125c62d721bec5bf02a206dc5b041d781ee2f3c23084771a2906de07b8bcf005e118423c84771a361e3468a4151836e054423685c303ae2d3218eccbd0a3a32fa0ebcc7b091206dc0a8846d005e075c64284430ad6292c88a41d798f612240db815108da06c69ee856a82a306dc0a88c7b179e00bc33381b10a7a075c2d68213063a16c42b0431d81ee2f3c2e08b5d167a11dc1918d4c83af00bc63d86670f0203dc1d785bf0b82432c03587752216122ca3e837d170e00bc3c785c1261a1a1c0eb839b158e2b8c5808963163106c601786670f0206c43739171190a16445258b95222906c60178c7b0f0206dc88581b1098207fe24690ca836303dc63d802f036e442c24581b10cce1dd41be41b18b8206c459e41b7805e42fc2a180f7179e17040db8b5d16fa11e43c681fe836f31ec0db8489005e42fc9ee41b782a200bc85f934d005e31ec07b8bcf0b8631545a6842108f21e345e780f7006234e46588d471aaa066c285916303b106c62e08b5d07622df20a8cc7b01ee2f3c01785c1210a1ba4a33843902a242fc3c681b1002a06dc244930116ba2df423c81ff9a72142c6a341b79ab6113c02e879124bd054663d802f210a519c0db85bf0b820c740a8930d089207fc59d4151805e4214a33843902a10c760178c7b210a519c21c831d002a112c25d85011f3211b42e18b4c897700bc84286e918f6519c21c844b290645c2236c0f7179e11e423b8d4e889716fc2e0930d089212242254439805e16fc2e085430a7a4c344178b86836f00bca33908518f603dc1d78bcf07ea06dc236853d105e10e440a8c4c88db00bc07b83af18f606dca339085063a0054975871d0ed21f4cacc8adb0916113a18ed4670dd21cbc1b6876a82e7519c842910724ce00ec0b992eb063a0d2c983444ba6022e1a224c5c30b7e17044178b6e82a31ba484291710e4e054462a84890acd10e62e185bf261a2d6c5a581ff89124c020dbc3f50dd242142a190bf036e2bac4178814836f1c3423683da82eb16fc5b08a0b012a029c4dd40f798da03dc1fa84f482df1de43c2819682031b343fa8a410c9503de017810103fe1e346758bcf020210e40ba84bb01ee06dc0ff8ce10b722f3c080843902ea12ec07b81b703fe112429485bf02de16dc5bf416f979e040421c8bfd02ea12ec07b81b703fe00bc2878cdd0f2205bc94644498b7e16dc5b041ff820203dc0ba81ff07b212ec5e78439036e2ff40178ce51862338489587030ac61484371844b19ae13ac675847b0aed07fe5e78439097604040ba80f7036e2ff42e180a7169a170c2df8b75099e16b4675847b0a5233942c485b519ba2db42878ce0836f2ff401785c303fe06dc50241ff805e07fc0db8a0283ff130c01785bf03fe282c4bc8097139a1234675847b0a52339424584430b1a1e0c1be41ff805e06de0c6818b19ca1e4466140f782ea12ec5e785c101ee282445584c316ba02544dc40f781ee16fc2e085b7170d03de0ba8101097610e407b8ce482eb05d45e789f51652025405389a682eb10e40808bfd179e16fc0ba8b3f165216d459b8ce1005e143c66e85890a521e346754175887216fc21d8b3e820312ec21c802f0b8616fc2e081010ae616842d781ff167e2ccc59e844902ea27fc5e081b707ca521a0ffc5a1186200bc20e81fe8b5f197c08085a1186216fc2e085af077e2cfc9258b3c8b5f197c2d08c31005e07fe07b85632a32102207bc5a1037a0d3c5e780f70f5216fc2e08b8716ba22ac0ba847b0982130c0db8b8b137207fca818b188ae700bc8ac8c88820300bc5e78573083a108c080917b0a0e14fc29c85af17462ec45dc958b0815) (ReplayFast.packedGroup 6 0x29c27a84971e8a395c78794a11e8614bc59484751e7e16e459b40fb80ea094c07d80f3014e445c0c18367042e55c400b8019092e4acc93484d325020b0ca50928e82531da490040f381e6499c1ba879d034206a43f2803b00fa020414980a1014e04c40a98b5f164a4794575842b099e54545944115899e545207dc32700e903ce3de80a124cd01d603a821081931c5451b408f9d7249b203ac075011d02d609b81311c360dd4858817d0286406203ac075016a04dc098837500fa0e040508279014e445c0c184d3099e0fd427991e50f3a3f6c0be82931712054c0a28beb11b6245a05ac0a10fca25bcaf5408f80ea04e41ba807d07020284053808f085e125a047d4a1085e3db459b407583f60dd403a879d011e02ce2489195172d023e0fd813480eb0dd403e83810142029c4b784f30d1a125c269949103d900e63008e9a806b44a42cd402f814e2632002cc83011e170401a800500661494017803900ea2f0c2088037102e090c2ba8c371192011c9c140758072023c027c03706e500e68198034805f00d40028525006617040964005806a0014047802f009e334c01c87ed23c60fd429c85c680a3080c8e8404f98da00d4047802f007214b40cd83f52b1e546c6904035800a023c01a805118122ff42968c00806b02d45f9808f005e14f408880350166069c8334035811e00bc0888c85006a001403a91e5004a13a4027851d025233ea059c08f014e00d40648077033e02ca064c02f0a7a1b9c5319170816b014460685db174610442e0850b0aea16fc2e088c1118e22bc44084df0b9e0ee2028c931011d00162e0800500a206dc0648d2f177234dc05a862f087a3032064c05102ea0f24575840b216621ec0db808f005e03246918d29176e02d44918c090a3a04447428d26819300bc028817507922bac0db80c9022a03cc2d0878d01f602d40f081d31a8d03ee0648115005e03cc3c6805102ea0f2421581b7183217cc0f340f3836e176c028817507922bac20590b310f603cc2f983b901f6054460840f380a203ca08ac1b70bb601440ba83c915d6102c859887b005e141c29a83b90be603ce6a18c19178611946a640c9822200bc64286e70a7a45c41e4808f222a1ebc3db8723086e419c456819f084a1e6a05ac1b70b8617041fc85250aea0abc2c3405182ea0f240178051016a1b9c0648d2b084e01ca064c02f016a1b9c06480f300e7084c61480730c121e043ba87ca80e730a432280730bd903ce0288c988193014464c8051011e022410980c9090e029c0e380b68193023c0ff9392816b001463e405182ea02d40288507019233841f58bac8193141c0eb80050bee03cc23a83b310f642cc27f80c881e7141c0eb8005005e03cc2ed83b910f642cc2b48bb90a6a2efa079c02f0a8614f469940b583ae05d4002802f19b6348c6908bb70bee074c37385691a0e42cc43d890918de11d460495a91a4d01460db81d7000a074c0288bbb04b6147423a8b5480a3075c0e985f70cee00140478569216621ec484847500a234bc6858d3318de01ec0948c0c80a30bdc3068569216621ec0eb802f011e1b9c0f085ed18de014408a88ad027d014601786e7011e345460a807b0cde00d48b88c85016a13dc2c980f300a10bde01681d70ad242cc43d83b911222004047802f063a07846378323022a0bda191c569216621ec63788911002075c017813f185e46b40f48cba863b15a4859887b000a023c0178d2f1a6631bc0858c0c85ef305461991ad03d20c7212dc08f17722efc08a8bb283cf075c047802f022a04fc0d7895683c3023c69f81151a1d02d601a8111245210a405a41d782ea0df444a41d38b8617042fb845f0abe298441e83d110f641b20dbc17518d9066e3f6808e82eb00bc002808f20d2141c29c81751a5d0016047802f09aa066c002934b1a7e196c3f68c1107ea14541dd8bba800b066c0028ce083370014047802f03a6141c284850f036e075c0cd81e10cb6042c67241d3800a17040e988b11186079c334857483cf074c45883c5011e079c8f087ed07ea102a0f3c3eb176d075e45883c5000a00bc32d86690881074e002802f0b8616fc2e0957f09c2137c00685d507ae223446381d307ea101420181d70eba2eb20ebc08f17fa30248f08c18836f023c8348bfc800b170c2df85c103ae142c1fc81e709c2137c00281b683cf170c2e088b1116a0f1444083cf07a2172c3dd41d7811e00bc0eb85190a22348c608810b1a7d0786047802f19521db469341d783c221ec85981d683c316fc2e081e109c2137c00285cf07720ff45dd41e191620f140ebc569177506de00685cf1d920f420bac3eb177105462958d3e81f7149428e8c14811f023c0a88175179d023e0eb80fb036e023c0f085890b822d742e18b4d07b244543df902883c317045ae85c3169a03de1ec93dc811f075c2d9802f18f6075c2e081b716ba03dc2e18b4d091e096c0f08b29011e03ec5e78b550f0650143b3879103ce1c6c5b385711822062c664425b8b1615640d8c7830f9503de0f081b703ae31ec01781b10a6a162c5aa87830f1a03dc029c0a700a503de59485c3169a17045ae815118f603dc5e78e0b0f96134c27c871b0d6632645b3825b0ae2343a0d8c1b7036107860db85c3169a075c63d8589091206c20dbc08f03ae054463d80f7179e17042308479012a))) (q (ReplayFast.packedGroup 6 0x5420efc6a503bd07c62de93b883db2c145fa41e7880a4b1a050c84b0141040636d810083c31254850896c82a31f6431885051aa623f4338815083bf2ad43c441dd85460a141cc41d791260fcc30982b883631ddc0d841d580ca13cc0e9c6db01c1072636d907e82e715140b941c796aa470c5b341bb8dba077a0dac601036906de16c82d707ea02940158731036e449c11f936d037610746f9865d1b9d06ee893823f2ae206ec39686b70c5a23c43ff8069227e19746e641bb9ba219746fb41b787ea029416882d70c36375c6ea842b14723732052c245014906be7a082471af106b601d8075027906a63ea8ba72bcd069e0538bd2834b1c5433590a883430f1c3739118833f128c3f095d683371c7499f417d80ca1a3c09f41798fe639442908f1282b709346d5415782ae10442078dc282af404c20d8da882a309c413a40d5951a03544d3414b89ce30d20a4cb77158504fe03a80b6826f09e48918400826b13f452e40f3826e1e440ab813f01e60544aec40f3826e1c2c07986e905da01f40538fe9178204d42678fac827f04fc1b5946720d504de374870d029204dc07987850f1e1de4374815b02f249b49a2833b029505e6079813702b605b63df898a82b71ba4094821082970b0400e90b91a0a3b4421581970bda052c8458674826f1ba41b582bf01e61aa438640f3826e056c4a787910ef21e3c09b828302e60efc896816d0dd21e140ad926d17823fa41b590ad01e60de44938b230992526a0b6c0a7026e056c0b6836b129d05b63c781350dd204dc3c2877902b649b45e08791050642b48ff80f303e1056e374815a82c31d240ae41378dd204dc0add34505820dac7114157829257ba0a8c36b12a105260538134826f1ba40a481370e19052605381350dd21c3409f836b28ce39fa09fd26720d504de1089107224e39fa079c7910f0a1ba416191ff01e504d63c281350ef204dc4fb8950826f1ba409a82c3002e2f041e182bf215a20bc00e9471027e10b437481371782133a09fc1370dd204d41618017057e519c3bc87851482478c83590e0826f1ba409a94670f0a1de47f489f702b904d61b595708263063472b412da98e2e4c18783de8253190c386410b9482192205ec0bd047103ce00f8c2d02f103560618c0681a70cb452c4005800a240205ac005039102ce002880e816300140ea40af800a1fba050c0050f5501f63c287790f9501d603e912300ea01f49338b3480eb01f403a8791014207ec93380b281531fd459640a180fa448a043c0871e8611a47ad4087810e3c3c2378f14810f11ac736407d810e02841ba8075014e060c0fd80a900fa02bc4b881bb037a0a4c8ca91c727e61e0c94e8bc713561a9435781dd095204a2057c0b106ea303c03ec087015201d4053813926ba4a740ad8137026204e403e837500ea0a4c883817325de02bc8008fc304ee03545af87b1045502be14981fb0036304c13195c9265102a605487210ef902a603a808700fa1c2c0fd837501521df47c38137037e49fc085829304d640d2054c07d014210bc03a8707010e01f43e980a714860dd486d80f10e16028488b84971e863ba47878efd01523cfc05780b514b642a449d8c3e816b528455c40af858e0b4c76987291cad02a67c58ac908ea0d4457e408780fa02844b7868d0a961a3c05384f3092e01f426980a112de3ba403a86f5222e52841824075814e03cc05a837500fa0e0403a868d09e6524405784d31dd23d147a08d171df901d603a80b501e60dd403e83810142021c053911703061e747ed875101520a4c5f5949d0252134c0ae82552a024d7c41d40a9841a02a451440b5a4ce03cc0ae40aba8da0522043c0ab03f6021c03a8375041a0e9c954822a815703cc04380ab0f3a05740d681392ae249dc9828b548157499c04380f3268645fa043c0ab010e1f544154087815602d424f8087025a16e40538183095245ec06981292b7a4acc93385648253389c7968efd1e1e3d0c6f0828102c1034e01b906f26863f9c70d90b1054902d62db8beb23d23622043c5b701e601d40fd820d016a06bc0d08131206a08ac70d81f30d5e362404340b580ea03cc106812d145102ae09680f300ea029c0ee80ab00fa121442884d301a602d41069468815704b407980a701561f5426791e91fce499c71940ab815604b40799267268638ca069d17301a502ae0538075025a02ac0ee85b90b6e03cc7ed879702524ae43b18765218e2abc7b884cf0ea238141ec81a502d902ae2698c550156431c1f7412d81e6493207dd4111cb503ce03a825301f61f5407993430102408436840f3825a03ec3ea884100ea094c079813501021b447378375173e1a8c2db85b91fe61c54094826f02a104d63ea8841014e25bc00c80c7099608ec3c98b34825b03ec3ea884100ea094c07980a706b61b5c7bb934312de006406386a32942085c60e80151e8a395c78792f10a5e4a041fb40fb80ea03cc07d8375041a303a07dc84101f603cc09a9123025a04fc2008157019d04fe42080f320ee29d2096c0f300ea03ec1298841025a029c269824d099e4b2c88b813522460bfc1b6826f027e05440bac0d10e29054642080f3157e2d545378e791cce55442eb852f0dd904fea649277152a2bec5878b57135a29ac12c92e8826b210407983fa825b04b4a8b8074825b03ec03a825301e6) (q (ReplayFast.packedGroup 6 0x4254815d2ac2196ca8e84a085f301d43c782f58562280a179c2b1037a280a16ac89d1bc90b4e8bd84970e020b4c1de821685a70b4c2438c2685a700042798496855b01d41bb40d781ae3d247a8850b1e290406362810085432b545838301157505660ac899e84d713441354131826249da135d0750001097e7798d6f1dc63b9c32a8862826342a4098871481b750fc06d420f8d4a1a843518ff1289107a625884ad169e12bc4d841e784d613d20d6c3d51bb9063e0b392d4826301743398b4482232a6474384ed1bfd038e24d849d021e4de2045d58d05f1021e3df80cb0945001e94d923280030004893800722f60002003c0e31af2001c72b80871e8a000429c8f3b020e14fc79f8507047e022c7a08f3d1d3e011c1b2818f06f204c2071c0010cba001c0ae408b800e395c04592451dd1022e9ac8001800e1d0c04580011e81022e00380871e8a022c76986e902ba1d2c12981a91f5a1932045cf0f2936022c6f080871e8a001c72b8d790e8604140718ee90e96094caa289d504f23d0c85484c7059a116477e95491d75038e00392451cad022e00386ce810f001c72b8f3d010e00fc8938d7901160dcc1268f411d3e029620d80a481173cf40038e570dee021c8938ee90e6a0b5c566917309e9021e78785f9000e395c79e85270dee35e4a4d800118d233e47a0887b110a3b4c4658801010e3a7c0f489d71dd20dccaa2803704f2378404586bf2a920a3c75d8f4321521162045c2791e7a001c72b82fd296e062c0458f3b1dfa42b499d828f06563aec59c8f42810f001c72b8cf91da6093c10a801326ae0572003c1110076478c0889107047e06b40718e9f000e3d0c0438f451af23cf4283853b1e761b7466f890f122242cc47581e71e3e06bc26b8f40835f106c84a41ad810e3d1479e87350e623ba48da8f4081c704440438f45000e3d0c79e937b1dd21cd493c8755220e499c56682cb05aa3b4c77e912f051a3aec6f081ad0a0e14ec2a080e2835b043c01d872f18ae54041504111810e3d146bc8f3d1e1e3db46348001110a3d0440091b51dd207a493c8e9e810f35e40038f431e7a441c11f81af1e8249e474f8047035a3c3c1988111010d06b60d78f4124f23a7c8da8ee9220e08fc79e81730eba151476983f5083e06b20d7c1af0cb63c3a0d7cf3d075e0004283850b01f23cea0d6c0f91e3e0b8c41840e39e763ed479f400781c6001c0bdc4f52935001e79e81ad236a3ba46bc821301c613c474f94231dfa05ec7a282d50e6a001c769945d220e2b3431c923922524e74969400784821cd400340e3a8463bf40bd8f45035a46d477482d51e7a1cd407186431599001e171831510b6217407f87ff000e36420d6cf3d02f63d147a0873128463bf40d689fd1dd106b693393431bc2121c883823f02f63d149bd8e9f1af2180c01484f506cd05eea11926728ba121c3ae81ad035e1ef43ae94a11dfa3ba40bd8ed30c7e0b1c5538acd227a0d1a0d7d34324ce121c3ae945d220e508c77e803b236a093ca4d8ee902f63a7c17a8ed305c60b1c55041ada4ce121c39581ad0fe23d020d6d267090e1d7479e87390f7a3ba208dc0a71fc90446358843f215103e608881ac81c7121c10740019af23c3c30d837d124621ec46580011cae00ec0718ed3021e03e47748b731d3e046c7a29267220e1ba4842946704f20d2c179879f045e02ac19582311d7601b4327825e8237248c5b98e9f10fa23ac44088c7082617cc31d87331e7a3c7c2bc920c81f3043c01d8f0f0c3600b440b8e9f0486180c1ad82e121060d9c7a240e38002395c01d8f0f1af2248c209802d01c63ba48838817047e352474f40e38002395c7878d79124621ec457841306fa17cc30d802d035e2dcc74f80e315760db47a2853d1e7a3cec38b932d1e3e154490640e39e1e248c5b9820b10f6232c209802d073e31dc1638efd24ce508c15c912d04f23d0c8548ebb1bc212fc7fb851b107231d404580e301be269415681670fbe212402280b0800335e4787811f00023b4c07c81051dd20b2467340019e1e35e4491888510022074209861b005a046c77481af00ce003400083e105a63d140798efc82373c3c49188851002104c30d8f3d02363c7c51c8e9f04864eba08dc92310f642cc08d84951e75046e30d90b902360b8474f8243111d03e672b8ed3020a3c3c6bc892310fe221c1be861b294217cc8c887e9059a060c77e912d1bc203e41c08f4321520e641088279050a1ab475d4399847e09349878e9e87030a3c4a0437d8c3610ba1bcd12d1df90db63998c5c86cf1bdc7878f3d1eda07643988a0086b7169449142598c16096204bc095012e273219fca0312e62732196c73d13dd0c8e7af8f630e623d52039c0730e0e1772148c0a70522057218ec0290bde106422a42f7899e2fea161c7cf0e7e248474542bf9df63bdc22f8f0685730a14933413182623782130c5e104b108a61148d1f25864adc8cc87bf04c20a9c4c39232855f290412c42a5812a4c8a151c7d31cc90a0e21184f48097012c20283cd1f1d09de29393e284eb11cc6f442718f960cfc54f426b890e55c212dca41032e10aa12cc64b0db6191211dc80b224a063423d884e83ff016427741f383e607ee01d815c83e71b6c10a415183be1a9456281df04261f64352808f03be18c436d86a51aa62c2c989959704ca) (ReplayFast.packedGroup 6 0x62632d8754816301bc32b868103e20e1c47981850312232c2778b3918ea040c0b5829701610ad601d946c84630ad4118430d89564a42157d34f05ae0b2c72542ab924e0bca00ec01300360074ab089f0851701440ae426b9292183a130d2f507d508b683889e082271a9c0894225a0ae555210fc6e50691080e053826a8347029c1eb411d814e0f9a05ec3f7140d02b64f88fc3023901ae91f896880a301ac8da82530e96014460188d100324d6446c869d017901468da825324364d643a5805100460c64101869d25e64d1c056828b220a068a100c69921ce483a0e6c0750b75066693b8b54831f029c47a417b814e4eda0b4d08f0fe90546856916c820304041fa817a82030fd404781010db608b2080c3f5011e09843ea86db03520ebc10a8371002e467415786d50e49024608087790352023c36d82830979023e36486c50faa1b6c0478151158a22e4141834c800701d45c189b71702000c57f8a07075208045618b17238a21b44308875104a21c442a8167136e07e4612819916da16840488ae106020aac862816916fe00647088eca812347144368861158621d4412816703f2064c090881112ca259c354894f23562cdc13c82a909720cdc19a875f012105a63e98301031e506c3ad8b7d0f361e5438d80f1a0e201f2048c7d12646330407480bf0182097400487ea800726dc5c1836702d226dc5c08b8300062a5404880c516da0be45be8b1703f203c45038ac306be480c43888550d522b841808c432605024658b81f9170603c45038ac306be480c43a886b102221c442a87d10e563f7491380ed14ea02443548ae106024ad41e28b6d039a2ed42f783c91c2e2554122930316f9000e0788a0707ea0cac58b87d1136e07e4395869b01863f74561835f1996480c595887510da17bc40890ed000622941128918800707e459585ef01861a6c3e8830125d221146058657048a087c10e80030c5505a65c18b81162e26dc59b830d06ba2a545618b3701e20c9c503835f02d248121aecb37061a2e0c4db84b917022c5c3e881f9079629d4561835d240621d441280f1140e25dc7ee81cb0326047c70943cba56a09aa186cb8317022c5c3e889b703f228fc5098625230a017c54a8b6d25960864470830d15850d9e25b8b5485f3051c9564201812a2d52063c36705f1006603a80c7090e080400c40c7879617440638018879755c41e5401980320eee05383ba87f7180c3e24019814e00621a5c7d3025e4b8219fc36b22dd0806347820104210be66cf8fd508363682100c075018f0c9c1fd80a70d1e031c05b83bf04021e3438689330b920be2100c0c7077e1a3c05380b70db60c9c1fd84050402209c50c833f058a04941a58a02880b031c1df868f014e02dc36d83fb0d66250411f8feb1bb637a46ac85f30c6a27aa201cddb1bd235646f290e51bd90fee347926687f320bc15e41798fe605e478a43f3882642621d6c405116e4b1a1b0c4dd09320fca0f4c1e90001001e00392c4816302c443343438912000217ad033032508ee650886f10860d848f842138036111c17b41dd80ea1cba0decfcb0fae43220d4d5450d1e06a4a88806b8db6186c893806a835355145e886db20861f5434783731446234400a80171fd20abcaa0860905261da49308a9f03ba1b4c194417d8c160fb2035c06b00e71b6c468406b80d61f54359874b2a8a01047e3827900e61e443bc9277055e14c41fa88fb02fa141c99e8e0282fb220c7f583b51e2a394411d8dda80e73f1c7f5954504f201043ea8075052601cc3628a8b02fa1edc30481010bda460c1fa864f0e2a273c50187fd1ca105f603a891d10d202f693b82f480e70dcc00a80132a8a1f5436d874b285253a487b928b0352247405e8db30dd24a4c392406b80d6084c035878d03ce3d6478b817d03ce1e347ac806b0f1e3c14032896f00e505f623b817d1bd101ce03a8a03016e1982035c1e7079601cc3c781e700d61e347829267042e448c00a81bd056237a41a183ad13990fde8e98a0c87df1bdc39a89fc86b7205c0098ed4867f0cfc4c1835a8757486c08943138626188c1d583930f4e51ba0e1c8bf102215540e781c301d50faea0493f287cf01d447a43e3899e520c26943e18e72291a1efc4b516210f6e16c8e4a859f0b3cab443bb89a60eea1ebc4cf07a312a400043cfa5ae418a1e6cc55078f239400043c597062db4a178b16877b179c1458ada8777125c000413f80ca04fa1d9c35f06ba27321d7d545223e12f21d3c32722e50e168d2838510b1063e1ac818e85471c2c151439b8a6e117215ac01f056903e629e80f887333834269438784120e1a0e2c02b03890e0613f8e3684fb09f41f1437d805213121bcc4b90c410dde3668af886db0f6c3864367894a47da1b2d0271b910d6e52789948697026437c89828133025c4c7809912f50bf634795b282d321cc47f886d21da1f4434d891925564c6a00cc1e7003104e609c800105060d1a09cc4a502d2019409c8c1d0d465584250416985fa05a4534834682d31b6c1a341398272107c1a3413980ca0bf41a386db0696008c0ae9561023e479c4ac8c8b0a7604e497d8a27140635bc3e789af157e0394a28816902ce2d849868afc8697008c03286c72ac2322a1a3cd5d05fa35145b342fd85fa0a0c71743159ff252c217ece2f014e5714321863d083e))))) (q (q (q (ReplayFast.packedGroup 6 0xd4413483b287071c2c3838fe9000509a693687cb070609a483d44af8e162b0a154c70702d33fa40b482a8879f0d4458943618e1612bc001435186a20d7c4f241db828a0f3a06dc1db01b50aa61eb82a8846307d411841e383c60d821cbc019052506f61cb81bc87df0bfc1f741af8e6206ba258c4210b6112be1eb8eb8895b0f5c737425180320942254c3d70db1128e1eb909c893f0f5c36840418032010224ec3d729e1126e1eb89a2848b09146a4449980a22062249ce1505f9101e08786fc836b101c0da44918a56140a15dc01f0575115e168881a822b0c1c08a41af848a06ba22ac2d113f10f962fb89c6878b2bac0cd432d80de4da203cc45500f20cb21c7c4cd00010e1e2458492813302645018a7101260e72183c3070032543a1b6c4a50af6129a183c3d7090e0eea169c307071d07761eb81012b65035626080d4831f0a4c0c7926082b307740ac83c506020bf20eec4b903b9051e0a3921b0f4108b636e8386831f00541b940ab8076406400f80aa81bb1c1c3c882d3045a0db4ae68aea80f307e406e407791a201d40bd8065003200dc9b1824d14a201dc03d8079031e1ebc3d687830b3a19d489c91151cea3e041dd418f80a244b400c818e80f301e4032912d00321ec49a5805107760f9402890d508550f9635381fd085d063e0c787b70cea292a0c7ca8b00ca06c430c85df07ca068a03cd12d24a6124403a818f00f20ca44aa8707243642249514079a24601d403c81db08ad125e21583ba89231c9c03281a3257e0eea246c6b30122066c24144859cbe1c7c72d4477988e3d5a23ac35305060004237869e83d33c6c23a8f5c814f029c0f441f7814e07da236c0a71a81084e05382128007029c00143e3814e0f8a096c0a702590456053811482b3029c0ac40db814e036a1e2c0a7078902660538098865b029c196446b814e1d1217bc0a705ed0ec605383b0858b029c1624469814e1b1a08bc0a7022d0e66053839888cb029c4c24461814e24e222ec0a7230d11660538a2688ab029c39e444d814e2662225c0a71301112605389908883029c4c4443f814e266a21dc0a712f910de0538d9687e3029c4d7439d814e26ca1aac0a712fd0c3605389b685fb029c4d042d3a0e242c213ac6b704e904461ec811085531f64521425f87ae1a42093c033024e20b444092c112263d7a112c285042d07de2f085e707e21f220eecb0906022b5a0eac03b03b9066e05f8b4083231bccad4414d814e0b4a040c7d907ae505c89e91cf033501ce1eb808080cb01cc03240b79f82097a032c191027e0c340a681d507ae56cc67e86a10c82247403a8065263a53c43ea80b71bfa16ec1068a430dce564a0c8c13f07ae208a0a6c3d7027e0a3487a81c0816f0f5c05b87b12b6606440a683d7016e5554112908f0fda12f20c8c3d7016e1e743d880512b6505361eb80b70f621b6cad940b780ca01d405b402187ae0082048c0231612024418f8b4305fe01d44fa81f710ea2af41af814d166e064459f80a7134e2ca47d9923e83231f541eb8e650b6601447b986d0829b1f5403a80a7134e2d0c04882ff13ea0e2442f839d103e2cf459f87270ece1f2c351814d166502467dc80bf071202443958a1b03220f5c0539063245a269c10c82a903f24f0c43690ed10c227d417e8b3323122a340f98e6e85fb1a8c3ea87590f962bdc3ad835517c502460c8800116861f640484191814e1c744d38b430f9e3ee405f83890e3a286c59489f5012a301c0e5815d023e514455e40918eae02445f7414d817e0e2450d81f907261f541eb8a33029a2a348e7954703e63144241414d90da43b443a886b247a54f41e48c5115ad03561eb87e2817f1b6c07084a500ea0352004c009017e03049b440d593ea10ec2d0843718720e2442f814d00ca269c0fc839310e2214c36d83d707ce03540c88093031a299c17e8abd27fe2e7a21dc43718720e2442f814d00ca269c0fc839310ea2af41af923f165110de91d8b0882830f5c36d814088530f5c98a442590ae506a20cd2350d75104e05380b7851a02da205d3f108ce195493e4405814e4bb21f5c47908b10c660fc831880c3018448342d387ae0b4a1adc3d724a10c361eb814081c30f5c070429b849a0d6a118c0950619053618282ff07ae286c0a684050db64b0c8e7414d96120fac14a885f060a286c17f829b0db60f5c98a922d20c605340a2925d067a2474118429b8db60f5c98a90630432030ca70886d21da0a6c34995b2880b2a1c547830f14fd0fae03283eb133d0fde1eb95b287d726a4187899283a70f5c0e943e787ae1b6c73743d780321a3ca8743d180320a3ca8742d3894a0b4a1e2c99d09722b9a0c4d0bd0cb606240aa8755083e108c05381db1b7e12841e84341814e12a20c4c3c502ba0624ae280750682558420f8423014e51145cd854500024df4254434187ae00f403a872f07ae0f2c2a2853b0a8e0d041eb85451b7e1d540538423083e139c1e8434187960f5c18f8ad30de200642f185e706810f5e1e5921b22920f5c0ae8019144a178ca3543d7a292550a1e5d331078b0c9c89343af814e0f42018c03116b10ea685a844c86e30dac4514367876626f21aec02d07710cde988935e866b1ccc52343198f4a1ae204fcf7f013d0676122819c83431c6c0d042b395d644f4540429782120aca0f8c6dd09f5) (ReplayFast.packedGroup 6 0x17604b8327012609e40a080d507ea025c36d83d70d663d7c058805d027e05a407a413f9e2e15740168d8080bb05a402e40b18cae063a02ec3d70db6025c0a080d50126074c07a8de91ebe09e41fa823f083a3c9c6c080490162017479a8071049a0a147538f05040e181409f8e5f1f1e50c4466413f8cb651148f38f611e960ffc7ac40b18db6024c0e98141083a3c9c1d08d811ea60f5c04b80f51bd23d7c13c823f0d660e5c760824d069e3a9c30280b11cbe196ca22815f1ec208b47a540b18c0a012401483a1191a012c0588f4b0812057a07acde91ebe08fc23c835308f63c5c7ac843307a63d4c6c0824d1e963a9c8f3804b1cbd024e09f807502820fd404b86db07ae055c50180f5047e3d7c6f4824d2ae2024c6c08ea72b9e3c5a0abc1570db60f5cab88c3a82af050406a805d031203d636d83b11bd1025e35980970336271407a86db02ae0d4c0b0816d1b1652820abc6b3012e066c36d83d720b213d40ab416189ea025e36d80f502c2025c23d8f59266203d40b0809708f21b6c78b409780ea1b6c07a816106a6025c1068de9033301ec52841618db60f5c7af4097aae201d41a6821901aa03d436d83d70f8e2ef461d84a5086201740c48161012e110404b86db24e212b422541618f8e05820c4c6db07ae433207ac0f50311063e32a8ec100ba3cd20c4c189017e035409281390db608fc1eb86b31bd23c5c7af8d81005217dc1db851b110a21fc7608801110e017479a84b3271a369c7938093235e2ffc5014189827204fc36d83d70d6609e41438f171ebe3604760802d0e9905b621583c482d302240b4416b86a63d7a0b4c06502c31b6c6f4415986762dc41378211062e0ab205ec0bd06b20d7c578919f15d904be01a875482531d840cc412582720d32085c1210325040601a83a681eb04e40e440f18cae01bc014806726d21fdc3fd88cb11ba09f40b58b3881d30c1c03b8ca5212e522a073c03714a1037648e8dfc80d7000c03580c780ea27ba035c00307be01d403c80f5064e006403b834f006a01ac1518767194a168455b8a2d162e2c4402f8125012a039c0e5916a80d7000c1ef807501ea0c9c18f801905fe00d458d8a2d15a2017c035861b0c4a34c41fb8b1c80d72adc03c8077069e00d43e9806b1392297c2d0809321ba20dc125406b869e0dac57790c510ca219c41a88110492440c10c821b162a4b2c544400381e2000c03a807901ea0bfc1938077069e0e2c43a881110e2215418f8019006a04048898b8905ba12948c985a1018e01ac86e8b5d146e2b7455f80dd283617941b581df1509031e03a803528aa276c50489dd1386506c02f89e701d20dc404b400380ea01e407a82ff064e01dc1a7838b10ea20444388855063e006401a80030202444c5c482dd094a464c2d0810b0252276c50489dd1386506c02f80c713ce0dc44e64129894a0e2c43a8811104a01ac51b84a500be03b40e5911d157d042e2528a0700d62d52001c003006a04a40858189293504a61fa8035099a042c0c48077006a4c141f6907f0efe123c51e410ba0ee0f2c48640f5806a1d5408080f187ea0eea06ec09708720ec2063c0e908ba10e203bc035018e00647ed8077025e2e22063c077006a0c1c1a540bb9b0a0b646b14077806a0c1ca7387690ec64c4ca758765129a425c1839545009e13c40c78877254500d63e9870b006a01dc063830701761e6c4948767212e182c0d0900b077e035a05dc0c700a2057406382a90e8203c403e87071ff21f4c3bc8a4101760c1c03b80350e1601d4848803b0312553475a80d6818f0374063821500ee1f4c1938307227a1e6a06ec0c7042e0854383870b00ea1f4c079877901ba42441938255235608f4ab08ce281bb031c7098214818f00ec01f807702f200d203bc70702d203743bb878d0f221f4c03b8df50796096a03bc707018e2f0406e878d0f221c2c03a866d01ea042c1cb906900ee10d417b410b80a205b207acd5102520704aec40c781ea07f406340f58eee1d243e987cb20f61c6c383870b00ea16ec22180f52252501207ad17102b9037606387770e1601d43e984cd20e203743a487cb0e3641ec7099561212207da06ec777018e1334838874917a9031e07a87d30eee0564085879101ba1e340638fa31681056607a910705160f2c21740f581ea0f2c17540f581ba1ddc3c687910e1601d43e9816124da1f2c3a487f50e360c941e58e13212203d455e8b41000205647d041618e0e2f04253800081bb1c1c06e8fe91782068a09ac24307f503763c887770e921f6c3bb874902ba1ddc3e987cb0e361c643fa874924da1e44383870b00ea101c8b89091079644a41a481610eee1f4c3e5871b0e321fd43a4878d0e1601d419e80dd056500d638580750fa62e041b084af070600d43c882a106a227b4589836304d204d2150c0350f220d843e983830f961c2c5c087f50e9249b4383807502ba1c6438d82a11dda1cac203917121220f2c7b28f9f01ea138c25c8f9a85430f2c0ae9171212203d4150912902c3422ca7740f587ea03d46ce403586c21f4c1c1870b170249b42578035162e0c04570403586c20e0c3a487d30f9601d4385871b060e1e6c0798eed02c21c1c8b89091006a1fd425a8fbd1ed23eec08486e11b3606d47d884b9ab9a383c53b8002896b01d438585a282c30d841c1816086a3)) (q (ReplayFast.packedGroup 6 0xac0058ea9008e0fca005c15d0086208433c8f191cc23dec442880d1002360c015824d11be08446f5827900ce12440058f5b119a1e447834045808605746c1800d008a093404d815d1b06010c0068045049a208433c8f191cc23dec442880d00ca01bc761821104f20a1404f818b1e0d01967308d8300564b7c04e40458086208433c861b1e32360c75482430445010e0ae8e611b060104128865d1ebe3d8c75480a51ea9003678c8f550822003449890a90e2a49dc02180451ec631a443d888110fa42cc46388eb00ca3d341b7839b0a6e06447618f070526100437780d31db901960328f5f008212c47798f290e6a453a032c731035e12547548f290af24752022c043126200b485f92670e523d3476e81090dc201147af81b51e524d543c88292808b441c11f90bf1e9a12c493c8f29075a3aa2021c5230a163d8c85f8f4c801b3c6400690a90d6200dc03a8198801b006c1dd801b1cc23c642928411008605740208f5f085620846d289d7001a3aa48c8824d053627a40ad8edd05c20b3423f83e3042212647834043894a398478c8525082200b403983b900ca2214794880108423d7c0218067047e090c12390891de60ba476e88d1020a37ac04a87e880873c642928411192a003402180450fd2060c04a81f51bd602cc01b81990826061c15f407390423d7c78c85f905163d8a032c01b1e32149402483fd07923694032817108561204255838e80cb006c78c83fd005a14941dc88851002220446380411de6364475485eb0e5615f202ecf1907fa01747b185f908a5017602483fd005a3d5483c83950fee20042e590b3110a4ccc43c85531cc203e47a6405380e23cdc7be8f28809b011c4108f190cf20e52011c61b224e13d47aa8255083a025c794402180ee2cb200dc01b0422006c89383d700ca008404887148043008c58880210036449c026807316aa014c8da863d00b901ce25487d51b0e096c028842901b90176010801b090612a48938b1101220f5c0298051042a06a4aa484a3071a39e4009958d156601740a8405380ea280c01082ff00360fdc256869307e228dc5498abf04860d7ca55404d80420f343ea86a303020fdc0ee84a5011e1232010c0230036079402683f5010204e4048801b0042014c31e8a1c80430f5c3598d6f1dce3b8c77986550041014e0408139009a0304215404d81560244040812500360f340268053027203040cf80728183006c04081f3024a12b46d540818122020403283d701d1020604880c101aa091c04080d50c360d6c00d80c101aa091c52387390122035430d80c1048e357406640d5815602441eb80d5050605aa06ac06507ae1c52040c61b069a019400d83d70ff202041f040cd80ca006c1eb8fa50eaa0cd2060c06501220f5c07a88bc8157008c0608139015607cc21740c181560354000809100ca006c1eb8a5708d23dd4055c091003602ac58683c68157024403283d708b60492048c091019a07ca048c0ab01aa13d405586a3093e03843ee87d90156033406a806507ae12940768091060a0302076c0ed15d501ce252807281db02ac24480e0819b02ac06686a307ed033607680cd050602ac24480d5094a0fb424640ed81561a8c56240cd8faa0604055c0ab0036033422782150026178489383cd01da361c0288ad921160e1424140ed8156006c066844f07521dbc2f380ed09462b6438640ed879a0fd4055801b019a113c10a80270026441c1d4876f0bc2193c011912701da1acc2c4901117f6422c3668377008218f41de8adb1cf20bb4561867f0dd9033600d90b48157033407a801b069a083c0f983cd08520d3400d93a9236205748ec80ab047103d600d912681db09e4066c01b042103067db8b28817f01d420640b1818203b2039caeb01210176102801b80ca006a010c02d0ab9006e1f3805d07ae02c400d80211b0601cc7948f55012f08fc126917b04a23aa47b185f10e6202940f08e610a763d32039c3d71b06074c02e841d05e202fa010c01b0162008402e8073049a00e2039cd8d03a5008601083f509ea006a010c05d0bde008400d80b103a6129411f86b3033618a420e88e911e242cc3ff8073012e08fc2f7862911da221c47490b30bde0934ab88279142e35dc78e8e9d27d6538c1104073847e01742f786b30c5223c43ff88e92166074c00d819b083a01cc04bcde51ab2377424a80491bc606e4a228dc680e708fc02e85ef0d6618a447887ff03a6006c0cd841d004202c41eb828908f6119caa98d771e6209348f3949703723952010c6db00420fda01cc60300710086058801b0db6074c32f917b0852093473b809705c9007e32b9434803701d406686db07ee1a8ca24801508521a840e982e5012e007c09e801b0faa008401183d7211601cc07a8179035644e207ac07516aa49dc3c88ac3124a30f41e740738db61acc06683f70d46512400d86a10faa00848458075002a10a40e982e5012e007c09e891d093a08fc2018ff5094601cc16281ab06d60fe420b40cd83a6129435986db20fe066c06a816d07920f5c38a80b105fe30e403a8023162201e45498b4d16ce48f49dd93c281631b6c24e86b3016205b40669331094503a67798dd708ce3b9a066c6b30db602c46ae816c81631b6c214814101aa271424e935f00aa1ed40eb86f30199025e3ea83d701ba3992049c03501d1) (q (ReplayFast.packedGroup 6 0x3bdc74b8e71124a006c01885c510fe221c44088e710f6426c85982d91ae2318c2fa88f70a62174c2ec86530ca21bec39587cd268e191c160860b05c24a5c113945721560a6438880a0804f00c402085f52a8a09e41b98027002a004c021829b009e00cc7288d631b8e391c3cc8479008e21ec442888110fe42cc40088e7110e018472482851c9e56dc40385d90c9e19540318e551b8e186c019803101ca037caed8aad13a64a5c37d94570f9a0802030c79910fe221c23c85f50d59010e019803100461bb4157912d2a9217e4aa28041154a09e43cc847910fe221c02186ad1c91010e1688d6d07d63aba019d07f02ba006c1fa825302fa1922018c04300c2209c007c0431e3601847b085f3006200cc72680231e12006414d80051d56003c02980370236361479c804708be0e52007c0051ec2398c78d85f31bda20243cc8281031621fc41f827d001e01b40388ec51e7219cc4e98126806700cc048c307000900ce048803100863c6c73180332382104c148824d0366361475581e929924c3a019cec50cae19dc78d80331cce20244e740919cc6025c76f82c901223bd204bc28502b1024601880431e3601847b085f3003200146c280911d56011c1ca936310110246142808b849a0842018c0431e3601847b085f31cc600cc11f808b00463b7c8e09425020a36143dc80051bda1e6443d8479073e399c76281ff0061022e03082431ec20a6c77a82471b0901860218f1b1cc6361403088d1042237b413c8477011620243cc83eb110a3b1483b881d101a0a143e18f0881170014020828f1c9901866c280431e3608fc129824f1c9a44b4755804700c2469c183800506623d5a030cd851d56011c0308005051e199c12f4061803637b46c28f1b0bee2024497839500020fd44fd84890405010e731808b1b0a00ac01f91272ae20dcc11f824f00a6393477a8eab1bda0a3c1428043008e3b141418001221a0182045ce631b0a449c11f8f61060e3d5c045800502be023c755865d02b9023e20d8603008e2704315408b9a8a19746c280731ec23d5c20d8e630486011c7c787f72136326c1708307000a00ac0af86350d6e000410395710116014c85c8ded1e9e0e94083804b26d213bc79580711d8a4d5479c408b80e6090c2428307000a057caac802301020d3c7ab8edf0e6e022c8969571154a36141428029008e106c31a8ec51f1e1ad43fb88cb21364fa464d83330169022e7ab80230dda022c209818322823612045cf570dda103c18380051012344c6c2408185a2283a039cea313b23aaa034c06900e605fc5c4407395d641dc121842b146101a600d90771702006417f8a9517060f246d58243087628ac06187d1180e30840448a3b0686032202ecd7d1aea358c6b38d8504ee35ea02ac01b0775014e4688931051a00dc1438075033205ec528806d086a08dc0298075242e238a029c01b1d663bec10483a307760fd4727823f02ba35c4126831b00563a5c15e804726d63b32026cfcb0cea17b2022c01b034500b600d81fc804755a416783db1dbd00361408d58800b360c00580450cb6002c002802d1ebe00349bd80231de50116002802d0645003601682431d523d7c006804c80471ce47aa4005801624c46f58029005a3d7c02280231e3200344108b851102239c02e8ef3048e1f142ea80051ec6014c76e84db03a9014e00280531ec500160168f5f00463c64006805d1de64af47548b8510fa23ac12391551e52015400589311bd600a402287c50bfa17fc2e9862d10f603fc465803b192a03e49338f4d04f212fc2e680e500d20ae478380051dba043c1339466800b0b1c56682970fb60cbc55b87d1000901a6005926704f224c46f5803b1d8601bc12e914d052a0cac9af833728ce1224045405d8046003478c800b126237ac014803b005a3d7c0229107102e08fc1fd8ea880a73d5436f802d1ebe008c0068f19170a220447388210a461bea011c00b126237ac0168f5f00a63bcc32e82511d523d8c7aa819d00461732029c00b126237ac014802d1ebe0bfc1238043288a014c0b981d51eaa3d8c2a083ef1eb64db47838f29225e07b420e834708e20002029c00b1dba196c01682ff1ec60b2c4a1404385fe00b42b7800a805b00b4005800d12620a0c8f38deb000211c47ad402d8036011400580431e3200b40208ef309e23aa4120805303aa141c98740538036011401680430c36010477984f11d52090402e8f2904b2182c324800b126237ac5a08edd12960b8c21f80e515420b2c1638f6306321d1c90f8ace805b010c01684211e52014c02e4065a87a0742029c23f220e002a016c00b126217340218f19008a00b40298507076a2214400800b087a01a2029c00100863d54213801b00863c640058b550a16148c7a68f63271e0f641a040438016010c8f38f5b0846107c005944500363d540008f29001600f47a685090aa6014c1a0811116b9014e00d8b7d153207ba022c84d1e320fd4021d0bd0017057400580411ebd002e0218d83001a010c33c861b1e3205746c1800b126a011476e829b1d52090c9874045808619e478c8e61001633e47b1400b8086208433c8f191cc23dec43d90b3008a0e7c0ae8d830056002c11f8bf100b2234414d8deb0b9a3b7410581050fbe13bc0388ec31e6e4d54029400b8086208433c8f191cc23dec44288011b06) (ReplayFast.packedGroup 6 0x106c39c857c809737946f4841b005637b416a93771baa0a6c6eb809f05ae091c62e8dda806700c46ed8de91bca047c7f581d910f6220447380331bda2214400881d2166057408384d51bca37a46ac849502563774024824d053636ac30a920d0422375424c82cd1bb101266f482431b9a011c0dc40339bca1b745b140319bca13d46ac80311bd2107c019403189ea35646f2803100021074019c8a11bb900c600d801101422d9200fcd59011e3732008c091003619dc01880330156012c2f7804f003e00446f682d50092000422d8275082a0f4c5a08de30a1a2e0c2a08dc71ab206dc0e24049809e00c405580111bda007c02584f5144210740d68de2802311cc0008033009e027c0188a21002213d432e91e707ea107402e4011806228842398001003e00cc027809f0156012c2f78049002213d432e91e7083a3a6c79580a51ca5012604f8f4f0e6219748f382431d42023c72c4011803e013c01880ab00960f5400891e71cc5007e019804f013e00c4055804b0bde19dc031847308ce00047988f5707a6197c7908f471e4618046be802900921974ab891e71d46396c07d8207050a3af4037801e80c702ac6f2404fa2b200c2025c03300620d4c1e98f4b1bd210cc7a991e71cbe00446c04033806219dc141800108e602ac22d83d31bc6479c6e38d590056379401f84d706e603bc6ee8dd71bda0b5c0dd40318062186c1418475000211cc0254031815600cc04f804f0cb600c2019c6770cba00cc32d944500c5013e6f3846f0002118c6ef865f1bba37a42f78d591bca45ec04f804f0a72091c39c81e11bc500ce0188099015600cc6f48de51ab2371c0528dcc8133186c14184750002012e04d846f1bcd00ce018917b048600cc29c80ab1ab2371c6f28de71b9a378c231846f0096377c000865f1bb900ce0558032806345ec27a808908e611ec0008d7f1cba3d44141841d1eb23c942f7809d00223bbc7a4865d0a7200cc23d8031014a3d42042c0ab013e0064002815f1bd23604014803f010a397c04c8f5908f606341c08ec1044a1e7204cc0851cbe027c32e8ea7048636040558de90132240c5108f531e9613d4025841d1e4d026604f865d1d4e011cab88279048602ac6f480291ec20064002815f08163cd41e98f531e96012c22a83a5020e20cc78284331db6200c04b8ec0810b479c7a98f61013e51147a58f590a26006400280ab1bd211ec32e8ea70486360404c8f3501663b6c9728f270cbe0214481830c8167360401481d5010a0eb479340ab80a655c2050c14d0d6e001204fc29122f6079c1a3933100c614ec0ae409d80521c5a04dc05308d5026632a85812756226446a85aa810b15142a0853b126213d4183841d000a018c00083470cba02146f68d851ec20c747554085926214ec2a08545060e018c1a3865d048613d41fa8507010a0b546f18de91b9a07c484a408589ea1074498853b0a8215141838063010a240c1f84085926214ec2a08545060e018c1a3865d09ea10740008005010a1adc6bd837d1d410216398854502be141c36e86fb122223ac1a384f50cba0fd420e82432baa0002031c005006613d40318de51bce378c6f4846f07aa02060008071883a3772031c00508f611ccaa98f491ea23d64000865f07aa3c92027cdd708f63bba019cded08f63d72018cdcd08f63a92013c005069e00c472680230bea0b6414d8dc7004e391c12182811cbe00ccab882930176013c0f5831d0002020403180710d0a462c47d865f10164a0a040c03f1c9a009c72f803108f613d472e841d23da0fa494b83d51cb101c66e3804703d617d492780638c9e195472a808522f6280c92d82f2806700c416c834f1c9a009c72f80230536391c30180051b8e090c7f584850065013e002803100460ac405d85f505b20a6c6e38e4703d6009c72f8603063a00042428243006600fc51083c301f6396420e81e1252d00ce0198e5108f21f12013c253224e009a021d267060e01d43e380710a0e55c4002803100860abc04b804f065645d2021d57100ea1f1c021801b010207f4ab8803300ea1f1c7f5804107760c1c39587d30e9e10ac068806313d21c54aac86ed026a27ca021c0430a99020600d9571008210bc1dd406380360eec03880630a9a3b1ca1390b901b2333413840438032001403180750086020429d9277013237b46f38de517221cc4aa28de88133026404d8f5d1ea21cc4aa28f588103006c1dd806300ea020455289e308f6026e21c85a68103509c1ab83d90089010e00d83bb00c601d429b85330086509c85c835707b20f8c1d740438062010c5529559013202042424071860e1e74236807524a601c4002809b076255c4492843881370a041d98465162101c66f68dd905b2499c6e34063a4ce16ccab8854e80c309fc1f5404180820572027d15305ae39446e388391c910106021804120ee01841b9801704a60064aa281c10daa01c414d80630a9a013a038c01b04a6181c51e864c809f0dcc00b8253003255140e08015009e109c038871516a901c600d80d900322bd4094844f09162aca031c01b009e094c00c860b0c8e153451e81a516a9018600d8373002e010c1298015002642e4030860b063e191a030c01b0de60d5c280944d07760bdc5e083aa808300c401382d92a8a09e41b9801700860a6c020804f04a600640198257050a)))) (q (q (ReplayFast.packedGroup 6 0xec148842108463dc402b8025206203641bd400380060054190800d14a6005402e8099089a2adc3e88e7b00662a0c0238c070396073c0628ac1259647a495a81190432095c5558aa305ce01d44714047889a2afc04a807513b500ce048844d00ba2adc73d887311fe21b443090ed10ea20440068a53002a08fc02a83f5000602644a289470d3622949748e091232329c12b85ef0c06011c044839701e2113404a837513b500560248abf143e01745668623224e23442268003060e022c02580750066276c04a8de91bb601c41b9910706ca00541b48ac28093029c89388d100aa000c183805f15822afc045804b00ee1dfc0248a3d01a1029e04c800080bf1204022400382ba017c1fa8d6f00ba02644a28947089a01d400189db159a1f340538ab71cf621d44368873102243b443088ff015208fc0558a830d36030c70492e91232329c9928fdd0c3e1874023809501e102ae054823f089a01740538ab71cf621d4408882500062b343e6807513b6017c1fa811f013225144a380ab15862afc00485a902ca0652055c44d00ba39ec43a881100ea276c09d813301562b041188abe81570174357822b157e08ec52940a9889a01d44ed95d9157e02540298dd6814f003460b8a5280bf35bc2268abd00be287c0018acd014e3bb487593d2814f2b34226807513b607d408f805d01322adc3e88e7b10ea21cc41288ff06f2525481e81490d262a0c09d81330456294c1b380a923b63f72001c05d023e01d44ed8003025e18dc3218a1f2bb200d403b80930d520dac0de85a115462aac55b87d105a5000e5c08ab7089a2af41c48002812f0034529408b80221c5203fc0530f8d019e0298292805320a42ab4019a786524c01b4017a53a4952009c0d3001b09e4891827924ce09e4006954502b9003613c807f001a0c6c108400d80fe09e4ab880190116003493382112266486c10b83270642004c00a8017210600a4156953f243609e4033923504e6508494e807d0bd2021c0224067a5964a8c153826d0bc61b9c06089cb22963154053402984f210047218c5b043e4a8a006c27900fe022c121957120fe006400280291fde51847f59077012e521400683b901ba221485c88010a9a019c06b80470cfa02e474b4097848601fc00c800504f255c401480bf01ba025caa88e67219a02ac23c8a4c81bb41dc7f58fef048641fc0028d3d01d20374755807313e6317206ec3b910fa23ac45d867d01ba4c3c22b8d8481d335b4272930f1d2502fea948f1b1ae63c5c728809726ee3b3a014c02900ff09e4a874029817e0fd46f28d7d005203a41e8800504fe3af47a982792ae23c4c04b839f0f323b5c43d820b24ce084472d824d020a01fc75140bf9bca09e4ab8907f017d03a66f293651e02001413d849b1d79039e0088346801b00346b840b9800a0a0405c8a4d1bd903869f08f0c81bb398c72f8a4d1ca102ae13c9545003d02a64ef844c811b0044854407f87ca011c0464009812a49ec0048c0680f721b443088751022229465380f11995012e0089276806701ec02585b3006a4a743c18791006601fc227917b00420e1c04d800080ff1114047800080f7012c2d98035253a1e0c3c880750b1e00cc3bb878d0e1a02ac05486e900f601fc4ba828a80ff25243b9946300021004050407ba69601ec06e842680974fcc3c8878d006a01fc94e85b901c2012c14940e1a7e600cc07080e581420002070c7910f1a04da03fc0330eee1e0c0e687091bfa065c03f404b80f6012a00dc01b06d9029e00d80a681bb006c13540d98036084a06bc01b1705035600d8a4481a7006c53d40cd803604b2064c01b0229030600d81a48177006c2f540b580360ce2059c01b1f5902ae00d8176814b006c5d240a18036045a04ec01b0731026e00d857e8133006c3a9408f80360d02040c01b034d01c600d8ae480df006c80d40638036101202ec01b1595016e00d8b1c809b006c54d403780362da2019c01b03fa01d401b804903621224019860900b6013201bc037033101363c8878d052655c4026405b80921e0c3c893f30b660082026c01b0856198a019c0750f06012454587910f1a17b48c184470096499c019815c8097039c14940498036122c0fe40338036014433181fd22b20342018c11d00ea006401d9267006a00c42a187910f0604f49ae929d052600840aa805b053e0aea018c01b00a200c401a80330e1a151424b403380a200c407c87090cb610ac1f680d7166d00c600c80310092012c3848bc10066499c0a981551ffe07445e6808305260134309807c8097006c1ee83ba8093006c0188545220e0f340fe9516806700c400d929b034500c601a9267007601d400c897503aa04f40a7935d253a0554086805b24b23f2c87d81e300fa518a00fcde51bd2356402580330486373402480a5100237b444289231bb600c40f38de3000a17bc00f872b0811012e2928ddb00220174025834680bb37a42928ddb03ce00142f785211bce149c6f68d59083600ac1218dcd009218d400f87f7014215b48598001266a01c4341404b8a4a19746ed4033803600cc6f18d59005637946f4804b00ba197401f853903ce375c5c183c1000a1ce412380a10bde385c040405d8dce37946ac841b1bb617cc02e8dd7102e093414d801325920c546ea810523220b3403e8dd880bb00ac0ec8881118e) (q (ReplayFast.packedGroup 6 0x462528013049a107400b802122f6004c00180291e421bdc1bf8079002244cc90d820d047e014c1fa853f14062c4400c82f306be21c443a886d01e6214c40880ad05be0b6c1f8806d0246007c0c2820b01122292010c01300a608fc001831b049a005c20e84a5090e00141fa8279001e057c013802b050a021401c8079002208fc1fa80450902280c588801900421cc4026803712c20e744af8adf0d36302c10e807a805747b478292971c9e52cc6b840219cb6379485b8ea31afa3af40158121043a081c4ad832c802f0934011401397aa008400b82430026008e038802c802f441c0018329224e10ac041805f05de0a6c029848722660174142805b00b2010c0118dfd03621c3415586e701a2005a02ec08300de00b2009c2950025003614a800c808f0a5402e4009808e0022034c29500d1020e14a815a81030a543da407f852a029203ecaf3001101c6965800880df47a4004406b8b0a002202fc2330011016e132800880b3098c0044043853a002201ec41d007a04cc016809d2536010c0e840518f2200d42a48dfd019601f4353802c809f051c5e08b20809b2c441ce92e9006d012e0708dda8093001c042404381060162020c0d1005900a601a8408804b014400391b50051008689380b28027012c0048013094a0d540618075004a03544e18a37054a0104012401381020002006c00d142204040258013001a010c9cf830700ea01348359133243601241ec80f7257e0d5c3d787bf010e10640108fda809300340508048809b0034021939f01420004016807507b2265c7d54043a4ce000c021800d060e00140ae8051009a10bc891802d02ea29ba009c307000a00341fa80130a0e35f4001804324ce057472d805100563d4c2f7802f009b013c537402f9ea635f4789824d06ba091475140138096004c0068075139a01e4004802f001a0c6c7768a5f00b629f2017c02f009a0bfc0018a5f14fa295460f8a74809b030c52f8a7d1b62295432c871325560b0a025d4f324ea003450840098012017c544400980d62a74001807500de0c3c1c48079009a012c224893f127a27445498e7b10ea20443e884b70012059473d8875102220941af87d1096e0254085800880df0fd402a406b871201bc224806b151901be02581011429017e006804b142a0c8460b8a4880b70c3c001404b847e084411f94f3009a2a4c012844903f212dc0258077069e480c43a8077069e01d402a844913a2017c91f404b80ea2744012844903f21f4450a800d28560e4c43a8811104a12dc000802d00aa0c1c04a80eb14922a740e5862306263ebc0258a950a4e147c0ca404186be000a01fc64317a900a602080028037006c0fd82150c86026a00dd56100360a34252800700520c1c01f80bb195a305c184403f9f5244fc1f84029800e1294213815d2ac201d404785e7000e0f6408984470886118401480a3285a2d542dd929d0ec1001e9ac805b182e13d48938643007e4d6420f842302ba51149ee806f1dda001c21b912d227d001e27a842326b205740008307083e023c0a580070a824302037c4f508464d6489380012ac2190c20f80cd061212843df824f192500fe01f821509ea45ec183805b007e019c20f84232ada511432d854104c2038c022405b89ea108c00680e480b304cc4f8403380223eda014d4b51ffd009601282fd005201ac5844029818e003452f82fd004a00a422c8b15018a01dc049834f06d616845778167013240ba014c003018e003452f8025145a0be458c80770d52024c1b58ad115de0c0c2128492804b0bf401281f5018d00960638b1f00de016c516862300fe2c5c17e8097004a467c0148b151c562414485891b10d62ed41e48c51222a52e43878032805301fc58b8b1f004a467c037805b145a188c17e809700aa4afc1ec948316221c3c56894b9108e2a243f084310052247c019c0910e7500a604a85a9104a204444f80eb08fa072c2928194804b016c5168b1f00fe2c5c4a982fd012e01541fa802516321c4402c8481014e1af4af286950d2e01c448f88bf102200cc588867b012a070c07584d9039e00a2038ca2d00b62c7c03f8b17004a2c64037862300e1029e0378623120a246c038405985fa2c5402c8b10804b2c7c17e805b00aa28b405389051216246c435802515a2520c62886111629029e02a8b1f145a016c04b8e2b162a520ca5c83291dd9024637c800280e302442c1404b80a6029c04580d100e2012c2d980a8814f108c6f4407f962200445888307014e16cc03f40a796220c1c053807f80ea01fc02540a7814e01545888097060e02bc000808b01561224038842a815f014c23640ab96220c1c04580a9a16a1142053c0970091026604a8b10812f016c17e84b71621024618880028113037c05781032575017e2d0809280bb036c5cc40598462204c7154049805a0002023c70919c5005600a80668067016405840258e260c2c3118770802b08341334003812e000c17f8c1700aa2adc22681f900ba1f4400a839110ea209455f800305fe00941ba836b13b62aac04a816705e9009602e8ab70fa22afc00182ff0132113403b83092856287c1148075150649cc4ed4015956e000c17f8099069e01dc184942b143e44a403a815d11c600ec00a8e1f22be08bc818401582ba0514a9a9199056e057408790372ac244a40a2800104aa) (ReplayFast.packedGroup 4 0x5584776848700a600cc12a823f07ea09e401080f90a8a002421580b701a20202010cef11dea027c5268ee2802f0574008c075090e004c1268053002200c4010951700020014031804905aa01cc00b831d1b090086243801102aa054c009824d0636000c11f8053004200a40338131005500a6009831b049a0044018802102aa0a1403e8029173208d40234029890e014c009831b049a0044002803102be0084106842b069e0a1400f811f04f2141c099807907ea00b45018b11090212248b080b501fa058c43a8685104a23cc47d8193107a220c797804a804300c424391e70f3a51148bd8031008a00f494d806526f10046009831b00a6121c0089517085a0234010802922f614fc1794029a2f61de43c280450e12013a010c48700a6004400080132a2e0014126800307ea003c031801785aa01cc0428731063a35f2008d1332436004c126831b041a000c11f8053090e0044215801f004200a494e870d037e4bac3739139067e2d4c00b8345017a1aaa00bc053090e0d3c1428785002e458403f4029849a08fc24380290057314c1a2402982de0142010c0531fd6121c0028013049a0c6c001823f07ea003c7f79077005e006485c854d019d007e020808a80333facaac8aa513e61bb4398860308f21f0200bc05300e201ac14280c90689))) (q (ReplayFast.packedGroup 3 0x1477180331d2a17dc689400f80a6003c004800b24f2001c01d82850006441c11f8487000a00fc00d8001084200740088ae9195a40dc8cc82fb01b20ad2008cd6f1dda3b8c01994970661003e0ae800b804a0026a798009025e002c390800880170574004831f1c26000c893921b085627a40098035224e10ac4f48243085e12940298feb07ea121c005872b00d2003c013854d002242e4376801913e64f341fd401380d60a1403b400980120bfc029848701ce10bc00f8e7c8023014c78282851e2e37a46c080611d8100260098011041a08fc02984870066005c03a8eed001225d4010814f038d00260088013002e) (q (ReplayFast.packedGroup 2 0x260008210800f0004ab74005800255c2001d267000301540058c1700060024005803f000a02ec000919915d10006004800b007e02ec0ae810f0002076c96940018012002c007803f0176121c002815d021e55845ea801502862a5c02b80cd00010016004800b17aa08fc243803f0176014c00383f51ade) (ReplayFast.packedGroup 0 0x240038003047e093400280550002008c217400380060572000c0010019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35581 : (runProg 6 (evenMask 217) (s35581,get4 s35581 0) p35581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h76 h82 h88 h90 h102 h108 h112 h114 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z7757,(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z5160 u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1825,Z6135,Z1825,Z1825⟩,⟨(R u49 Z2597 49),Z6990,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R Z5424 u90 90),Z1096,Z1096⟩,⟨Z1977,(R (R (R Z6382 u24 24) u88 88) u108 108),Z1977,Z1977⟩,⟨Z2776,Z7155,Z2776,Z2776⟩⟩,⟨⟨Z406,Z3826,Z406,Z406⟩,⟨Z1395,(R (R Z5694 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2133,Z6595,Z2133,Z2133⟩,⟨Z2989,(R (R (R Z7517 u24 24) u88 88) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z669,Z4784,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5845,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2300,(R (R (R Z6803 u24 24) u68 68) u88 88),Z2300,Z2300⟩,⟨(R u126 Z3214 126),Z7612,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R Z7789 u108 108),(R u65 Z30 65)⟩,⟨Z938,Z5235,Z938,Z938⟩,⟨Z1850,Z6236,Z1850,Z1850⟩,⟨Z2664,(R Z7011 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z272,Z3680,Z272,Z272⟩,⟨(R Z1176 u88 88),(R Z5511 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2028,(R (R Z6400 u24 24) u88 88),Z2028,Z2028⟩,⟨(R u127 Z2837 127),(R (R Z7314 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z465,Z3864,Z465,Z465⟩,⟨(R u76 Z1437 76),(R Z5753 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2149,Z6631,Z2149,Z2149⟩,⟨(R u127 Z3057 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z704,(R (R Z4855 u48 48) u112 112),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5955 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2348,(R (R Z6834 u68 68) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z7640,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z7828,Z88⟩,⟨Z978,(R (R Z5299 u48 48) u112 112),Z978,Z978⟩,⟨Z1897,(R (R Z6296 u24 24) u88 88),Z1897,Z1897⟩,⟨Z2692,Z7032,Z2692,Z2692⟩⟩,⟨⟨(R u15 Z305 15),Z3725,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5562 u48 48) u90 90) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2062,Z6492,Z2062,Z2062⟩,⟨Z2886,(R (R Z7408 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4356 u48 48) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1481,(R (R Z5783 u48 48) u112 112),Z1481,Z1481⟩,⟨Z2180,(R Z6676 u108 108),Z2180,Z2180⟩,⟨Z3099,(R (R Z7549 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z726 15),Z5060,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1760 u102 102),(R Z6016 u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6878 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z7688,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3589,Z7852,(R Z162 u12 12)⟩,⟨Z1051,(R Z5373 u102 102),Z1051,Z1051⟩,⟨Z1931,(R (R Z6354 u24 24) u88 88),Z1931,Z1931⟩,⟨(R u49 Z2719 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z360,Z3769,Z360,Z360⟩,⟨Z1341,(R (R Z5634 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2105,(R Z6551 u108 108),Z2105,Z2105⟩,⟨(R u49 Z2932 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4615 u102 102),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1514,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1514,Z1514⟩,⟨(R Z2236 u108 108),(R Z6729 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5128,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1800,(R Z6083 u108 108),Z1800,Z1800⟩,⟨(R u113 Z2530 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7732,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3376,(R Z7761 u108 108),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5179 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1829,Z6143,Z1829,Z1829⟩,⟨(R u113 Z2622 113),Z6995,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨(R u82 Z1109 82),(R (R Z5460 u48 48) u112 112),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2004,(R (R Z6387 u24 24) u88 88),Z2004,Z2004⟩,⟨(R u126 Z2781 126),Z7162,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R (R Z5713 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2137,Z6604,Z2137,Z2137⟩,⟨(R u126 Z2997 126),(R (R Z7521 u24 24) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z682,Z4791,Z682,Z682⟩,⟨Z1606,Z5855,Z1606,Z1606⟩,⟨Z2326,(R Z6810 u68 68),Z2326,Z2326⟩,⟨(R u126 Z3218 126),Z7619,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,Z7799,(R u1 Z36 1)⟩,⟨Z948,(R Z5259 u102 102),Z948,Z948⟩,⟨(R Z1867 u68 68),Z6256,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2670,(R Z7017 u108 108),Z2670,Z2670⟩⟩,⟨⟨Z281,Z3690,Z281,Z281⟩,⟨Z1235,(R Z5525 u90 90),Z1235,Z1235⟩,⟨Z2033,Z6423,Z2033,Z2033⟩,⟨(R u127 Z2847 127),(R (R Z7318 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z482 u12 12),Z3880,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1442 u90 90),(R (R (R Z5757 u48 48) u102 102) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2153,Z6643,Z2153,Z2153⟩,⟨Z3068,(R (R Z7537 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z710,Z4866,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2366,(R Z6846 u68 68),Z2366,Z2366⟩,⟨(R u63 Z3244 63),Z7645,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R Z7835 u108 108),(R u1 Z92 1)⟩,⟨(R Z995 u24 24),(R (R Z5323 u48 48) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1917,Z6316,Z1917,Z1917⟩,⟨(R Z2696 u114 114),(R (R Z7068 u24 24) u88 88),(R Z2696 u114 114),(R Z2696 u114 114)⟩⟩,⟨⟨(R u79 Z328 79),Z3732,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1291,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1291,Z1291⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z6515 u108 108),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2897,Z7445,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4408 u48 48) u90 90) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R Z5790 u102 102),Z1496,Z1496⟩,⟨(R Z2184 u108 108),(R Z6684 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3110,(R (R Z7553 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z731 15),Z5077,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z6031,Z1765,Z1765⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6896 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3262 127),Z7696,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3596,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1058,(R Z5382 u102 102),Z1058,Z1058⟩,⟨Z1935,(R (R Z6360 u24 24) u88 88),Z1935,Z1935⟩,⟨(R u113 Z2733 113),(R Z7102 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3793,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1369,(R (R Z5648 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2110,Z6559,Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4660 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1534,(R Z5814 u102 102),Z1534,Z1534⟩,⟨Z2241,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2241,Z2241⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7574,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5136,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1810,Z6095,Z1810,Z1810⟩,⟨(R u113 Z2535 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7740,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,Z7765,(R u1 Z18 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R Z5204 u48 48) u112 112),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1833,(R Z6151 u108 108),Z1833,Z1833⟩,⟨(R u113 Z2633 113),Z6999,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z258,Z3651,Z258,Z258⟩,⟨(R u82 Z1121 82),(R Z5476 u102 102),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2010,(R (R Z6391 u24 24) u88 88),Z2010,Z2010⟩,⟨(R (R Z2802 u102 102) u114 114),(R (R Z7293 u24 24) u88 88),(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩⟩,⟨⟨(R u65 Z441 65),Z3843,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1409,Z1409⟩,⟨Z2141,(R Z6612 u108 108),Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z691,(R (R Z4809 u48 48) u112 112),Z691,Z691⟩,⟨(R Z1630 u24 24),(R (R Z5864 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2338,(R Z6814 u68 68),Z2338,Z2338⟩,⟨(R u126 Z3222 126),(R Z7624 u108 108),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R Z7810 u108 108),(R u1 Z42 1)⟩,⟨Z952,Z5270,Z952,Z952⟩,⟨Z1871,(R Z6276 u108 108),Z1871,Z1871⟩,⟨Z2678,Z7024,Z2678,Z2678⟩⟩,⟨⟨Z290,Z3699,Z290,Z290⟩,⟨Z1259,(R Z5535 u90 90),Z1259,Z1259⟩,⟨Z2040,Z6443,Z2040,Z2040⟩,⟨Z2855,(R (R Z7399 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z486 76),Z3934,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1464,Z5763,Z1464,Z1464⟩,⟨Z2160,(R Z6656 u108 108),Z2160,Z2160⟩,⟨Z3085,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3085,Z3085⟩⟩,⟨⟨Z716,(R Z4873 u102 102),Z716,Z716⟩,⟨Z1723,(R Z5995 u68 68),Z1723,Z1723⟩,⟨(R (R Z2374 u48 48) u62 62),(R Z6861 u68 68),(R (R Z2374 u48 48) u62 62),(R (R Z2374 u48 48) u62 62)⟩,⟨(R u127 Z3250 127),Z7656,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,Z7842,(R u65 Z128 65)⟩,⟨Z1005,(R Z5333 u90 90),Z1005,Z1005⟩,⟨(R Z1922 u102 102),Z6328,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2701 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3743,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,(R (R Z5604 u48 48) u112 112),Z1298,Z1298⟩,⟨(R Z2081 u112 112),Z6527,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R Z2907 u88 88),(R (R Z7492 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),Z4516,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R Z5796 u102 102),Z1501,Z1501⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,⟨Z3119,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5098 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1787,(R (R Z6048 u24 24) u88 88),Z1787,Z1787⟩,⟨(R u49 Z2513 49),Z6925,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3273 63),Z7709,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3616,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1071 u81 81),(R Z5388 u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1939,(R (R Z6370 u24 24) u88 88),Z1939,Z1939⟩,⟨(R u113 Z2744 113),Z7118,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z383,Z3799,Z383,Z383⟩,⟨Z1377,Z5661,Z1377,Z1377⟩,⟨Z2116,Z6571,Z2116,Z2116⟩,⟨(R u113 Z2956 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4716 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u126 Z1541 126),(R (R Z5824 u48 48) u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2256,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2256,Z2256⟩,⟨(R u127 Z3165 127),Z7601,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5148 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1815,(R (R Z6114 u24 24) u88 88),Z1815,Z1815⟩,⟨(R u49 Z2543 49),Z6972,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z7744,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z7774,(R u65 Z23 65)⟩,⟨Z917,(R Z5224 u90 90),Z917,Z917⟩,⟨Z1837,Z6159,Z1837,Z1837⟩,⟨Z2645,Z7006,Z2645,Z2645⟩⟩,⟨⟨Z267,Z3666,Z267,Z267⟩,⟨(R Z1153 u24 24),(R (R Z5499 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2022,(R (R Z6395 u24 24) u88 88),Z2022,Z2022⟩,⟨(R u63 Z2814 63),(R (R Z7310 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1426 76),(R (R Z5739 u48 48) u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2145,Z6619,Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z695,(R (R (R Z4822 u48 48) u90 90) u112 112),Z695,Z695⟩,⟨(R Z1656 u88 88),Z5915,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2343,(R Z6820 u68 68),Z2343,Z2343⟩,⟨(R u126 Z3226 126),Z7629,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,Z7820,(R u65 Z68 65)⟩,⟨(R Z966 u81 81),(R Z5283 u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1892,Z6287,Z1892,Z1892⟩,⟨Z2682,(R Z7028 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R Z298 u102 102),Z3708,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1277,(R (R Z5542 u90 90) u102 102),Z1277,Z1277⟩,⟨Z2049,Z6459,Z2049,Z2049⟩,⟨(R Z2882 u24 24),(R (R Z7403 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4176 u48 48) u112 112),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1471,Z5771,Z1471,Z1471⟩,⟨Z2170,Z6667,Z2170,Z2170⟩,⟨Z3091,(R (R Z7545 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z720,(R (R Z4890 u48 48) u112 112),Z720,Z720⟩,⟨Z1736,(R Z6007 u68 68),Z1736,Z1736⟩,⟨(R u126 Z2393 126),(R Z6871 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u127 Z3254 127),Z7672,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z147,Z3579,(R Z7846 u108 108),Z147⟩,⟨Z1025,Z5356,Z1025,Z1025⟩,⟨Z1927,Z6343,Z1927,Z1927⟩,⟨(R u49 Z2712 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3756,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1307,Z5614,Z1307,Z1307⟩,⟨Z2086,Z6540,Z2086,Z2086⟩,⟨(R Z2911 u88 88),(R (R Z7497 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4593 u102 102),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1506,(R Z5800 u102 102),Z1506,Z1506⟩,⟨Z2229,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2229,Z2229⟩,⟨(R Z3123 u108 108),(R (R Z7561 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5108 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,Z6067,Z1796,Z1796⟩,⟨(R u49 Z2518 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z7724 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,(R (R Z5408 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1943,(R (R Z6374 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2763,(R Z7132 u108 108),Z2763,Z2763⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3814,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1390,Z5669,Z1390,Z1390⟩,⟨Z2125,(R Z6584 u108 108),Z2125,Z2125⟩,⟨Z2981,(R (R Z7513 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4764 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5833 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2266 u12 12),(R (R (R Z6799 u24 24) u68 68) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3210 126),(R Z7607 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u15 Z766 15),Z5155,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1820,Z6120,Z1820,Z1820⟩,⟨(R u49 Z2549 49),Z6978,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7751,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,Z7758,(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1826,Z6136,Z1826,Z1826⟩,⟨(R u49 Z2598 49),Z6992,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3639,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5427 u48 48) u90 90) u112 112),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1978,(R (R (R Z6383 u24 24) u88 88) u108 108),Z1978,Z1978⟩,⟨(R Z2777 u62 62),(R Z7158 u108 108),(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,(R (R Z5698 u48 48) u112 112),Z1396,Z1396⟩,⟨Z2134,Z6596,Z2134,Z2134⟩,⟨(R Z2990 u62 62),(R (R Z7518 u24 24) u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z671,(R Z4785 u90 90),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5847 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2318,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2318,Z2318⟩,⟨(R u126 Z3215 126),(R Z7613 u108 108),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z7791,(R u65 Z32 65)⟩,⟨Z940,Z5236,Z940,Z940⟩,⟨Z1856,(R (R Z6238 u24 24) u88 88),Z1856,Z1856⟩,⟨Z2665,Z7012,Z2665,Z2665⟩⟩,⟨⟨Z273,Z3683,Z273,Z273⟩,⟨(R Z1177 u88 88),(R (R (R Z5517 u48 48) u90 90) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2029,Z6407,Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,⟨Z1438,(R Z5754 u102 102),Z1438,Z1438⟩,⟨Z2150,(R Z6635 u108 108),Z2150,Z2150⟩,⟨(R u127 Z3061 127),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z705,(R Z4859 u102 102),Z705,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5959 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2353,(R Z6836 u68 68),Z2353,Z2353⟩,⟨(R u63 Z3235 63),Z7641,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z7830,(R u1 Z89 1)⟩,⟨Z979,(R (R Z5303 u48 48) u112 112),Z979,Z979⟩,⟨Z1911,Z6300,Z1911,Z1911⟩,⟨Z2693,Z7034,Z2693,Z2693⟩⟩,⟨⟨(R u15 Z308 15),Z3726,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5568 u48 48) u90 90) u112 112),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2063,Z6495,Z2063,Z2063⟩,⟨Z2888,(R (R Z7409 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4384 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1491,(R (R Z5784 u48 48) u112 112),Z1491,Z1491⟩,⟨Z2181,(R Z6679 u108 108),Z2181,Z2181⟩,⟨Z3101,(R (R Z7550 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5069 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6019 u68 68),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6881 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z7691,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3591,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1052,Z5375,Z1052,Z1052⟩,⟨Z1932,(R (R Z6357 u24 24) u88 88),Z1932,Z1932⟩,⟨(R u113 Z2727 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z364,Z3771,Z364,Z364⟩,⟨Z1343,(R (R Z5639 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2107,(R Z6552 u108 108),Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z618,(R (R Z4636 u48 48) u112 112),Z618,Z618⟩,⟨Z1517,(R Z5809 u102 102),Z1517,Z1517⟩,⟨(R Z2237 u108 108),(R (R (R Z6734 u24 24) u68 68) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7566 u24 24) u88 88),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5129 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1801,Z6086,Z1801,Z1801⟩,⟨(R u113 Z2531 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z7733,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z7762 u108 108),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5183 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1830,Z6144,Z1830,Z1830⟩,⟨(R u113 Z2623 113),(R Z6996 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z249,Z3645,Z249,Z249⟩,⟨Z1112,Z5466,Z1112,Z1112⟩,⟨Z2006,(R (R Z6388 u24 24) u88 88),Z2006,Z2006⟩,⟨Z2783,(R Z7165 u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),Z3831,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z5714,Z1403,Z1403⟩,⟨Z2138,Z6607,Z2138,Z2138⟩,⟨(R u126 Z3003 126),(R (R Z7522 u24 24) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨Z688,Z4792,Z688,Z688⟩,⟨(R Z1627 u24 24),(R (R Z5857 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2327,(R Z6811 u68 68),Z2327,Z2327⟩,⟨(R u126 Z3219 126),Z7620,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7800,(R u1 Z37 1)⟩,⟨Z949,Z5261,Z949,Z949⟩,⟨(R (R Z1868 u68 68) u108 108),Z6259,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2671,Z7018,Z2671,Z2671⟩⟩,⟨⟨Z284,Z3691,Z284,Z284⟩,⟨Z1236,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1236,Z1236⟩,⟨Z2034,(R Z6431 u108 108),Z2034,Z2034⟩,⟨(R u127 Z2849 127),(R (R Z7319 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z483 u12 12),Z3881,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1447,(R Z5758 u102 102),Z1447,Z1447⟩,⟨Z2154,Z6647,Z2154,Z2154⟩,⟨Z3071,(R (R Z7538 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z712,(R Z4868 u102 102),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5987 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2369 u48 48) u62 62),(R (R Z6851 u68 68) u108 108),(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,⟨(R u63 Z3247 63),Z7648,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R Z7836 u108 108),(R u1 Z104 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5328 u90 90),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z1918 u102 102),Z6319,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2697 u114 114),(R (R Z7082 u24 24) u88 88),(R Z2697 u114 114),(R Z2697 u114 114)⟩⟩,⟨⟨(R u79 Z331 79),Z3733,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1292,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1292,Z1292⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6516 u108 108),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2899,(R (R Z7489 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z551 79),Z4432,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R Z5791 u102 102),Z1497,Z1497⟩,⟨(R Z2185 u108 108),(R Z6688 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3112,(R (R Z7554 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z732 15),Z5078,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,Z6043,Z1770,Z1770⟩,⟨(R u49 Z2509 49),Z6898,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),Z7697,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3613,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1059,(R Z5383 u102 102),Z1059,Z1059⟩,⟨Z1936,(R (R Z6362 u24 24) u88 88),Z1936,Z1936⟩,⟨(R u113 Z2738 113),Z7103,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3794,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1370,Z5653,Z1370,Z1370⟩,⟨Z2112,Z6563,Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4680 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u126 Z1535 126),Z5818,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2244,(R Z6780 u68 68),Z2244,Z2244⟩,⟨(R u127 Z3162 127),Z7581,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5138,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1812,Z6108,Z1812,Z1812⟩,⟨(R u113 Z2537 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7741,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,Z7766,(R u65 Z19 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),Z5212,(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z1834,(R Z6152 u108 108),Z1834,Z1834⟩,⟨(R u113 Z2634 113),Z7000,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3661,Z261,Z261⟩,⟨(R Z1126 u88 88),(R (R (R Z5477 u48 48) u102 102) u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2015,(R (R Z6392 u24 24) u88 88),Z2015,Z2015⟩,⟨Z2806,(R (R Z7307 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z5723 u102 102),Z1412,Z1412⟩,⟨Z2142,Z6614,Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z692,(R Z4816 u90 90),Z692,Z692⟩,⟨(R Z1631 u24 24),(R (R Z5869 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2339,(R Z6815 u68 68),Z2339,Z2339⟩,⟨(R u126 Z3223 126),(R Z7625 u108 108),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R Z7811 u108 108),(R u1 Z44 1)⟩,⟨Z961,(R (R Z5273 u48 48) u112 112),Z961,Z961⟩,⟨Z1873,Z6279,Z1873,Z1873⟩,⟨Z2679,Z7025,Z2679,Z2679⟩⟩,⟨⟨(R Z295 u102 102),Z3701,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1260,(R Z5536 u90 90),Z1260,Z1260⟩,⟨Z2042,Z6444,Z2042,Z2042⟩,⟨Z2859,(R (R Z7400 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4036 u48 48) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1465,(R (R Z5764 u48 48) u112 112),Z1465,Z1465⟩,⟨Z2167,Z6659,Z2167,Z2167⟩,⟨Z3086,(R (R Z7542 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z717,(R Z4874 u102 102),Z717,Z717⟩,⟨Z1733,(R Z5999 u68 68),Z1733,Z1733⟩,⟨(R u126 Z2380 126),(R (R Z6864 u68 68) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u127 Z3251 127),Z7665,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R Z7843 u108 108),(R u65 Z129 65)⟩,⟨(R u82 Z1011 82),(R (R (R Z5336 u48 48) u90 90) u112 112),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1923,(R Z6331 u108 108),Z1923,Z1923⟩,⟨(R u49 Z2705 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3745,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,Z5606,Z1300,Z1300⟩,⟨(R (R Z2082 u102 102) u112 112),Z6535,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R Z2908 u88 88),(R (R Z7494 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4537 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1502,(R Z5797 u102 102),Z1502,Z1502⟩,⟨Z2191,Z6700,Z2191,Z2191⟩,⟨(R Z3120 u108 108),(R (R (R Z7558 u24 24) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z739 15),(R Z5103 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1788,Z6051,Z1788,Z1788⟩,⟨(R u49 Z2514 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7713 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3617,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u81 81),(R (R Z5393 u48 48) u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1940,(R (R Z6371 u24 24) u88 88),Z1940,Z1940⟩,⟨(R u113 Z2745 113),(R Z7123 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z394,Z3810,Z394,Z394⟩,⟨Z1382,(R Z5663 u102 102),Z1382,Z1382⟩,⟨Z2119,Z6572,Z2119,Z2119⟩,⟨(R u113 Z2958 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4754 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u126 Z1542 126),Z5826,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2263 u48 48),(R (R (R Z6796 u24 24) u68 68) u88 88),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3166 127),Z7602,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5150,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R (R Z6115 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u49 Z2544 49),Z6973,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3331,Z7746,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R Z7777 u108 108),(R u65 Z24 65)⟩,⟨Z922,(R Z5225 u90 90),Z922,Z922⟩,⟨Z1838,Z6163,Z1838,Z1838⟩,⟨Z2647,Z7007,Z2647,Z2647⟩⟩,⟨⟨Z268,Z3668,Z268,Z268⟩,⟨(R Z1154 u24 24),(R (R Z5503 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2024,(R (R Z6396 u24 24) u88 88),Z2024,Z2024⟩,⟨(R u63 Z2815 63),(R (R Z7311 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3860,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1428 76),(R (R Z5743 u48 48) u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2146,Z6623,Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z696,Z4828,Z696,Z696⟩,⟨(R Z1657 u88 88),(R Z5935 u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2344,(R Z6825 u68 68),Z2344,Z2344⟩,⟨(R u126 Z3227 126),Z7634,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3519,(R Z7824 u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z967 u81 81),Z5285,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1893,Z6288,Z1893,Z1893⟩,⟨Z2683,(R Z7029 u108 108),Z2683,Z2683⟩⟩,⟨⟨(R Z299 u102 102),Z3718,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1280,(R Z5544 u90 90),Z1280,Z1280⟩,⟨(R Z2051 u48 48),Z6463,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z2883 u24 24),(R (R Z7404 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4240 u48 48) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1478,Z5774,Z1478,Z1478⟩,⟨Z2171,Z6668,Z2171,Z2171⟩,⟨Z3093,(R (R Z7546 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z721,(R (R Z4894 u48 48) u112 112),Z721,Z721⟩,⟨Z1737,(R (R Z6011 u68 68) u108 108),Z1737,Z1737⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6872 u68 68),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3255 127),Z7674,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z153,Z3581,(R Z7847 u108 108),Z153⟩,⟨Z1044,Z5363,Z1044,Z1044⟩,⟨Z1928,Z6344,Z1928,Z1928⟩,⟨(R u49 Z2713 49),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z349,Z3763,Z349,Z349⟩,⟨(R Z1310 u18 18),Z5615,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2095,Z6543,Z2095,Z2095⟩,⟨Z2912,(R (R Z7498 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R (R Z4607 u48 48) u102 102) u112 112),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1508,(R Z5802 u102 102),Z1508,Z1508⟩,⟨Z2230,(R Z6721 u68 68),Z2230,Z2230⟩,⟨Z3124,(R (R Z7562 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1797,Z6071,Z1797,Z1797⟩,⟨(R u49 Z2521 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3297 127),(R Z7726 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1084,(R (R Z5412 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1944,(R (R Z6375 u24 24) u88 88),Z1944,Z1944⟩,⟨Z2765,Z7133,Z2765,Z2765⟩⟩,⟨⟨(R Z403 u88 88),Z3816,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1392,(R Z5673 u102 102),Z1392,Z1392⟩,⟨Z2128,Z6587,Z2128,Z2128⟩,⟨(R Z2986 u62 62),(R (R Z7514 u24 24) u88 88),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 Z658 79),Z4766,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5838,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R (R Z6800 u24 24) u68 68) u88 88),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u126 Z3211 126),Z7608,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5157 u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1821,Z6127,Z1821,Z1821⟩,⟨Z2594,Z6980,Z2594,Z2594⟩,⟨Z3353,Z7752,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R Z7759 u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R (R Z5168 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1827,Z6139,Z1827,Z1827⟩,⟨(R u49 Z2610 49),Z6993,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1107 82),(R (R Z5450 u48 48) u112 112),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2001,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2001,Z2001⟩,⟨(R Z2778 u62 62),Z7159,(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),Z3828,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R Z5708 u102 102),Z1398,Z1398⟩,⟨Z2135,Z6600,Z2135,Z2135⟩,⟨(R Z2991 u62 62),(R (R Z7519 u24 24) u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z676,Z4788,Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5848 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2319,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2319,Z2319⟩,⟨(R u126 Z3216 126),Z7614,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3456,Z7795,(R (R u65 Z34 65) u81 81)⟩,⟨Z941,Z5245,Z941,Z941⟩,⟨(R Z1865 u108 108),(R (R Z6239 u24 24) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2666,Z7013,Z2666,Z2666⟩⟩,⟨⟨Z275,Z3686,Z275,Z275⟩,⟨(R Z1179 u88 88),(R Z5521 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2030,Z6412,Z2030,Z2030⟩,⟨(R u127 Z2841 127),(R (R Z7316 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,⟨(R u76 Z1439 76),(R Z5755 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2151,Z6638,Z2151,Z2151⟩,⟨(R u127 Z3062 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z706,Z4861,Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5960 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2355,(R Z6840 u68 68),Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z7643,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,Z7831,(R u1 Z90 1)⟩,⟨Z980,(R (R Z5307 u48 48) u112 112),Z980,Z980⟩,⟨Z1912,Z6311,Z1912,Z1912⟩,⟨(R Z2694 u114 114),Z7036,(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨(R u15 Z309 15),Z3727,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),(R Z5569 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2066,Z6503,Z2066,Z2066⟩,⟨Z2891,(R (R Z7410 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4405 u48 48) u90 90) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,Z5786,Z1494,Z1494⟩,⟨Z2182,(R Z6680 u108 108),Z2182,Z2182⟩,⟨Z3106,(R (R Z7551 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z728 15),(R Z5074 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u114 114),(R Z6023 u68 68),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6882 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7692 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z164,Z3593,Z164,Z164⟩,⟨Z1053,Z5376,Z1053,Z1053⟩,⟨Z1933,(R (R Z6358 u24 24) u88 88),Z1933,Z1933⟩,⟨(R u113 Z2731 113),Z7100,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z366,Z3773,Z366,Z366⟩,⟨Z1364,(R (R Z5643 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2108,Z6555,Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4657 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1528,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1528,Z1528⟩,⟨(R Z2238 u108 108),(R Z6745 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7567,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5131,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z6087,Z1808,Z1808⟩,⟨(R u113 Z2532 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,(R Z7736 u108 108),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,Z7763,(R u1 Z9 1)⟩,⟨(R u82 Z902 82),(R (R Z5188 u48 48) u112 112),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1831,Z6147,Z1831,Z1831⟩,⟨(R u113 Z2624 113),Z6997,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z250,Z3647,Z250,Z250⟩,⟨(R u82 Z1119 82),(R (R Z5469 u48 48) u112 112),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2007,(R (R Z6389 u24 24) u88 88),Z2007,Z2007⟩,⟨(R u126 Z2788 126),Z7167,(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R u65 Z437 65),Z3832,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1405,Z5715,Z1405,Z1405⟩,⟨Z2139,Z6608,Z2139,Z2139⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z7523 u24 24) u88 88),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨Z689,(R (R Z4795 u48 48) u112 112),Z689,Z689⟩,⟨(R Z1628 u24 24),(R (R Z5858 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2329,(R Z6812 u68 68),Z2329,Z2329⟩,⟨(R u126 Z3220 126),Z7622,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7801,(R u1 Z39 1)⟩,⟨Z950,(R (R Z5264 u48 48) u112 112),Z950,Z950⟩,⟨(R (R Z1869 u68 68) u108 108),Z6260,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2672,Z7019,Z2672,Z2672⟩⟩,⟨⟨Z285,Z3692,Z285,Z285⟩,⟨Z1241,(R Z5532 u90 90),Z1241,Z1241⟩,⟨Z2036,(R Z6432 u108 108),Z2036,Z2036⟩,⟨(R u127 Z2850 127),Z7368,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,⟨Z1452,(R Z5759 u102 102),Z1452,Z1452⟩,⟨Z2155,(R Z6654 u108 108),Z2155,Z2155⟩,⟨Z3073,(R (R Z7539 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z714,(R Z4869 u102 102),Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5991 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2370 u48 48),(R Z6853 u68 68),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3248 127),Z7650,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,Z7837,(R u65 Z126 65)⟩,⟨(R u82 Z998 82),(R Z5329 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1919 u102 102),Z6320,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2699 u114 114),(R (R Z7083 u24 24) u88 88),(R Z2699 u114 114),(R Z2699 u114 114)⟩⟩,⟨⟨(R u79 Z334 79),Z3735,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1294,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1294,Z1294⟩,⟨(R Z2079 u102 102),Z6519,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2902,(R (R Z7490 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4456 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1499,Z1499⟩,⟨(R Z2186 u108 108),Z6691,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3115,(R (R Z7555 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5084 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1783,(R (R Z6046 u24 24) u88 88),Z1783,Z1783⟩,⟨(R u49 Z2510 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7702,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z194,Z3614,Z194,Z194⟩,⟨Z1064,(R Z5384 u102 102),Z1064,Z1064⟩,⟨Z1937,(R (R Z6363 u24 24) u88 88),Z1937,Z1937⟩,⟨(R u113 Z2739 113),Z7104,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3795,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1371,Z5656,Z1371,Z1371⟩,⟨Z2113,Z6564,Z2113,Z2113⟩,⟨(R u113 Z2953 113),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4696 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u126 Z1536 126),(R (R Z5819 u48 48) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2245,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2245,Z2245⟩,⟨(R u127 Z3163 127),Z7597,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5141,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1813,Z6111,Z1813,Z1813⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z6958 u24 24) u88 88),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3326,Z7742,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z7767,(R u65 Z20 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R Z5218 u48 48) u112 112),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z1835,Z6155,Z1835,Z1835⟩,⟨(R u113 Z2635 113),Z7001,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3663,Z262,Z262⟩,⟨Z1129,(R (R Z5490 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2016,(R (R Z6393 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u63 Z2808 63),(R (R Z7308 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1418 u12 12),(R (R Z5728 u48 48) u112 112),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2143,Z6615,Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z693,(R (R Z4817 u90 90) u102 102),Z693,Z693⟩,⟨(R Z1653 u88 88),Z5883,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2340,(R Z6817 u68 68),Z2340,Z2340⟩,⟨(R u126 Z3224 126),(R Z7626 u108 108),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3510,Z7813,(R u65 Z66 65)⟩,⟨(R Z964 u81 81),Z5275,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1880,Z6280,Z1880,Z1880⟩,⟨Z2680,Z7026,Z2680,Z2680⟩⟩,⟨⟨(R Z296 u102 102),Z3703,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1273,(R Z5537 u90 90),Z1273,Z1273⟩,⟨Z2043,Z6448,Z2043,Z2043⟩,⟨Z2860,(R (R Z7401 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z492,Z4152,Z492,Z492⟩,⟨Z1468,Z5769,Z1468,Z1468⟩,⟨Z2168,Z6660,Z2168,Z2168⟩,⟨Z3087,(R (R Z7543 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z718,(R (R Z4879 u48 48) u112 112),Z718,Z718⟩,⟨Z1734,(R Z6000 u68 68),Z1734,Z1734⟩,⟨Z2381,(R Z6866 u68 68),Z2381,Z2381⟩,⟨(R u127 Z3252 127),Z7667,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R Z7844 u108 108),(R u65 Z130 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5348 u48 48) u112 112),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1925,(R Z6332 u108 108),Z1925,Z1925⟩,⟨(R u49 Z2706 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3746,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,Z5610,Z1301,Z1301⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨(R Z2909 u88 88),(R (R Z7495 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4540 u48 48) u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1503,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1503,Z1503⟩,⟨Z2212,Z6703,Z2212,Z2212⟩,⟨(R Z3121 u108 108),(R (R (R Z7559 u24 24) u88 88) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5104 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1789,Z6059,Z1789,Z1789⟩,⟨(R u49 Z2515 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7715,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u81 81),(R (R Z5399 u48 48) u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1941,(R (R Z6372 u24 24) u88 88),Z1941,Z1941⟩,⟨Z2750,Z7127,Z2750,Z2750⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3811,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1388,Z5665,Z1388,Z1388⟩,⟨Z2121,Z6579,Z2121,Z2121⟩,⟨Z2961,(R (R Z7511 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z648 79),Z4758,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u126 Z1546 126),(R (R Z5828 u48 48) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R (R Z6797 u24 24) u68 68) u88 88),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u126 Z3208 126),Z7604,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5153 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R (R Z6116 u24 24) u88 88),Z1818,Z1818⟩,⟨(R u49 Z2546 49),Z6974,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3341,(R Z7749 u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,Z7784,(R u65 Z25 65)⟩,⟨Z934,(R (R Z5226 u90 90) u102 102),Z934,Z934⟩,⟨Z1845,Z6164,Z1845,Z1845⟩,⟨Z2652,Z7009,Z2652,Z2652⟩⟩,⟨⟨Z270,Z3672,Z270,Z270⟩,⟨Z1168,(R (R Z5504 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2025,(R (R Z6398 u24 24) u88 88),Z2025,Z2025⟩,⟨(R u63 Z2826 63),(R (R Z7312 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1429,(R (R Z5747 u48 48) u112 112),Z1429,Z1429⟩,⟨Z2147,Z6624,Z2147,Z2147⟩,⟨(R u127 Z3051 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z697,(R (R Z4834 u48 48) u112 112),Z697,Z697⟩,⟨Z1659,Z5943,Z1659,Z1659⟩,⟨Z2345,(R Z6829 u68 68),Z2345,Z2345⟩,⟨(R u126 Z3228 126),Z7636,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7825 u108 108),(R u65 Z70 65)⟩,⟨(R Z969 u81 81),(R (R Z5288 u48 48) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1894,Z6292,Z1894,Z1894⟩,⟨Z2690,(R Z7030 u108 108),Z2690,Z2690⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5547 u48 48) u90 90) u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2052 u48 48),(R Z6475 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2884 u24 24),(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4353 u48 48) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R (R Z5775 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2172,Z6672,Z2172,Z2172⟩,⟨Z3094,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3094,Z3094⟩⟩,⟨⟨Z722,(R (R Z4898 u48 48) u112 112),Z722,Z722⟩,⟨Z1753,(R (R Z6012 u68 68) u108 108),Z1753,Z1753⟩,⟨Z2401,(R (R Z6875 u68 68) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z7682,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z154,Z3586,(R Z7848 u108 108),Z154⟩,⟨Z1046,Z5366,Z1046,Z1046⟩,⟨Z1929,Z6348,Z1929,Z1929⟩,⟨(R u49 Z2717 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,⟨Z1311,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1311,Z1311⟩,⟨Z2096,Z6547,Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R (R Z4608 u48 48) u102 102) u112 112),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1511,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1511,Z1511⟩,⟨Z2231,(R Z6723 u68 68),Z2231,Z2231⟩,⟨(R u63 Z3137 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5123 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1798,Z6075,Z1798,Z1798⟩,⟨(R u49 Z2522 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3299 127),Z7727,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1085,(R (R Z5413 u48 48) u112 112),Z1085,Z1085⟩,⟨Z1946,(R (R Z6379 u24 24) u88 88),Z1946,Z1946⟩,⟨Z2769,Z7135,Z2769,Z2769⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3817,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1393,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1393,Z1393⟩,⟨Z2130,Z6588,Z2130,Z2130⟩,⟨(R Z2987 u62 62),(R (R Z7515 u24 24) u88 88),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u79 Z659 79),Z4777,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5839 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2268 u12 12) u48 48),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u126 Z3212 126),Z7609,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z786 79),(R Z5158 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,Z6131,Z1822,Z1822⟩,⟨(R u49 Z2595 49),Z6983,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3355,(R Z7754 u108 108),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R Z7760 u108 108),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5174 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,Z6140,Z1828,Z1828⟩,⟨(R u113 Z2621 113),Z6994,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z244,Z3642,Z244,Z244⟩,⟨(R u82 Z1108 82),Z5454,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2002,(R (R Z6386 u24 24) u88 88),Z2002,Z2002⟩,⟨(R Z2779 u62 62),Z7161,(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨(R u1 Z415 1),Z3829,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,Z5710,Z1399,Z1399⟩,⟨Z2136,Z6603,Z2136,Z2136⟩,⟨(R u126 Z2992 126),(R (R Z7520 u24 24) u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z677,Z4789,Z677,Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5853 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2321,(R Z6809 u68 68),Z2321,Z2321⟩,⟨(R u126 Z3217 126),Z7617,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R Z7798 u108 108),Z35⟩,⟨Z943,Z5258,Z943,Z943⟩,⟨(R (R Z1866 u68 68) u108 108),Z6255,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2668,Z7014,Z2668,Z2668⟩⟩,⟨⟨Z276,Z3689,Z276,Z276⟩,⟨(R Z1180 u88 88),(R Z5522 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2031,Z6420,Z2031,Z2031⟩,⟨(R u127 Z2846 127),(R (R Z7317 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z481 u12 12),Z3875,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1440 76),(R Z5756 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2152,Z6639,Z2152,Z2152⟩,⟨(R u127 Z3063 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z708,(R (R Z4864 u48 48) u112 112),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2357,(R (R Z6843 u68 68) u108 108),Z2357,Z2357⟩,⟨(R u63 Z3241 63),Z7644,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R Z7833 u108 108),(R u1 Z91 1)⟩,⟨Z990,(R (R Z5308 u48 48) u112 112),Z990,Z990⟩,⟨Z1913,Z6312,Z1913,Z1913⟩,⟨(R Z2695 u114 114),(R (R Z7054 u24 24) u88 88),(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R u15 Z320 15),Z3729,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1289,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1289,Z1289⟩,⟨Z2075,Z6507,Z2075,Z2075⟩,⟨Z2896,(R Z7418 u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4407 u48 48) u90 90) u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,(R Z5789 u102 102),Z1495,Z1495⟩,⟨(R Z2183 u108 108),(R Z6683 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3108,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z730 15),Z5076,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6028 u68 68),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6887 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z7694,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3595,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1057,(R (R Z5378 u48 48) u112 112),Z1057,Z1057⟩,⟨Z1934,(R (R Z6359 u24 24) u88 88),Z1934,Z1934⟩,⟨(R u113 Z2732 113),Z7101,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z375,Z3774,Z375,Z375⟩,⟨Z1366,(R (R Z5647 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2109,Z6556,Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4659 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u126 Z1530 126),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2240 u108 108),(R (R (R Z6765 u24 24) u68 68) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7571,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5134 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z6091,Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z7739,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3395,Z7764,(R u1 Z12 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z5198,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1832,Z6148,Z1832,Z1832⟩,⟨(R u113 Z2632 113),Z6998,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z251,Z3649,Z251,Z251⟩,⟨(R u82 Z1120 82),Z5471,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2009,(R (R Z6390 u24 24) u88 88),Z2009,Z2009⟩,⟨(R u126 Z2794 126),Z7169,(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R Z5718 u102 102),Z1407,Z1407⟩,⟨Z2140,(R Z6611 u108 108),Z2140,Z2140⟩,⟨Z3018,(R (R Z7524 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z690,Z4797,Z690,Z690⟩,⟨Z1629,(R (R Z5863 u48 48) u112 112),Z1629,Z1629⟩,⟨Z2330,(R (R Z6813 u68 68) u108 108),Z2330,Z2330⟩,⟨(R u126 Z3221 126),(R Z7623 u108 108),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,Z7806,(R u1 Z40 1)⟩,⟨Z951,Z5266,Z951,Z951⟩,⟨(R (R Z1870 u68 68) u108 108),Z6263,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2673,Z7020,Z2673,Z2673⟩⟩,⟨⟨Z287,Z3697,Z287,Z287⟩,⟨Z1254,(R (R Z5533 u90 90) u102 102),Z1254,Z1254⟩,⟨Z2037,Z6436,Z2037,Z2037⟩,⟨(R u127 Z2852 127),(R (R Z7398 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z485 u12 12),Z3886,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1454,Z5761,Z1454,Z1454⟩,⟨Z2156,(R Z6655 u108 108),Z2156,Z2156⟩,⟨Z3079,(R (R Z7540 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z715,(R (R (R Z4872 u48 48) u102 102) u112 112),Z715,Z715⟩,⟨Z1712,(R Z5992 u68 68),Z1712,Z1712⟩,⟨(R (R Z2371 u48 48) u62 62),(R Z6854 u68 68),(R (R Z2371 u48 48) u62 62),(R (R Z2371 u48 48) u62 62)⟩,⟨(R u127 Z3249 127),Z7653,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,Z7839,(R u65 Z127 65)⟩,⟨(R u82 Z1000 82),(R (R Z5331 u90 90) u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1920 u102 102),Z6323,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,(R (R Z7084 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3742,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1295,Z5598,Z1295,Z1295⟩,⟨(R (R Z2080 u102 102) u112 112),Z6523,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2906,(R (R Z7491 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4500 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z5793 u102 102),Z1500,Z1500⟩,⟨(R Z2188 u108 108),Z6695,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3118 u108 108),(R (R Z7556 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z735 15),Z5092,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1786,(R (R Z6047 u24 24) u88 88),Z1786,Z1786⟩,⟨(R u49 Z2511 49),Z6923,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z7706,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3615,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1070 u81 81),(R (R (R Z5386 u48 48) u102 102) u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1938,(R (R Z6364 u24 24) u88 88),Z1938,Z1938⟩,⟨(R u113 Z2743 113),Z7106,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3797,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1376,(R (R Z5659 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2115,Z6568,Z2115,Z2115⟩,⟨(R u113 Z2955 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4712 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1540,Z5823,Z1540,Z1540⟩,⟨Z2250,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2250,Z2250⟩,⟨(R u127 Z3164 127),(R Z7600 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5144 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,Z6112,Z1814,Z1814⟩,⟨(R u49 Z2542 49),Z6969,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7743 u108 108),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z7768,(R u65 Z21 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R Z5222 u90 90),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z1836,Z6156,Z1836,Z1836⟩,⟨(R u113 Z2636 113),Z7002,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z263,Z3665,Z263,Z263⟩,⟨Z1141,(R (R Z5495 u48 48) u112 112),Z1141,Z1141⟩,⟨Z2019,(R (R Z6394 u24 24) u88 88),Z2019,Z2019⟩,⟨(R u63 Z2811 63),(R (R Z7309 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3849,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1425,(R (R Z5734 u48 48) u112 112),Z1425,Z1425⟩,⟨Z2144,Z6616,Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z694,(R Z4819 u90 90),Z694,Z694⟩,⟨(R Z1654 u88 88),Z5911,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2342,(R Z6819 u68 68),Z2342,Z2342⟩,⟨(R u126 Z3225 126),Z7627,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3514,Z7815,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z965 u81 81),(R (R (R Z5281 u48 48) u102 102) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1885,Z6283,Z1885,Z1885⟩,⟨Z2681,(R Z7027 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R Z297 u102 102),Z3706,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1274,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1274,Z1274⟩,⟨Z2046,Z6455,Z2046,Z2046⟩,⟨Z2871,(R (R Z7402 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4173 u48 48) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1470,(R (R Z5770 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2169,Z6663,Z2169,Z2169⟩,⟨Z3088,(R (R Z7544 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨Z719,(R (R Z4885 u48 48) u112 112),Z719,Z719⟩,⟨Z1735,(R Z6003 u68 68),Z1735,Z1735⟩,⟨(R u126 Z2384 126),(R Z6867 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3253 127),Z7671,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3578,(R Z7845 u108 108),(R Z139 u68 68)⟩,⟨Z1023,Z5353,Z1023,Z1023⟩,⟨Z1926,Z6336,Z1926,Z1926⟩,⟨(R u49 Z2707 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3747,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,(R (R Z5613 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2084,Z6539,Z2084,Z2084⟩,⟨(R Z2910 u88 88),(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4576 u48 48) u112 112),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1505,(R Z5799 u102 102),Z1505,Z1505⟩,⟨Z2214,Z6712,Z2214,Z2214⟩,⟨(R Z3122 u108 108),(R (R (R Z7560 u24 24) u88 88) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5105 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,Z6063,Z1791,Z1791⟩,⟨(R u49 Z2517 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7717,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3619,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),(R (R Z5404 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1942,(R (R Z6373 u24 24) u88 88),Z1942,Z1942⟩,⟨Z2753,Z7131,Z2753,Z2753⟩⟩,⟨⟨(R Z401 u68 68),Z3813,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1389,(R (R Z5668 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2122,(R Z6583 u108 108),Z2122,Z2122⟩,⟨Z2965,(R (R Z7512 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z656 79),Z4761,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1547 u90 90),(R (R Z5832 u48 48) u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R (R Z6798 u24 24) u68 68) u88 88),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u126 Z3209 126),Z7605,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u15 Z761 15),Z5154,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1819,Z6119,Z1819,Z1819⟩,⟨(R u49 Z2547 49),Z6975,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,Z7750,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R Z7788 u108 108),(R u65 Z28 65)⟩,⟨Z935,(R (R (R Z5231 u48 48) u90 90) u112 112),Z935,Z935⟩,⟨Z1847,Z6168,Z1847,Z1847⟩,⟨Z2658,Z7010,Z2658,Z2658⟩⟩,⟨⟨Z271,Z3677,Z271,Z271⟩,⟨Z1171,(R Z5510 u90 90),Z1171,Z1171⟩,⟨Z2027,(R (R Z6399 u24 24) u88 88),Z2027,Z2027⟩,⟨(R u127 Z2834 127),(R (R Z7313 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨(R u76 Z1430 76),(R (R Z5748 u48 48) u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2148,Z6628,Z2148,Z2148⟩,⟨(R u127 Z3056 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z702,Z4849,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5950,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2347,(R Z6832 u68 68),Z2347,Z2347⟩,⟨(R u126 Z3229 126),Z7637,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3524,Z7827,(R u82 (R u65 Z71 65) 82)⟩,⟨Z970,(R (R Z5294 u48 48) u112 112),Z970,Z970⟩,⟨Z1896,(R (R Z6294 u24 24) u88 88),Z1896,Z1896⟩,⟨Z2691,Z7031,Z2691,Z2691⟩⟩,⟨⟨(R u15 Z302 15),Z3722,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2055 u48 48),Z6479,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2885 u24 24),(R (R Z7407 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4355 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,(R (R Z5779 u48 48) u112 112),Z1480,Z1480⟩,⟨Z2179,(R Z6675 u108 108),Z2179,Z2179⟩,⟨Z3096,(R (R Z7548 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z723,(R (R Z4899 u48 48) u112 112),Z723,Z723⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z6015 u68 68),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6876 u68 68) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7683,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z160,Z3587,Z7850,Z160⟩,⟨Z1048,(R (R Z5369 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1930,(R (R Z6350 u24 24) u88 88),Z1930,Z1930⟩,⟨(R u49 Z2718 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z354,Z3767,Z354,Z354⟩,⟨(R Z1314 u18 18),(R Z5623 u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2104,Z6548,Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R (R Z7500 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4613 u102 102),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1512,(R Z5805 u102 102),Z1512,Z1512⟩,⟨Z2235,(R Z6728 u68 68),Z2235,Z2235⟩,⟨(R u63 Z3139 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5127,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1799,Z6079,Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7728,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1086,(R Z5421 u90 90),Z1086,Z1086⟩,⟨Z1947,(R (R Z6380 u24 24) u88 88),Z1947,Z1947⟩,⟨(R Z2775 u62 62),Z7136,(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3823,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1394,(R (R Z5689 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2131,Z6591,Z2131,Z2131⟩,⟨(R Z2988 u62 62),(R (R Z7516 u24 24) u88 88),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4780 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5843 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2295,(R (R (R Z6802 u24 24) u68 68) u88 88),Z2295,Z2295⟩,⟨(R u126 Z3213 126),Z7611,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z787 79),(R Z5159 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1823,Z6132,Z1823,Z1823⟩,⟨(R u49 Z2596 49),Z6986,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,Z7755,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35581 ok35581)
