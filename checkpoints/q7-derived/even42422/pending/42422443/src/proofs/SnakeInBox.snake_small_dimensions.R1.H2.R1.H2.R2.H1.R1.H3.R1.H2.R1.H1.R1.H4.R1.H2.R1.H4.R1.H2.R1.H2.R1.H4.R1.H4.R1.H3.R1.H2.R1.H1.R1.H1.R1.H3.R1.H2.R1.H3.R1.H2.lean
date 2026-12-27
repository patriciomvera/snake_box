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
private def s15135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 103360469073980) (lf 57349) (lf 57349)) (lf 102266125508746) (lf 999917328870719638) (lf 3187075)) (node (node (lf 42334217707533) (lf 91268860657676) (lf 42334217707533) (lf 42334217707533)) (lf 12416639145) (lf 1957999) (lf 837761893560385576)) (node (node (lf 10182981059645553156100) (lf 909820588183814186) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 98531217785703672605851654) (lf 115457138689183988937637950) (lf 954868679756480564)) (node (node (lf 8117288054694580748428) (lf 7453331383668640809016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 114912858267791) (lf 3359035) (lf 131955220676686))) (node (node (node (lf 1089541) (lf 122608835002438) (lf 1089541) (lf 1089541)) (lf 855780147877691534) (lf 8191345281055680184474) (lf 7379472327789397770256)) (node (node (lf 774704907278172292) (lf 909804095509397516) (lf 774704907278172292) (lf 774704907278172292)) (lf 9224227824150619963546) (lf 140753663541456) (lf 11274911784)) (node (node (lf 12416376981) (lf 12348751928) (lf 12416376981) (lf 12416376981)) (lf 57729796874309) (lf 8658034801) (lf 109963377180726)) (node (node (lf 1826967) (lf 108857557303364) (lf 1826967) (lf 1826967)) (lf 132505178595529) (lf 3211591) (lf 120952655151112))) (node (node (node (lf 11208351879) (lf 14966161496) (lf 11208351879) (lf 11208351879)) (lf 64325255864371) (lf 778327) (lf 9150539902853831098384)) (node (node (lf 13892968591) (lf 114359142055956) (lf 13892968591) (lf 13892968591)) (lf 12953559197) (lf 16712130743) (lf 7822284272944942678060)) (node (node (lf 12550643867) (lf 14093533252) (lf 12550643867) (lf 12550643867)) (lf 99740291233316286277107722) (lf 3227913) (lf 12885524544)) (node (node (lf 1417385) (lf 990907372917162066) (lf 1417385) (lf 1417385)) (lf 981902380739747986) (lf 3277145) (lf 1004423673115541524))) (node (node (node (lf 2885787659) (lf 13959299080) (lf 2885787659) (lf 2885787659)) (lf 7010591510958326464662) (lf 66527500509225) (lf 900805692481929244)) (node (node (lf 5570207763) (lf 111061815083046) (lf 5570207763) (lf 5570207763)) (lf 11806492703664705568800) (lf 2056315) (lf 7379562416274619760686)) (node (node (lf 86322065875085) (lf 13959528528) (lf 86322065875085) (lf 86322065875085)) (lf 59928820162629) (lf 3490079) (lf 119860189937736)) (node (lf 1384489) (lf 48933972254741) (lf 3342701) (lf 14093639762)))) (node (node (node (node (lf 548869) (lf 115455096930372) (lf 548869) (lf 548869)) (lf 59926403964941) (lf 66526426882121) (lf 3473791)) (node (node (lf 81000834017453136196747268) (lf 103363488743436) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 16711622825) (lf 7584210991) (lf 7084369471799921393704)) (node (node (lf 14295474325) (lf 114361155321906) (lf 14295474325) (lf 14295474325)) (lf 118210990497927) (lf 2105567) (lf 13422362676)) (node (node (lf 188431) (lf 846777891995222072) (lf 188431) (lf 188431)) (lf 1712209) (lf 3440961) (lf 131955623329876))) (node (node (node (lf 1409392645) (lf 111057922941002) (lf 1409392645) (lf 1409392645)) (lf 1466419) (lf 1810525) (lf 95667175669776)) (node (node (lf 1140973575) (lf 7674755338759085572108) (lf 1140973575) (lf 1140973575)) (lf 35738222026797) (lf 7852679219) (lf 116559507521576)) (node (node (lf 101165808402580) (lf 12617023548) (lf 101165808402580) (lf 101165808402580)) (lf 57729259970569) (lf 2105585) (lf 136351656640566)) (node (node (lf 4362346525) (lf 114356457701444) (lf 4362346525) (lf 4362346525)) (lf 131955422773448) (lf 3490125) (lf 76972189843468))) (node (node (node (lf 13356032135) (lf 122610311397468) (lf 13356032135) (lf 13356032135)) (lf 33538930286613) (lf 1827023) (lf 7084306414808068325404)) (node (node (lf 10035389073414974177288) (lf 9932963860) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 516155) (lf 66528306077785) (lf 9150485875051465343020)) (node (node (lf 14698373275) (lf 884804) (lf 14698373275) (lf 14698373275)) (lf 13826089098) (lf 3457297) (lf 117660629778496)) (node (lf 56628540203047) (lf 1744981) (lf 3277149) (lf 122606687125542))) (node (node (node (lf 10403029131) (lf 851976) (lf 10403029131) (lf 10403029131)) (lf 1515577) (lf 13282196226605859799080) (lf 954848888547278876)) (node (node (lf 14161191059) (lf 11140923430) (lf 14161191059) (lf 14161191059)) (lf 565315) (lf 2056379) (lf 11677564974)) (node (node (lf 121506572230797) (lf 14093811794) (lf 121506572230797) (lf 121506572230797)) (lf 51132458639373) (lf 3326247) (lf 13825065036)) (node (lf 12349415590) (lf 64327672045589) (lf 3457393) (lf 852031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 120952655151172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11611234445) (lf 12691900403601495457864) (lf 7379400270195359711248)) (node (node (lf 95118293049483) (lf 9395961868) (lf 95118293049483) (lf 95118293049483)) (lf 94905178124558541550665754) (lf 16040714415) (lf 7379562412976084877352)) (node (node (lf 10256777044238822162438) (lf 11946229810) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 117661167575174) (lf 2056415) (lf 14362001460)) (node (node (lf 1319055) (lf 101162049634360) (lf 1319055) (lf 1319055)) (lf 62127843434569) (lf 3547567) (lf 136355548954736))) (node (node (node (lf 1155205) (lf 122609640079442) (lf 1155205) (lf 1155205)) (lf 92487031319405306755432466) (lf 51132995575837) (lf 105562780467216)) (node (node (lf 9731956875) (lf 990868891083964428) (lf 9731956875) (lf 9731956875)) (lf 33539064438813) (lf 13724918087124272185396) (lf 95669054717996)) (node (node (lf 1269787) (lf 115461338054716) (lf 1269787) (lf 1269787)) (lf 1646790) (lf 17248952513) (lf 109963645616186)) (node (node (lf 12953329821) (lf 120952453791812) (lf 12953329821) (lf 12953329821)) (lf 131955422724240) (lf 3539279) (lf 14966489108))) (node (node (node (lf 40134926016521) (lf 11140382728) (lf 40134926016521) (lf 40134926016521)) (lf 11363464596172608782356) (lf 13060808272824844697634) (lf 94568469331996)) (node (node (lf 114908697059469) (lf 81369766592532) (lf 114908697059469) (lf 114908697059469)) (lf 1564859) (lf 113643749955258445950943288) (lf 113261241024556)) (node (node (lf 33537051025421) (lf 13288439878) (lf 33537051025421) (lf 33537051025421)) (lf 44535388921869) (lf 3293461) (lf 981894675969966152)) (node (lf 100617059377319) (lf 51132995625029) (lf 3309923) (lf 12819333180))) (node (node (node (lf 13624270987) (lf 101162049536008) (lf 13624270987) (lf 13624270987)) (lf 35737953558569) (lf 7315742763) (lf 9150539909450900865052)) (node (node (lf 14161240211) (lf 101166478721066) (lf 14161240211) (lf 14161240211)) (lf 11953868503918762827842) (lf 17181917404) (lf 864791188308672564)) (node (node (lf 121506840682645) (lf 950360) (lf 121506840682645) (lf 121506840682645)) (lf 1695823) (lf 3391789) (lf 1080980466318344268)) (node (lf 90068884532266470469812234) (lf 14295908500) (lf 3178869) (lf 884799)))) (node (node (node (node (lf 1138823) (lf 1004417079401119814) (lf 1138823) (lf 1138823)) (lf 11142328850567594852366) (lf 121510733439179) (lf 9150287701274697891856)) (node (node (lf 95118293049477) (lf 9396191244) (lf 95118293049477) (lf 95118293049477)) (lf 103916399583387) (lf 13577380161132323209296) (lf 900812289551695912)) (node (node (lf 1761431) (lf 12348588088) (lf 1761431) (lf 1761431)) (lf 40136939708425) (lf 2023615) (lf 7379562420672666271798)) (node (node (lf 1269903) (lf 103361072889916) (lf 1269903) (lf 1269903)) (lf 44535388905489) (lf 3260741) (lf 778248))) (node (node (node (lf 1543577607) (lf 120952655151192) (lf 1543577607) (lf 1543577607)) (lf 12215279762) (lf 14832853149) (lf 954842291477512208)) (node (node (lf 11745222795) (lf 101165002326036) (lf 11745222795) (lf 11745222795)) (lf 33538661785629) (lf 8121147479) (lf 100067101294636)) (node (node (lf 3959644179) (lf 12617416764) (lf 3959644179) (lf 3959644179)) (lf 58829979639883) (lf 3285391) (lf 109964048269376)) (node (node (lf 319523) (lf 120954064437316) (lf 319523) (lf 319523)) (lf 102158438020456222141603906) (lf 3408215) (lf 945837291984273428))) (node (node (node (lf 9740205152083120300038) (lf 12616957960) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 93696104730989123407855638) (lf 66528037642343) (lf 7379535384781250838556)) (node (node (lf 936836693155233932) (lf 101166210285606) (lf 936836693155233932) (lf 936836693155233932)) (lf 11806208975238779568160) (lf 140754200477880) (lf 131952938975276)) (node (node (lf 85835946946058649289785356) (lf 13556940874) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 59929625469003) (lf 3440925) (lf 113263120072776)) (node (lf 100067236446375) (lf 64327135158293) (lf 3260777) (lf 1826884))) (node (node (node (lf 7453250302387237781643) (lf 5906137096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 66524816023605) (lf 1639371844329750572) (lf 7379472340983537303592)) (node (node (lf 10182981046450943836164) (lf 11409227818) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11953868503918561476612) (lf 16779018428) (lf 900822184887795764)) (node (node (lf 121506572181645) (lf 884840) (lf 121506572181645) (lf 121506572181645)) (lf 114912858300615) (lf 3162419) (lf 16107044940)) (node (lf 102816082649227) (lf 48934106587159) (lf 3424633) (lf 950367))))) (node (node (node (node (node (lf 90117) (lf 108858027065412) (lf 90117) (lf 90117)) (lf 1417261) (lf 1108007568553951382) (lf 3219847)) (node (node (lf 42334217805837) (lf 93467883945996) (lf 42334217805837) (lf 42334217805837)) (lf 16711622839) (lf 7584211051) (lf 864783491727261736)) (node (node (lf 10537312403) (lf 101167015591986) (lf 10537312403) (lf 10537312403)) (lf 98531217821732469624815622) (lf 2105595) (lf 12885426228)) (node (node (lf 270359) (lf 7748479288848530505784) (lf 270359) (lf 270359)) (lf 8191291231262545068174) (lf 3350935) (lf 136353267253326))) (node (node (node (lf 872488965) (lf 111057050468426) (lf 872488965) (lf 872488965)) (lf 1071961176664260774) (lf 9224371956933029675162) (lf 7822194185559232315408)) (node (node (lf 774704907479523460) (lf 936825693676273676) (lf 774704907479523460) (lf 774704907479523460)) (lf 9224227823600260169882) (lf 140753663541456) (lf 1080956277062467624)) (node (node (lf 12416458901) (lf 12348883000) (lf 12416458901) (lf 12416458901)) (lf 44535120437257) (lf 8658034753) (lf 8855337975369133785142)) (node (node (lf 1564815) (lf 936859778536783940) (lf 1564815) (lf 1564815)) (lf 114912858284177) (lf 3293511) (lf 7248535560))) (node (node (node (lf 13355835527) (lf 14966227032) (lf 13355835527) (lf 13355835527)) (lf 33538661834773) (lf 778319) (lf 131951059927056)) (node (node (lf 7600842263877932630150) (lf 115458653700116) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12684992669) (lf 16577650871) (lf 105564659515436)) (node (node (lf 14698127515) (lf 720964) (lf 14698127515) (lf 14698127515)) (lf 120410416439435) (lf 3293449) (lf 113262583201856)) (node (node (lf 11544100996) (lf 115456506265682) (lf 11544100996) (lf 11544100996)) (lf 117661972979858) (lf 3391835) (lf 81371108990996))) (node (node (node (lf 5033271307) (lf 14093533192) (lf 5033271307) (lf 5033271307)) (lf 9076653869361651925142) (lf 13282196226605860044872) (lf 109961632350236)) (node (node (lf 10134659219) (lf 114360350015526) (lf 10134659219) (lf 10134659219)) (lf 869299194305118368) (lf 8255332411) (lf 105564793733166)) (node (node (lf 103914386186389) (lf 13959594064) (lf 103914386186389) (lf 103914386186389)) (lf 44535388872717) (lf 3522847) (lf 131954818023496)) (node (lf 57727112241161) (lf 64327403610133) (lf 3285391) (lf 14966997074)))) (node (node (node (node (lf 90119) (lf 122609640030276) (lf 90119) (lf 90119)) (lf 59927477723149) (lf 66526426865737) (lf 426019)) (node (node (lf 81000834017453136398098436) (lf 9395798028) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 1116998273120780456) (lf 7449731119) (lf 7379517376979811090472)) (node (node (lf 14295408773) (lf 115460666966066) (lf 14295408773) (lf 14295408773)) (lf 118211393151111) (lf 2105535) (lf 622644)) (node (node (lf 86441664369572614215221262) (lf 846777892263657528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 44535523156041) (lf 3473729) (lf 136353669906516))) (node (node (node (lf 4630618117) (lf 122609103437898) (lf 4630618117) (lf 4630618117)) (lf 32439284441139) (lf 51133398294605) (lf 900799095143563280)) (node (node (lf 3154255887) (lf 8117477196528920117260) (lf 3154255887) (lf 3154255887)) (lf 35738222026781) (lf 66528305913909) (lf 117659019165736)) (node (node (lf 12349259924) (lf 108864268189756) (lf 12349259924) (lf 12349259924)) (lf 48933703852041) (lf 2105537) (lf 7379562422871689527354)) (node (node (lf 4362346513) (lf 115454627168324) (lf 4362346513) (lf 4362346513)) (lf 114912791167120) (lf 3359055) (lf 76972190007308))) (node (node (node (lf 22541129293831) (lf 7248609375) (lf 22541129293831) (lf 22541129293831)) (lf 64325524332597) (lf 876647) (lf 92369446043676)) (node (node (lf 10035389081661512728588) (lf 9932996628) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 516151) (lf 66528306077753) (lf 954857684640301100)) (node (node (lf 8043618171440365453450) (lf 950340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14631395466) (lf 3490065) (lf 131954281152576)) (node (lf 88859811084653856798556166) (lf 51133264076883) (lf 3318163) (lf 122606687518758))) (node (node (node (lf 11476770955) (lf 884744) (lf 11476770955) (lf 11476770955)) (lf 35737953558581) (lf 7449976939) (lf 10469605404)) (node (node (lf 12013723795) (lf 11140956198) (lf 12013723795) (lf 12013723795)) (lf 581699) (lf 16846119099) (lf 1116988373153185838)) (node (node (lf 121508719730843) (lf 14764703832) (lf 121508719730843) (lf 121508719730843)) (lf 59928551661581) (lf 3162411) (lf 1117005965339246668)) (node (lf 1400875) (lf 64327135043605) (lf 3482023) (lf 1564776)))) (node (node (node (node (lf 1106053) (lf 6980100164) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 51133398278219) (lf 7822122127965194256400)) (node (node (lf 86321394720901) (lf 120955675049996) (lf 86321394720901) (lf 86321394720901)) (lf 94905178124558541550600218) (lf 1974385) (lf 7822284270745919422504)) (node (node (lf 1237139) (lf 11946262578) (lf 1237139) (lf 1237139)) (lf 117661570228358) (lf 2056383) (lf 14630469684)) (node (node (lf 1564833) (lf 101162318069816) (lf 1564833) (lf 1564833)) (lf 44535523123217) (lf 3178821) (lf 76972189384712))) (node (node (node (lf 1220741) (lf 1004423677276291154) (lf 1220741) (lf 1220741)) (lf 102816619585683) (lf 1567303803656110156) (lf 900799095412162576)) (node (node (lf 9731956871) (lf 91269397528596) (lf 9731956871) (lf 9731956871)) (lf 35738221977645) (lf 1675403390463148084) (lf 900814488306352172)) (node (node (lf 1946378259) (lf 12617187388) (lf 1946378259) (lf 1946378259)) (lf 1704137) (lf 3162371) (lf 8855337977568157040698)) (node (node (lf 1319057) (lf 6980042820) (lf 1319057) (lf 1319057)) (lf 1728595) (lf 3178833) (lf 81370236354580))) (node (node (node (lf 9740205138888510980100) (lf 11408850952) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 93091568025198314593337364) (lf 7047274567) (lf 95667980976156)) (node (node (lf 114909770817677) (lf 945837291514511380) (lf 114909770817677) (lf 114909770817677)) (lf 1564855) (lf 113643749955258445950812216) (lf 116559775957036)) (node (node (lf 33537319477261) (lf 114362765934666) (lf 33537319477261) (lf 33537319477261)) (lf 51132458688581) (lf 3326229) (lf 13422395464)) (node (lf 96218610196615) (lf 64327672045651) (lf 3342691) (lf 14966816828))) (node (node (node (lf 11476885643) (lf 103358656905224) (lf 11476885643) (lf 11476885643)) (lf 66524816023607) (lf 7181262891) (lf 119857237147676)) (node (node (lf 14161436819) (lf 103365502009386) (lf 14161436819) (lf 14161436819)) (lf 97926090784102505085681668) (lf 17181917372) (lf 900819985864507444)) (node (node (lf 121506840682637) (lf 14764802140) (lf 121506840682637) (lf 121506840682637)) (lf 44535523139655) (lf 3359023) (lf 1117009263874179148)) (node (lf 102816082665643) (lf 14765695124) (lf 3277173) (lf 1564780)))) (node (node (node (node (lf 1204359) (lf 108858027212870) (lf 1204359) (lf 1204359)) (lf 11142328850567594819598) (lf 138003542139091) (lf 7822176171160722800656)) (node (node (lf 702640716170477700) (lf 828739301813977100) (lf 702640716170477700) (lf 702640716170477700)) (lf 138001394393259) (lf 140753663541456) (lf 7822320299542938452008)) (node (node (lf 12282159251) (lf 108863999754296) (lf 12282159251) (lf 12282159251)) (lf 57730333745223) (lf 1958111) (lf 7822284278442500816950)) (node (node (lf 1564827) (lf 103361073053756) (lf 1564827) (lf 1564827)) (lf 62127843418129) (lf 3293509) (lf 6375899144))) (node (node (node (lf 2617319431) (lf 122610311200856) (lf 2617319431) (lf 2617319431)) (lf 12483715218) (lf 14832803997) (lf 9664299024)) (node (node (lf 13892706443) (lf 103364025614356) (lf 13892706443) (lf 13892706443)) (lf 12685107373) (lf 8121147447) (lf 7379535393577343860780)) (node (node (lf 6107389979) (lf 13288128580) (lf 6107389979) (lf 6107389979)) (lf 99740291233317385855918146) (lf 3350935) (lf 8855337980866691924032)) (node (node (lf 352291) (lf 108858631192646) (lf 352291) (lf 352291)) (lf 120410953392339) (lf 3424599) (lf 81370236518420))) (node (node (node (lf 9740205152083120300036) (lf 557064) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 93696104730989123407757334) (lf 66528037642313) (lf 102265050841116)) (node (node (lf 114359947894926) (lf 103365233573926) (lf 114359947894926) (lf 114359947894926)) (lf 11806492703664705601592) (lf 16712122552) (lf 136350985551916)) (node (node (lf 85837127537679366701088780) (lf 13959364688) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 51132458688525) (lf 3473693) (lf 116561655005256)) (node (lf 95668787273862) (lf 51133264076869) (lf 3309929) (lf 13556768842))) (node (node (node (lf 1155085) (lf 108857557303304) (lf 1155085) (lf 1155085)) (lf 66524279119913) (lf 13429734148749316948012) (lf 94569274638376)) (node (node (lf 10182981059645553156114) (lf 11409358890) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1630279) (lf 17181671612) (lf 954865381221548084)) (node (node (lf 121508719730837) (lf 950376) (lf 121508719730837) (lf 121508719730837)) (lf 131405666967755) (lf 3424565) (lf 16643981388)) (node (lf 837765199746654346) (lf 103367511432038939215151126) (lf 3449251) (lf 1826932))))) (node (node (node (node (node (lf 155653) (lf 122608834625604) (lf 155653) (lf 155653)) (lf 33538124898317) (lf 1108007568553853078) (lf 3416479)) (node (node (lf 81000834017446539126980612) (lf 97865930522636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12953526441) (lf 7584211047) (lf 900812289283096616)) (node (node (lf 14295408787) (lf 103366038880306) (lf 14295408787) (lf 14295408787)) (lf 118211393167559) (lf 2105591) (lf 109956263641140)) (node (node (lf 270351) (lf 846777890921480248) (lf 270351) (lf 270351)) (lf 8781650092566125297806) (lf 3375425) (lf 119860995244116))) (node (node (node (lf 1409359877) (lf 122609103208522) (lf 1409359877) (lf 1409359877)) (lf 1071961176664260750) (lf 9224371956933029609626) (lf 94567664025616)) (node (node (lf 1171471) (lf 990868890010025996) (lf 1171471) (lf 1171471)) (lf 1548349) (lf 17181843664) (lf 1116985074618302504)) (node (node (lf 101165808402580) (lf 12348915768) (lf 101165808402580) (lf 101165808402580)) (lf 57730333745221) (lf 8657969217) (lf 9150485880549023481910)) (node (node (lf 8191210140627507527822) (lf 990902974870536260) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 132505178595473) (lf 3162443) (lf 12818939916))) (node (node (node (lf 11208417415) (lf 120953527591004) (lf 11208417415) (lf 11208417415)) (lf 64325524299827) (lf 1827035) (lf 756690502795198492)) (node (node (lf 1187857) (lf 9932832788) (lf 1187857) (lf 1187857)) (lf 864795044787617948) (lf 136356019486902) (lf 900814488574951468)) (node (node (lf 12550627475) (lf 14764703812) (lf 12550627475) (lf 12550627475)) (lf 14631420107) (lf 3326217) (lf 116561118134336)) (node (node (lf 1368103) (lf 990907374527807570) (lf 1368103) (lf 1368103)) (lf 119860996235410) (lf 3178845) (lf 122605479559188))) (node (node (node (lf 5033517067) (lf 720904) (lf 5033517067) (lf 5033517067)) (lf 9076653869361651826838) (lf 13282160193960348811304) (lf 8855337961075482624028)) (node (node (lf 10403094675) (lf 115459861659686) (lf 10403094675) (lf 10403094675)) (lf 1153027620231151776) (lf 8255135803) (lf 109962840309806)) (node (node (lf 121506572230805) (lf 14093713490) (lf 121506572230805) (lf 121506572230805)) (lf 59928820162573) (lf 3162407) (lf 136352864600136)) (node (lf 57728185999369) (lf 64327672045637) (lf 3375473) (lf 1564760)))) (node (node (node (node (lf 155655) (lf 6376063044) (lf 155655) (lf 155655)) (lf 1351139265865949196) (lf 12691900403601495457864) (lf 548916)) (node (node (lf 86321394720907) (lf 111060070252556) (lf 86321394720907) (lf 86321394720907)) (lf 1531963) (lf 16175194319) (lf 9150404808059149271080)) (node (node (lf 954848892909928580) (lf 11946098738) (lf 954848892909928580) (lf 954848892909928580)) (lf 117661570236615) (lf 2056439) (lf 13825065012)) (node (node (lf 1319067) (lf 846777892800528440) (lf 1319067) (lf 1319067)) (lf 62127843434573) (lf 3506497) (lf 131955757547606))) (node (node (node (lf 4630683653) (lf 122609505861712) (lf 4630683653) (lf 4630683653)) (lf 63225878437907) (lf 51133398294557) (lf 9664102416)) (node (node (lf 5301739535) (lf 909804097791148044) (lf 5301739535) (lf 5301739535)) (lf 33539064504365) (lf 1675405039932162132) (lf 131952670539816)) (node (node (lf 12349341846) (lf 111063291478076) (lf 12349341846) (lf 12349341846)) (lf 57729796874249) (lf 17249018097) (lf 7822284280641524072506)) (node (node (lf 1319069) (lf 990907372917112900) (lf 1319069) (lf 1319069)) (lf 1080978823360086160) (lf 3408207) (lf 990868890211549196))) (node (node (node (lf 22541129293829) (lf 9395339272) (lf 22541129293829) (lf 22541129293829)) (lf 64325255864341) (lf 942183) (lf 7084324429206577840156)) (node (node (lf 10035389081661512728584) (lf 9933062164) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 516143) (lf 66528305946681) (lf 11543347244)) (node (node (lf 1286173) (lf 114362497499206) (lf 1286173) (lf 1286173)) (lf 44535388921925) (lf 3522833) (lf 136352327729216)) (node (lf 88859811120682653817520134) (lf 48933972369477) (lf 3514795) (lf 12819185706))) (node (node (node (lf 13624254603) (lf 950280) (lf 13624254603) (lf 13624254603)) (lf 31339772813353) (lf 8255283307) (lf 113260167282716)) (node (node (lf 14161207443) (lf 11141021734) (lf 14161207443) (lf 14161207443)) (lf 614467) (lf 16846135485) (lf 116559910174766)) (node (node (lf 88521223348365) (lf 852056) (lf 88521223348365) (lf 88521223348365)) (lf 59929625468941) (lf 3195179) (lf 981901273039798348)) (node (lf 32438747504683) (lf 121510330785941) (lf 3506545) (lf 852063)))) (node (node (node (node (lf 1138821) (lf 7248535620) (lf 1138821) (lf 1138821)) (lf 103365704237196) (lf 104575551798932480008470554) (lf 85771570872336)) (node (node (lf 95117487743109) (lf 9396092940) (lf 95117487743109) (lf 95117487743109)) (lf 103916399648939) (lf 62129722695761) (lf 105564391079976)) (node (node (lf 1237127) (lf 11946328114) (lf 1237127) (lf 1237127)) (lf 1646665) (lf 2023663) (lf 16107044916)) (node (node (lf 1826977) (lf 909828287046959160) (lf 1826977) (lf 1826977)) (lf 62127843434513) (lf 3195205) (lf 81370235961352))) (node (node (node (lf 1105927) (lf 115455969452114) (lf 1105927) (lf 1105927)) (lf 102266796662930) (lf 1567303803656110108) (lf 109960827043856)) (node (node (lf 11745239183) (lf 93468420816916) (lf 11745239183) (lf 11745239183)) (lf 35738221977629) (lf 1675405039931916340) (lf 954857684640104492)) (node (node (lf 3959660571) (lf 12617318460) (lf 3959660571) (lf 3959660571)) (lf 1663051) (lf 3187075) (lf 954865381221695546)) (node (node (lf 1581217) (lf 7785349188) (lf 1581217) (lf 1581217)) (lf 50033618231379) (lf 3211601) (lf 909808494965243924))) (node (node (node (lf 79791760605864921497911300) (lf 11945787400) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11363716799950966136852) (lf 7047274535) (lf 900805692213329948)) (node (node (lf 87970662170764) (lf 93469628776486) (lf 87970662170764) (lf 87970662170764)) (lf 1564847) (lf 113643749955258445145505848) (lf 117659287601196)) (node (node (lf 33537050976269) (lf 13556842570) (lf 33537050976269) (lf 33537050976269)) (lf 59928551710789) (lf 3326231) (lf 1080973869248512072)) (node (lf 100616656707719) (lf 64327135158341) (lf 3178857) (lf 1564740))) (node (node (node (lf 13624369291) (lf 103359999082504) (lf 13624369291) (lf 13624369291)) (lf 66524279136297) (lf 62129722712109) (lf 131951865233436)) (node (node (lf 1220629) (lf 11409063978) (lf 1220629) (lf 1220629)) (lf 11953832472922519257092) (lf 140754267373756) (lf 954863182198259764)) (node (node (lf 121508719763613) (lf 14764834908) (lf 121508719763613) (lf 121508719763613)) (lf 100949364644900102929465358) (lf 3457327) (lf 14630469708)) (node (lf 96218878664843) (lf 1761367) (lf 3309941) (lf 1826924)))) (node (node (node (node (lf 1204363) (lf 122608834773062) (lf 1204363) (lf 1204363)) (lf 131403384971431) (lf 121510733373595) (lf 92368640737296)) (node (node (lf 774698310208405636) (lf 7453313345080875483148) (lf 774698310208405636) (lf 774698310208405636)) (lf 7010609527555859234970) (lf 17181843694) (lf 109962437656616)) (node (node (lf 12282159239) (lf 111063023042616) (lf 12282159239) (lf 12282159239)) (lf 57729259986953) (lf 1958079) (lf 105565330604086)) (node (node (lf 1237135) (lf 103361878360124) (lf 1237135) (lf 1237135)) (lf 62127843385361) (lf 3342661) (lf 14965833736))) (node (node (node (lf 4764803079) (lf 6980100184) (lf 4764803079) (lf 4764803079)) (lf 33538930286643) (lf 121510666338460) (lf 1116971880478769168)) (node (node (lf 11745222791) (lf 9932668948) (lf 11745222791) (lf 11745222791)) (lf 12685107357) (lf 7986667575) (lf 7822257251347178405932)) (node (node (lf 10537361555) (lf 13556596804) (lf 10537361555) (lf 10537361555)) (lf 99739700883462732043010058) (lf 3178761) (lf 9150485886046581620800)) (node (node (lf 417827) (lf 936859780415881290) (lf 417827) (lf 417827)) (lf 120410819158163) (lf 3490135) (lf 122605479329812))) (node (node (node (lf 1138699) (lf 13288128520) (lf 1138699) (lf 1138699)) (lf 101717107957927) (lf 66528037642281) (lf 7379562406379015110684)) (node (node (lf 114359947894924) (lf 11140628518) (lf 114359947894924) (lf 114359947894924)) (lf 96718788228421268288241696) (lf 140754200477880) (lf 900815587817979950)) (node (node (lf 85837127663781805736280084) (lf 120960238452816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 59928551710733) (lf 3490077) (lf 8855392028460266979400)) (node (lf 100066833784966) (lf 64327672078421) (lf 3178861) (lf 14966931530))) (node (node (node (lf 24740957921293) (lf 6980042760) (lf 24740957921293) (lf 24740957921293)) (lf 66524816023593) (lf 1639370194860736556) (lf 7379481348182792060968)) (node (node (lf 10182981059645083369476) (lf 11409391658) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 47834058006599) (lf 1007735) (lf 12482723892)) (node (node (lf 121508719730829) (lf 950380) (lf 121508719730829) (lf 121508719730829)) (lf 114912858300559) (lf 3424567) (lf 1117024657037197388)) (node (lf 102266259734699) (lf 103367511432038939215052822) (lf 3506553) (lf 122607492825138))))) (node (node (node (node (node (lf 286725) (lf 111057050353732) (lf 286725) (lf 286725)) (lf 59927477723179) (lf 66526426882133) (lf 3383707)) (node (node (lf 81000834017453136398098442) (lf 101164465455116) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 16711688377) (lf 7584211023) (lf 11274715176)) (node (node (lf 10537312389) (lf 11945934898) (lf 10537312389) (lf 10537312389)) (lf 113812943986823) (lf 2105583) (lf 954873077803057204)) (node (node (lf 221199) (lf 8117414170323392626744) (lf 221199) (lf 221199)) (lf 8781650092016033906830) (lf 3408193) (lf 9150566961834990714964))) (node (node (node (lf 4630585349) (lf 1004423676739420234) (lf 4630585349) (lf 4630585349)) (lf 1071961176664227982) (lf 9224371956382669815962) (lf 9150359758868735950864)) (node (node (lf 1140973579) (lf 76973062258700) (lf 1140973579) (lf 1140973579)) (lf 35738222026805) (lf 7852679251) (lf 7822347321140702724136)) (node (node (lf 10738647188) (lf 12348981304) (lf 10738647188) (lf 10738647188)) (lf 48933166948361) (lf 2105593) (lf 9150539923744552026166)) (node (node (lf 2214830097) (lf 111057922768964) (lf 2214830097) (lf 2214830097)) (lf 132505178546321) (lf 3195211) (lf 14966423564))) (node (node (node (lf 13355901063) (lf 122610311331932) (lf 13355901063) (lf 13355901063)) (lf 64324987412501) (lf 1827031) (lf 6862945485923151052828)) (node (node (lf 44531361882121) (lf 120956211920916) (lf 44531361882121) (lf 44531361882121)) (lf 532543) (lf 2039929) (lf 109962706092076)) (node (node (lf 12550627467) (lf 852036) (lf 12550627467) (lf 12550627467)) (lf 119860593516682) (lf 3326221) (lf 9150539929242110165056)) (node (node (lf 30239724216359) (lf 120954064437336) (lf 30239724216359) (lf 30239724216359)) (lf 119861130453138) (lf 3244381) (lf 12819152934))) (node (node (node (lf 9597722763) (lf 14764703752) (lf 9597722763) (lf 9597722763)) (lf 9076653868811560468630) (lf 13282196222757367775272) (lf 9150485866255372320796)) (node (node (lf 12013707411) (lf 11140792358) (lf 12013707411) (lf 12013707411)) (lf 1153027620231119008) (lf 2056411) (lf 9150485876150976970798)) (node (node (lf 103914386186381) (lf 14093746258) (lf 103914386186381) (lf 103914386186381)) (lf 59929625468997) (lf 3211559) (lf 9150666034429723279432)) (node (lf 12416524455) (lf 51132995510293) (lf 3441009) (lf 1826904)))) (node (node (node (node (lf 155659) (lf 14965997636) (lf 155659) (lf 155659)) (lf 12684992683) (lf 1549287205854937160) (lf 12885426211)) (node (node (lf 95117487743115) (lf 114358605185036) (lf 95117487743115) (lf 95117487743115)) (lf 33539064487979) (lf 16175194287) (lf 7084387486198430908456)) (node (node (lf 5838921751) (lf 120958225186866) (lf 5838921751) (lf 5838921751)) (lf 113263121064070) (lf 2056431) (lf 14227767348)) (node (node (lf 1319063) (lf 909828284765208632) (lf 1319063) (lf 1319063)) (lf 44535523155985) (lf 3522881) (lf 136354072559706))) (node (node (node (lf 10000375941) (lf 115455096979538) (lf 10000375941) (lf 10000375941)) (lf 92487031301390908245950482) (lf 51133398229021) (lf 7379562399781945344016)) (node (node (lf 5301985295) (lf 936825695555420172) (lf 5301985295) (lf 5301985295)) (lf 33539064504349) (lf 1675405039932162100) (lf 136350717116456)) (node (node (lf 12349341844) (lf 114361826410556) (lf 12349341844) (lf 12349341844)) (lf 57730333745161) (lf 17249018049) (lf 105565599039546)) (node (node (lf 10805813393) (lf 115456506216516) (lf 10805813393) (lf 10805813393)) (lf 131955422773392) (lf 3490127) (lf 76973062479884))) (node (node (node (lf 40133315338245) (lf 9932275720) (lf 40133315338245) (lf 40133315338245)) (lf 64325524299797) (lf 942187) (lf 7379472334386467536924)) (node (node (lf 10035389081661512712200) (lf 945837291111743508) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 1581247) (lf 66527500640313) (lf 1116987273641558060)) (node (node (lf 33537051025429) (lf 13288407110) (lf 33537051025429) (lf 33537051025429)) (lf 59928820162635) (lf 3277077) (lf 954873077803089992)) (node (lf 88859811120685952352403462) (lf 64327403610195) (lf 3162467) (lf 12819251250))) (node (node (node (lf 11476787339) (lf 101159633616904) (lf 11476787339) (lf 11476787339)) (lf 66524279136309) (lf 7315742795) (lf 116558702215196)) (node (node (lf 12013756563) (lf 891803992932794406) (lf 12013756563) (lf 12013756563)) (lf 680003) (lf 17248788669) (lf 131953073193006)) (node (node (lf 103914654638229) (lf 884824) (lf 103914654638229) (lf 103914654638229)) (lf 100344237589254090412032012) (lf 3326251) (lf 14227767372)) (node (lf 90068884478223274941366282) (lf 14765695186) (lf 3539313) (lf 1826920)))) (node (node (node (node (lf 1204357) (lf 14966227012) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 104576584825608357357961242) (lf 8855139796094808195088)) (node (node (lf 95118293082253) (lf 9396125708) (lf 95118293082253) (lf 95118293082253)) (lf 103916399648923) (lf 13577380161132323242064) (lf 9150449844055423057960)) (node (node (lf 1499287) (lf 103366441533496) (lf 1499287) (lf 1499287)) (lf 57729259987013) (lf 2023647) (lf 16643981364)) (node (node (lf 1269911) (lf 103359999148092) (lf 1269911) (lf 1269911)) (lf 62127843418185) (lf 3227973) (lf 1564680))) (node (node (node (lf 1006706695) (lf 122609640308818) (lf 1006706695) (lf 1006706695)) (lf 12483739827) (lf 14832853205) (lf 9150485859658302554128)) (node (node (lf 13892722831) (lf 97866467393556) (lf 13892722831) (lf 13892722831)) (lf 35738221912093) (lf 2023543) (lf 11543150636)) (node (node (lf 6107144219) (lf 12617351228) (lf 6107144219) (lf 6107144219)) (lf 50033081294923) (lf 3219847) (lf 900825483691229248)) (node (node (lf 12953329809) (lf 120953527566404) (lf 12953329809) (lf 12953329809)) (lf 63227757764691) (lf 3277139) (lf 1004413777510744084))) (node (node (node (lf 9740205152082650513412) (lf 12348489736) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1499191) (lf 6912794663) (lf 10469408796)) (node (node (lf 114358941237388) (lf 97867675353126) (lf 114358941237388) (lf 114358941237388)) (lf 1581121) (lf 17181909238) (lf 119858310889516)) (node (node (lf 51129237020685) (lf 13556875338) (lf 51129237020685) (lf 51129237020685)) (lf 42336231399437) (lf 3391773) (lf 1117002666804346952)) (node (lf 100617059360903) (lf 46734814781461) (lf 3211625) (lf 778308))) (node (node (node (lf 13624500363) (lf 103361072824328) (lf 13624500363) (lf 13624500363)) (lf 35737953542185) (lf 62129722466349) (lf 136349911810076)) (node (node (lf 46732801187861) (lf 114360618450986) (lf 46732801187861) (lf 46732801187861)) (lf 11953868501719538221060) (lf 140754267373756) (lf 12214255668)) (node (node (lf 103914386137229) (lf 14764900444) (lf 103914386137229) (lf 103914386137229)) (lf 100949364644900102929432590) (lf 3506479) (lf 1117012562409111628)) (node (lf 102815948431499) (lf 48934106587207) (lf 3252619) (lf 1564788)))) (node (node (node (node (lf 80273610948740) (lf 122608834936902) (lf 80273610948740) (lf 80273610948740)) (lf 131403384971407) (lf 138003407855819) (lf 7084324422609508073488)) (node (node (lf 774704907479523466) (lf 828739304498331660) (lf 774704907479523466) (lf 774704907479523466)) (lf 9224227824150620029082) (lf 16175186128) (lf 9150485872852442087464)) (node (node (lf 14429905047) (lf 114361557975096) (lf 14429905047) (lf 14429905047)) (lf 48933703852101) (lf 9445859000902036996286) (lf 9150449851752004452406)) (node (node (lf 1564823) (lf 103361878491196) (lf 1564823) (lf 1564823)) (lf 12396716465226540220488) (lf 3162439) (lf 6376062984))) (node (node (node (lf 4765048839) (lf 7248535640) (lf 4765048839) (lf 4765048839)) (lf 31339638579221) (lf 778331) (lf 113259361976336)) (node (node (lf 13892706439) (lf 111060607123476) (lf 13892706439) (lf 13892706439)) (lf 12953559213) (lf 16712130775) (lf 7379562415175108132908)) (node (node (lf 10537361547) (lf 13959299140) (lf 10537361547) (lf 10537361547)) (lf 99740291179273090748661770) (lf 3211529) (lf 954868679756578880)) (node (node (lf 11611218053) (lf 990902975944425546) (lf 11611218053) (lf 11611218053)) (lf 120410953375891) (lf 3211609) (lf 990873288258060308))) (node (node (node (lf 1006739467) (lf 13556596744) (lf 1006739467) (lf 1006739467)) (lf 135802102669479) (lf 62129453998121) (lf 105563585773596)) (node (node (lf 3422724115) (lf 108862791794726) (lf 3422724115) (lf 3422724115)) (lf 11806492703664705601568) (lf 17181909176) (lf 11677368366)) (node (node (lf 85837127663781805736280076) (lf 13959495760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 51132727140421) (lf 3473695) (lf 117661166649416)) (node (lf 100067236438150) (lf 64327403610181) (lf 3244397) (lf 13959422032))) (node (node (node (lf 42333143965709) (lf 81373255860236) (lf 42333143965709) (lf 42333143965709)) (lf 12953526455) (lf 1639371844329504812) (lf 819747494782468136)) (node (node (lf 83418980840616371454885892) (lf 11409457194) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 98530627489893313900199942) (lf 974959) (lf 900825483422728244)) (node (node (lf 6936696433977169445004) (lf 846777889579302968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 131405666967751) (lf 3506487) (lf 116562057658446)) (node (lf 95669055742090) (lf 135804116164807) (lf 3539321) (lf 103360468910140))))))
set_option maxRecDepth 524288 in
private def p15135 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x178c2e045b58bee171a2b1c6030b7d158630185b488a3180422840118c020042280c6090a0111462e784508abf174c22845558ba211420c5c561031514ce2af818a8593158c0c541118aaa0442008c53300210a46164829085270b2414943fb88820fea1fec44107f90dde221837687230e5c1c8433d85da0cf21a0c2ed06810cee176833a9437111c510429f85a20a7a2eac473143515a617485d4884f0b542b440a580660292111c2d504450e1e2248386870711241c1426585a60992133c2d304cd0a8e16882a2853b0b4414e4405888e1012201c4470805098e16982628803111c20042e3859e0b8a212c445084d108e22284228843111421042c1888a10920d8c1b10581168622385a092030b4c48044a3891e128a52cc0db0082076a52bc18702b1284607480e3144228122e5c02d05ed154650882f681fb172c2a880fc8b7b0464093457d8b9a16f2117c5fb0af9013e027822e94ab123c24e4a53822e0a2c0954a51835a049a527c1b301b529362588a4b85ee29262cd85f49477037c51d4a47836a0b92522ca170be9234e02084e503b523460248330919f012418944e5817a02e400f42f785d20bda1ecc3d9079e0f8c1ef88ce87b313941ec83d511a1139646983eb1355105e16a80b50ad104ee09d84e5076a105a521c1b3024929062038748947f101c355426185a6045c13045f98bf617e251ec5050a1a13c251dc2e9005a03f450882f6947304fc048817e946f14a427943d7929623341eb8968946b0cc41998379062528ce0cb81248adf160c2b74a3181d20f12117c1bd045d0a7e274829e945f119c516c0571457176c2a1c5cb0a85289608b82648b3f12642b9c59f0ae526ee055821a85430b4415049b385a213a415049a180ee0802113c2d5044d220e4418889040e225a179c2e905e522c60dd806103e11b16199833106fe0c4a319c6330cc201f436248ab915626cc18e89a08ad708242b548ab86520c644dd48a5915628944528355116128964558a2506a6229a514c32905ed289e0f3826303bd28961ac88ab915a22ac1b388a0944723740f189469443046420149b786b60d5c4db4a1f80560be250ec18d032e049a50dc1bb00ca07c22b5c36b08e20ba40dd8061005607c42b582f88b37172c2cd4a19831a065c0964a178b96154250ac0310385284e174836902ae17544f48a118b3a154e2c1855282bb03dc0ae4a0f89120b34055821885830b04506c52b05c9002604b80910012010400f45798892111c189412f87c603f206ec6010af1035e06e819101ad04ae095818f025d282e07983c684b30b2c12c4a09804e0bd4029853f8a7e1652503c02705e9281602180c106250d1e0368346937b16144d4c6070ae5155e3028556934706d42d5c1190259028e2cf85aa813f027c00a80a2915f01b41a448a992c20d544a948a3915226a445189a2915322a41ab8355115d22a64de836b11510b9e16782e69407061c06548a386ba0d544514a01891212624ffc489038e086a1c2c44901820e124fec06d069527ee01780e3003d27e608b81b504fe04b24f5c0f3047127a612383eb01be03fa4f2c1b3025914fe301853e87670ecc1f744df89d2147a26dc4df0a0a136a4f1c52909e1153e0d681288a73166429c854f01f1273e14c81a492770bd423e85e58b2e177e2fb85de8ad717942b549018986047c13145a58b4a179630085928bab00b41f582f88b43130c08f84028adb178c2a744a1891a12822b4c48f044d159e02281dc8acb048c252c1210349127e24f8507094914de03b834881c7039407181a4814b079c0e14007800e009c4a4404f8af218042f8404d88ce17542b240078156013c02680ad018a029400389ea870b12441c2422585aa089227dc17902ee07ba27cc44909220e1a004c16102da02440d280e3001107be27c850309f5002604d801f02c205b44e7400793ca009c01288bd004e00842b4820304221f543ec88f503de15b429b85670b42001c00488dd13c624ec0b0816d012201240d280e3003d15a60138021014602740bc817700d601b44a28929120223d42f2893c8a7714ec2b445a38b96168a2f2c35913d1167e30385e48a6b18042d241cb8a6a167a003c007000211540e545d58c0217524f7c6010ad5169e4f785a683df001c001847103dd278e0138007000623744f18203042608444a488f508e207bc2b685370b42002449d80490faa07040ed822513ef141c28784f293eb04640d249e9800e000c10381ef0ad614d44f4490188e211bc48045b78a7216da004c0090002114c18049f388ce175e29b85d693e3119c22684ac93df14dc2d049ed899222624f5c0270046222a4f4c5dd08f9279e23e85a50c021772110c2d504412796013894693c7008405149e18c0215924cac45508cd15262f585488237047408d801e8e5b0454089801e85cb0b3c172471f8156033234bc04903b90b7e16382de8d1b039c11c46898d1209e413582770d191a26344871f04da1a5a344c26f04f61a22156c2ad0e59264e0d681170259263e4c9899506d6263a4c9c35d06ae264a4efc4cb09592776285850902ca05c40d2487b862e0ca4192887a93b7039c00f49d9926e125449a439187221da24ebc399071618fa4eac397071a1d624e9c50b0a12274602089cf808a06924e6c281022e04aa4e5c02f0219272610582071105) (q (ReplayFast.packedGroup 6 0xce61a0833888271ddc4158773088a0fbc41b84130f091dde1f283db10850d06015844d08aa114c1a083e514922c3a1a0c44708921f2c467882086730da401582e9088e11143c5882b10860f6c58785930a6a0d043c38a0b0ffa06f4228877708920ce43c14787888a0fbc41b84130f0d0d062238445089e0d0458688368f170f943b983ef0f151dce223844516190ece223844507662c3441943b387661dca413c03b03c628ba3b9c827078220cc423835d10921fbc284851709ae20ec1e784c90ee52c5e2eb8462959f039c11d4457959e2a6417c403f807e115c1804b1586ae0be2589c44508920d12588c44708920c32587c36905f1158e20781a18ac616520cac1a1032a049a16dc52505b52c3607483c68783111c22280e907810a1e0da828705cd14b6024831089bb14b426e44df8a52137a585c28104c92c2654a846481fb03f4584434180c60d6c1a0476d88261db250bca17161317d42594b07899212b219fc06308de0cfa18ec453063a00f418048b188e208244584b0584ba07720e6c4550399119e229831d08cd0cfe1ae833e9607097411c4b018232100257fc36b05e92bf61bc830f00320d224f3c06308de0d744f3833e83ef07dc0a3829c95f700bc0868af9803a0282518c41914612bde00e809c951706a45454af586aa11bc23e4af3801e08c22ffc52309a60b1c2c7c58f0bfd2bc629182c68a7714ec2ce4aef85a20b4c11b4aed842207ea575c017003a026a574c2f90bca11ea556c2d105a62ab21a0c41306812b9e51584648b4f169c19f4ae582ee02823e3c53f05ed175601382f70a7e015216ac7c705aa079c56545a38b4615522afc4730abe175256fc1e5004e2b7a16ac2d305aa076251dc3eb14752b1e16982cf158d2b8e030808495c30bd456fc59d0a8a015a522c47108a104be06f82470962291409744b1848e12a42584add81be2b6e008853d00ad2b664eb8759071e18d256bc04903bd2b5600c809a95a710644fe44b189920f8c2584ad1874a036a0fdc2d105aa07ea567c06101112b360bc89ca83f701ac0fd42cb863a114c01e82ca958f2b1c1454acb833e064c0964ac9833e064c0934ac78a16146426b44978912125a562c52514b706ac52d4aa5803e1394552415f80fe069c0af4ac38a0a145424e4ac1836a0b8a55fc32508cd2af601d802700ae14fc17944d98a4e136255dc0b10166007a504ca09058d27ee15d89b293d301ac4fd49bf88ba27a24d2c4b909a503c645285d1134a0dac4df40ed81e203b40d24ab9802600640504ab785a205040d24ab582820a82524ca4909590966087825895672a5c17a4a83857a2a0a558c141053d05760d58a0f0a4a26a42c282c6826f04dc216815c9407069c2a5855d1405075e05e81d7044d2abe082810b003d14ce29980ca839b00ec0e645b1892216c2556c0e704692aae08f84049553139411345b18182089a12cc4bd04b10b2616485b0954f14142838aa0954b07d41124aa38232181a54fc1d10446088428a8a9e954307441138a9f833a099209cc13905212a760f989b7818226da54dc0851533151c2ce4a9788ce2a562eb8594952707140f44a918332036a547c72d025922a6454893e951b070c00a81fe846707dc1194a8b85be057c544c55d0b192a1e05680ca950b01ac018809c846708cc00f413f829226ca09ec13d027e007a506c119080915260db8a0c8a6715242994a83828226ca540c47d0bc3151c2f04a7f86ae252253ec33709160dd2172c53105c929ee015808894f306b40964a478a62291a53bc0ab019529d62958a4693eb111c4fa4a73820e040c00f4a7182f604aa537c201044129b604a80d694d7046c1324a69815e0dda533c531144f06d45134a65812a023c00f4a63832206740924a618366035252fc11704c529760558a5b85be28240654a2983e60892513c28505cd156e0af855b019528960c88a21833a049a2bfc55d0afd280e501815e943f050c1604a13829213ac1604a118352149416f4a098a9616324ddc0b5137504a608b8128940f0d84445420d810611dc10640a381460dda4f4c487093126ee2478224936f124411243d98916086a1ebc3d907ad24ee432885b07be21b238fc2131429156e2a4855a8c1316dc2cc456f8b3615522afc56f0abd17be49288f1123215ac443454d8a9a17ba303c30508091816426886b0412214a301c89512f2082447d4601874e127a2fdc0f3047517de009801b021917ce16a8a10801300bc00445eb944e076a2f4c2e91275178e1698a248ba70ba4504412f804a04ba09dc43f027517461ae89b68b9f0dac50f45cd804e28a22d7c2cd137516461748a06877300b450942e1805a27a2163c2c705c10866166821883e306ec0f8430383561c7a165c2eb0605096e165825a839b06e40e641cf8372073a10dc2cd04350cfe176833e846306f411842dd858e0b7216dc2c705b50b6616382d885eb0ba417a42f185d20bc217cc2e905f10bfe17582fe86030bac18042ef85de0ee220ac43f08290dd6221837485931644164458f8b22163a2a6c5910a99062e2e6818a8abb17342ae45a98b9a16a22c1c5cd0b5d152e2e6854a8223160c08845478b06151a2a2c5830a8917262f585e88aeb17ac2ba457b8bf615ea2ddc5fb0b75170e30285c28ae318142b845818c0e16022e3c5e30be517062f185c88b7f) (ReplayFast.packedGroup 6 0x22b608b82668203160c2bb40fb8202001407d47b1804a1ec243bc52110ed228e2458a688f4f009c3d3484189ce210208fc4c3023d228615e8ab08593110c164432d865a1d92355c6ab0d390dfe1bf830e86a3249448c836b110d0d3e451835106c20d941a788a086eb0dd417a48a789fa1334267897a865b0cb43ad4781952a0f7c1f088cc872325bc46589791226013c4be435187220d441b189a68723229c1a688ac87170e443bc839107161e022dac5b50b2d1e16217878487d300b41f58a4b09690f9e1f388cd07ca22f21f3c3e907ce252a138cad504e209f43944b0990ae248c0f188d8908f06cc06a80b5108d2be640589e495bf06cc4ff4ad58e9a09d438e4abf924624641948856955725f41f588ca8ba700f42e94a9992e20fac4624a959296250c1f188bc9523005c57c4a8b90ca25b40f188e6865b101c3af4321864221844af8329127d0c865458321065a216a545c8690646251a544c98f04a6036c224837695030aac54049d593aa1d4a355c6af08121aaa3bec46108be1df24e4c21d03fd14fe2c880270a7d23be01e803b11dd23f601e803b11bd1cae40f872b10f721a419389468e570cbc43d885a8c9f0d3c1b0893c8563193c32e86bf05621caa35dc8f3041224da102c205139223f2327c64f056e0aac35d464f8c9e0aa432c4a81826a2a2a53ec45b093127564ea87629317149416344fd924225b42658970852713f4149415f826a10a40af437b86f60d12452c43709e1174607a812a81e3229407885d106da0da44d3415f82be1d0243ac97f13160d544c0487390e621d24d2c38f0f01163e2c789a494ef143c283821309e529be182876c94bb03cc1e24a4581d20fba4ccc01315a9265e157872a90ef148c3a5487390ee0c94197887290ef2664193887690eb266c4cb832910e928ee00e823a9017063c4054a2f8a4a205a4c7c18f131d1c9613c87249443039c55d481783520ad416e8a8902b1146e05b83a880cf01a403381a4843f147428d821d043e205a4e7c51d0a3607f442489ce9423004c00a80c286ef010c18742fd89720bf41bb83fc84b308ac12c455982c20282129c18d152103660c780d881ef04d425580f704a615640ac4137856a04da502c5830b1927fe5108a6093af045c14089e485bb06a415a82dc931f067406d40d9833a0362455c11513c9227e2fd85a0913b045c14189e491371b6c20486d490fb0a040ef4879857a13ca424c06f03fd211e19c81ff00de0352421c5fb07e1210621c8a1e907701fc327410f821e0fea1bbc18906ed207e455881e902f205c0d24837816e0e8c5274833931e227c44d8355113909961aa82f8823f047c132483182fa1422416c3ed159920ae4678a050441209e036809c904b052415148218092076a29fc53f00b5207e43e887b10f1205e0cc8817044115662bd8558903b0d542c8481980d2059c0504817853201cc537480f8876027a405c19d01a920160db82e68ffb12441d747fb807617523dbc5070a2a135a045c1d10f6d021e0458003010d1fd60c6819901a91fbe1508ab5028e02823f3c24714751f8e254823181be08c23eecb0905e91f6601981c28abf0bb42af47d3835629723d3c3df0f4d1f2e0158b14809f091c02744df85a2137a3e4c0af14f91f160d58a768f830b344ff45798a620b9a08ec11d0af11ef615b8a10839b078c0e647b7822e2c2a2e7c2e90b9d173617485cc8f630c9c1f082f68f4f0c9c17b479d88320d2a3b9c03302f60432071c0e302191db62618aaa82e7007400b80d302e6026a0c0c197031e06021ccc04303490e4e4eb863b07261da21cbc3990c860e5c31d4399873a0e643bc457983aa0992224c449016e06922a4c2a70556195a129c22b04a514be03b84390695145e15f85488a2302b41ca848706ed107603a841d06951426283850f09e112c629384d6850f14bc1434317862e172a24dca95157d013e06f84a9009e12c2223c0e702190c3607a830c87670f24256433980d607fa18dc3d106a61db2186c7b10ee60ecc19c87ef0a12145c26b8447061a20dc405883109920c943b2430d8ee60ce422387b70fde0c6c186849b10320c84402449b9622111e0bc80310a22142419884f30426028400c8578861b145c28484d70fde146c22384490f6e126c1868819103e208440e849509921d9a18dc7ef05f60cc418d879d07ee1e9c3dbc51b0a12112424e83a88f4f21043f7851b0a12126c41684950ec51e76223875e86370c6c18b880e86730ce43d3478b837629123c3c5c7160d1e0e146856a8eef0c9455f8a9505e91dce288850909e10ce65898338888b007408643758b3a151c5714339867200ac3ec433986721fd201fc373007d0ce63fd833906ea1dcc3ee846f06ba2a041ae8063088a02240a6843c8ee70dd40ca8339088a082c3e9817b08790dd63f78339032a0ecc1e487d90fba1f9c3f183750992129c5244671962e1652320c3290b21104e1948ade878319c403e864087670fb41e0437586ea0d5c19282f486eb203c412884310620f5458a435b862e0bda1a0ca9905e90ce619c87c10f6e0d6c3e287ef0a12145c3de84d709921dea164c2c906e90ce619c87ef102e203c26485170a12135c22384490f3a008c19783410f92233c19887648683203c19788170992115441343398a2e142426b83b30fde104c19c84c90fcd))) (q (q (ReplayFast.packedGroup 6 0x26760e1801303b9266e572874c931b06740c8812c81db03b41e1498989de147a4c2c9eb16011c6638c826f0e79133e06d81a3151113364c284cf133e13344cd44cf8996133c4ce451d8a16147424e40ff942e03fa308c083010218424c2c98d131213244c24b0b8a6e0d3a57bc8cf0661296e29384f2827b077409e811b03491ec61f087b10a7216740068a5a93eb06b44fa44698f4e1324234859493e313241ef89f10f4d2bce033809c8a9f1cb42a74ae584de1c72206c5bf08192b8638b88a98e121024388489b91361b1a0a3c147028b051400f44698bae11a2327c8a90c9e255c1a6894895b3122435a4ad585a6045c0d24ab78506130426c40b5836602d40d24a73852a17ea2a8ca7301350dfe28f819506fd01161bc88ce8083011402081a486b70fac1ad40f381e62c0a170c3eb0aa20b8214cc0e302c20692039c29900e6080233fc07303490e66344867f0e2e09cc3414195832a0e6220fc195083d27a60ca8ab680cf0654033483b832a20ea071c19501c5137e0ca84de8be706544f440ed832a03b22b2c1950be500260ca80088aaf06542b244a5832a129228fc1950a3d06960ca81a4826f06a415a8557026d2b460ca8399061d0016007800501092996203871094b7151409d430d842228520cac30d0329293e00981da88af082422b40fb805a03ea259c4b30be3113c23e428f895211c425985f113de037414742f189920c9417889f18b3216542e385d713e128fe1b689488fa701fc3e94a3387761002504c72d024d0e660238398940701fc50149d580fa296a4e7c07703fd262e05f801e8b470234049872c8603168c180455980d2156209dc02500ad043e09d810e8837106c1e343db87ba0f6a166c4890599229627388a487270e4c504421f843e273a3efc1ab1315000e00187de82bf0abc0af40f784de03da17ec40905f90e2e1c589d4914f09a4453455f8376157a3c2c4310f0904de0d48136905726dc415493192620f444944a278b06228a24cc45d09310e5e15182c482770e5c09d49c781ae293c0598a64935f02dc56849ad947e1aa229cc02d0a720bda4a0c0270bd10f6e1ef83cf13590f2e1ee83db079626ba446c1a9034e18c225ec88d127a0dac4ab410f897a043a2c7c4ab04f2163a2b7c02715c1134e27482bb146d0ed625d827309a5043e1da810e862f0c5c229856e900b06d406745c3891a12722d6c52b1009164648c891d06aa249220ac1ad146605fa179ca19053d06860d082f287f30f7c4a04337851204aa166c52509310b2619b82cd0f92122c05785ad0592170c1fc84148aaf155c2c382d888f7082423d85e50b21270628684f2936314ac51344f9938226c41ea89c68183030427c4ab7835a2ada173c1b50a6209fc173441f8a3e107c1e24ab181e6168254dc41907e12a5e1c78742952b02dc05883488fbb11543ee4a7d84220ce2147c28f15e607c2507c96312b60f7c49f46f184ea1bc2422c52914a9159e08b856681f7154407d4205854a0814441483586522a5c32047c192fa226410488fe8c431f0431047b586f22742303c36b120d167e0e5831c85cb101c26a42bf850a2b020c2c59f141d033e15f82e4819303240c280ce80b314842c4858b0bf2172402c84d48bab0afc56045b9865217522dbc40b0e2d047e3b68821023d02260148155011116ce22a84648ac311c423e40118376018400843f795361642165c3f7059512fe0178ae4892b14c424e43978b8616e21afc39706bd0b8e0db82e2873f12fc303435f8ea618d41cd8762867b18741cd86ac86570cac1ef83dd079e204420c8808865720341ea83e5105e106441c42f585ea203218fc4e708490bd61ee881085df0cec53e843280071f5c3fc831f0fda000c17a835f07ca16cc17782f085eb21141b085b310710bbe2ca8561107e110c1b08495073d000e3f687f9063e110c0018363005616cc19e82f480071fe418f800307aa182417780270b6e166417883610f45000e3fc831f0fda20d4214800306c20d341954003888616cc001833d0ad116ce22083df09920bc40d0840c8007110c00182f1067b16542b0833c8007110c001833d873e125441f4003888610fc2d985610a6a165417a8003067a1ed241ac4430f5e0d8424a839f0ac2165417883df0f551ed641a87b48f73110c21f8a948f6b1ed456987b894630f7c1f28838906b0f241ef83e5107220bc518882290530fb45184433887e10ca304c3d505ee1824177432b908a1ebc4148ad310690bbe21f8441094e0bba191c3cf10190c7e18f880d06561e6a18fc323063e1e7a54cc43f08820f5425382f90c120bba19dc443087e11bc19d4a9580c60cf253ec5350b8929a625f8a1a882700ec2094a0995b21d4a500c07706952746024830e90f7005c57b483b93a2077a3e0c08110750a6e14d82008b1f06ac291858f058d0a8e27482a287b302bc1ec41c78916071c2d74573897e135a27fc52709e1016e22e8521015628042b987c080b313fc24c400180b6000402c445786d6115a37dc6bd10ca25b419489428d8325c44bb83db12951af643d832f064a216a35ac52114f90ab650480ca85530ab415486b5054e1af2154c2b305521bea156c6c1055a1c023c0c78115322a521f3c3e7128a25dc1f588c694970afc53a45038a1e140c24e489f913e24024ecc5030a1a135a4d3c9d9125d) (ReplayFast.packedGroup 6 0x1a8436480191332169a28ec98d158604ac50c851d143627d4074869f0dab00cc086469f9586286c28183ed13c51a463488991065e21ba348c325064e21c2342c0670135196e32d874084ef1b54348868504f21a7a08fc13d023e2b84355827b04ee1d32334c71714ca1c3a1ddc3bb0689184e33480830102184a334c66900fa18e21a9c35312ad03ae07582388de300041d5433d867a1a8236ac27d0e7a09ec37f46d18fb204aa364c33106660e8418946c1898a147a0d0c1a108211afe4a489290416222a029c02700a51aee27487ee881b1664264840c8d67115441a46a5823e0762351c0eb047519c61cd862c8cdf0e6c4d2465b952e18c20cbc7850cdd063e0cb818e870710741c14653925e258c48488f7051e25822edc47b0e2d0ce645d8939048e2412075c0eb067116ee45d892912720b8448244d78982135a2d3c3491065163e464897b048e244222bc4570efa1a8c22d86a489fb22e4493824712050da61b4888b147e25121b4c4fd06ce0da444b44fd92ea0dac4494295852a23c225ec4fd0979153e54d83f28a930f9c20c83d688d311a4016802b10fd13f627e8a7f112d13f61aa835d111513de4a1889106d625ba1cac63b0ed20e543bc404f809e2412269c933041622421e8c3d11385122e360848b12860f944b5448b87be0f744a2447b914e13f449184c9124d11a644580291179115e34c875708ba1d520ebc1d7154910b64158820882f19c417b418f831e05fa203c3270f610fde19489f087730c9423443b5856e2752147c245051d0e96203858e82970dac0a54365873a2b62170c02d05c10a56015845684c7084454241af852a083c51d820082d3009c1fb414b88e211ea07bc2af01ed046e29089be81cb06b451c854e816b25bc4a188f90ad62242000c16905a6000405a8097012a045c0d98529093e049c0688a890532039445284d3029503be08d8262816b1fd40b482d3101603bc0d78ac3016a099a077c16900020d94269811705a60e940778a88874b06cc08b8a61016602c4093803313b503be077823a86cb05a40d98117074a00021b1c363112e281c447436386c624fc1b5896086c70d941b18948874f00640ed43a5938e039c093437f8e3209ac39242e58ef61c2c13c874082d30004172808f02d206cc02a433981de069217ec7f306d61e92172c80b02d2279216ec2dd05ca1c0c157872e85cb152415a86fc85bb197c2a4865a82d306bc0b440af8ca602bc33641af838200020b4c0010a2e0ce4145416789720b92092c6bf0d9209e43594001835e06cc0b3800102d207a44d7849f074e04944e8881f0002127c1d386c6835f136c0b3c00102ce127c1d283a713a21cac3634169800205a20b3c1670002299c0b4c42d0cf5059e134842d0002127c1d381690cf60a0436386c3074e0e941c4841700021ac435c86b70db61b4436685230916059c32882dd0b1216342dd85f90b060bf445187c90daa0bec36b8119035e0ed42558a330da506be51983b882cf0e9c1d285290a3a140c56181670e5505a6144867a82cf06bc0b3837f09ee05a43fa40b58ace06cc02080b503b500fe0e282d50366094c01f45438fb227fa239c1b3022e049a231c48f03b110b60d989af0002127c1d381e10d8e070c50b872a881706a416343b98da61b1c20586da84fb09dc13e871687331b4c36d84070da904962d5889a81b304942d180d8804323cc494892f11b624ac010892c82cf0ddc568816701a90dce3ba876f085a19aa1adc52315010d362178752861f223c49f8963118224241dc895c827b1a2409e40018002127a151c02f01c5011e02381190625019652781c280ab2c34547403f816a2962010c34d08e601941b985a7007d0006000889d0546080c50a8001098e0e9c1d282a30406124c06286fb0386004c010803303ba0c3c20b8a8d0f82181430188fd1622118c2ed85430b3601540f188dd11be0d6c45941b7838600541a4413d87321c5c13e86f080030a8c1018a150001034e194886a814324d442c81e311b5000605089bb0a3a140c56182a304060e9c1d28493018a1fd4302860301a614c40db837f01aa1cac0e180b3152a00840ed8b1111fa014c000854503c6167446e88e1103a23aa069c2030c06181440580c501a6070c009801700420c3c0ed872b11fa099c588823b051a014c000853d03c627bc44088d5116223aa069c80b0406070c14580331485028628e82a304061aec01880d301a201ac53e82010142295420b814113a604f235dc203108d081610286bb11052c5621d83f2946f1f543cb83290fd50a8e15188198a0628da3cec895041625e2300c79d07ad0ce656184b08547080c19c86010062206453381b3093e14740688a8915aa1cb404682a28c030ce4062849303c2180406b83a50c0629840598af903ce2c44302800106522c4e47a888b04122522000cae700012c4622a8453061e237a19cc84504060ce40d982031016087c4674607910a181c4894579836a15e2587c98f024d2c36017812a89ab148426a4ab1951215660178558904b2ac448044eb89d62092572c06701412a460ca83128327064c0d180d4919f14a424e489f913e233a188c1950621030e00e80c2935b26b4357414b9512019c0a542a3858a2a4411c82a2931313b44c44a8981a603440d240bd817a2abc0934a1780260c3a4cfc6970661)) (q (ReplayFast.packedGroup 6 0xc2401a8a8902620e2407a826905f627e418a889d00f60f24062845f00d22b3c0a483c708521b5c1718a8b015e028c36f87110cae1c4c164870c85c7190c34342b980aa045c0d9812d05c60004188810508b6080c02a889d01d6045c0d982d300ce0f2406286fb0426084455789c7006a0ea434e830b0836117c0348a7703de097456783ed07062bf4146840912ca0ae4253897a88bf24a425f88588837117c4b6430b86161db2188c055022e0b4c22d81b305c6042c57242e388e60152075c9d700a901a63d284bf0e8e21aa02ac2e301d601a40d9845b011e015428b86ab05150b8e0e080ea85730ae425f886b10be0d543a942b9927a251c46e88f508aa157a150c85911b600ec15042b1932e1972150c92910b216e449a411388fa17942b440eb836603ac2d586d1022620dc380411380d203ac171812b0216116c0d98acb131a22ac2f982a10df6044a150c1b301d6116c03482e300aa01b437d84db099a0dfc43a875682271aec15840eb88b6285422d80690366078414281e70c7603ac41b83310de62ae4243831281d706cc07584870b7903ae22d803107920314089812101d6156431f411388b606cc0938a1d159228241f983f102260c44035841b0e560a8415883390e1103ae363870901d624a442c87fb11b503ae15982b90cb901a622d821300d216b433682c505a206cc034845b1156263450c85f301d60e5a336c0690255190e34a86ad145e192a31fca3715120c8225fc053004e1f1a14bc095011e2822034c45b0426116c25f871f08b601ac034801d002a0a141cb82c513d60a5c1f844bf88b612fc22d81b300622822243c5050c7e07ba22dc45b15bd02be3a6874b0e861b8c321811a81470ad433b866d015e19d424380a3023519de15a86768daf1c2c07a850504ce08a43bc86d70e811de612887790e8215ec2c482da8daf0ad433546ab8962141628289c08b3f167c2e6451b8e061adc15b865688c3000423080d688b704140858658885f1b5c21786cc852f0b4414b8abb0aad016622d805888c3146c06a445f88c2117c3c8446188c211743b144498a2613ca164c1a905910e0e22480b7070610741c344098d56102422e845e88131d8c3c684090f21117e22f87648f4b252c47a8907051e25223c7c961125e23dc10386528f0b201453387d88efb14a453b849c8eab078c4bd441788e2105a3a3c85310b221b414788548e7b1db44c2472983a216c2393c87f1132091c442472591da22cc12388d68e37231c487824712ed187e04f802f0c3d0b8617089768e33078c4724567909a078c44041f78a2a08920a2c29d03ee0512004c1030011156e1078a8c851f081c1474301834e156a175c2eb060100fe2b3803e853300bc14c431785d60c5a380caf703d10b864a288c705c2243a37ac07d0cad1bce5648372885f10bc328462380fe188a1e7c3cf12950bc61ef82f08cd31bcc3664373943a0cc42de8a90821f043c1b9870e821f19a438786fd0e261c4408786f682530a0409446f38c4a0e6c36c46c9959e1a3408b89e88d67063c52845bb87ae0aa42dd4009838a0b54004459f8b3e164a34fc677085e1e3a124c2490d3d038e01980e28d4b245c49382451205092635288cd049224e2352c24b049a22ea34fc917124e093c45c469183c622ca345c69701820762341c9ed11291a060e98aa48cff24d4264893887f3251c464897b0fce24421e7c3cf07f10f1e1f7867f078d0f361e689688cff29141f9467d91c6257c0f188608133026450440c38bee038c061810c8c8f26dc50080c088430124216882b10f90e5637c86ff055619520cbc421032d0a9e1538646871b0e341ca4673926a216449486b311b514ee29d81cc8ce3213c42d885505c221b20bfc199032205fa1c0c33307020cc2337c4e50449196655d8a60817b08840c8819d017202f2326c2fb0a21190e51385ec8c7f0fb450d438d8cde18fc1c68642817702ec4c54645854e1962232c8ad0515107620e846489f30f4c09343db94920bda1e9c17102ca06921e8c01b16090f2e1ed83cb07a20f941e943d187960f444da43738c8a1c2a0cbc19706e510ae53485a105150f6e27c83db13720f344e2442186e610ac21886728287050c210464588561c4a31dc68d0472044c09340c980fe03221e9c3d3135518ce38586710e29187e0b68af28b871a0432282ab0d050eae00083ab093d09be0bd8a3c84d709bc30f827904d61c9a137c61f0e3609bc3a343ab8b860eaa310c62500fe19422bcc63b00fa19aa139c5790e2e1c0c13986f68c3f1c5c38082730de9184636186db04e61ae20cac195034a01bc00f4579933609ac13c872886ff0dfc2bc45a780de19fa2bcc7170de609cc37f451d8c661844310446586fa069220bc36b082d114e46588b5041221fa08fc1e9023d109e2868a6a882f00ac57441c98c9a01fc30f411f8af2047c56184dd084e07244228821103e09dc490411f8af2105c56184dd084e211408f44179586137421381c9108a1a4424986a510420cb448c88571246246c1e4802708a611ec20b442783921b4419983310742208434b848f131a28a444f41c9958613742bc85e3027a14744c684271586178c55f8b09092619f4345891910ae236449181c9004e00ec51684648a3b2b0c2f1857909ba04f44908b09093e0e840958ac309ba000428e89ad0212) (ReplayFast.packedGroup 6 0xde4457428f86d6086a13fc4c91219035e01280d68473079c34b422d8652078c3ee421b841612ca0ffc1a915e1067626488e8833325ec254891082db18041f341618912086a079c5210931013646288bd009a17d42cd87a7109d01360b080f302c222f446283df09920c9425a84ad04921134253804c82c322f446283df116e12a458340f3835e22d445e88c507be232c26484ad094e230c2fd828d0ad621fc38f81e105e20d9c1aa88c715a622fa026c8c313d603cc12b88b3009a213a0a5c3f50821050e23880230bd1050603880bb069103f606f84a901f904c621d843914b904b64aa8355128d049e0108998822b008400d40f18a520eaa067c5a703fd011e24a81b50f0a0b3c2468373024e011c08a82e714ce118c2988a55148e124c39580f1019e04b42ad8495091a124c38f84690c0a180c47e805716222b9a096c71f0ab6181430181e30ace039e10488d4819f124c067871f0ab61e04073884d10a6105c42d40e781ce078c2b388d5082e2372067c0cf0cf103c64bc886b11de23ac46581e30b6628ac09d40e7912a23ec0a58946817f03a458040898eca148c39c4029805202240aa800f01f102760f1856e80871e1c2ec402f86ce0d4a00dc2630086027c021817702f205b40b08a15033600bc30f887b013a0674036810902421b2456a81190786136c00d812d02860afc154826b01e1024648289390482245a033c8db10b200ec42c892910e615ba021c1c10011006e0a0829c8013066c01780910242048c07382990036002457588d28037024400d827f0506066c091812101ce0a640cc8211042626cc2828acf08c9006e1098091024200bc0cd812300ce08443be80e70d1a15440cd82990332019c101801b017e010c566833106920ec41af8131025a194a0c6c91112f223ec147897a81cf066c0488123005e04840848684812308441168acf13f608b401780e70426084456782390122045c0cd818d0d0902460178091156a0024213422d89b608b211ec6a5047a092c48a422d8422084c37d847b15821c5c352868904ee2404130842d06610736010809e8337066c0e641fb81d220b20e6c7f703f607343ea41fb95de2bb43fb87cf0fa21f3414787f2839b0f7c3f2419b95de084c0fd819b059e05dc1cb404d83c601340e6413989c608b409c414185a206340cc814101c5094e010863283ef241c45e82471295051e0a389b283e30fac2e541d992f221ac2cf89508367018c57a85e114f5068e19883790665040608088a2833f07bc1e989dd089102660488098832f00841d741938b6a0be20adc925110e0a5448c414980c603420a2c6230d9504c620284010a1a0b041e2412d87920f0c1e540ff8d3e1dea07bc3d1160503c64c08983130e0c6c4bf40ed8de20ea206dc28909b5016602c87de81b312ec25585fe81af12a406f80fe81ab07fc1cb40d388e207c2068c02b068229ea062c5a1080607dc56b40bd8042026a05bc72d040207fc27289e88167091c3f140b184be0762051c1a700fe056a04bcaab1291013e0278938812b252c436832912f5023e069894880d322641b5894a807f1e043b7403587fe1312010c03f0042023c04a80690a26142c01a8103159a13d204ac021007e01a40bb8192811b058c252406b83ce2852034c021006a06cc0358069020e040c06b85a3012d01a60358069011901ae0108035036600fc03585a3012901ae57c8069804200d40d9806900d60484083810301ae025e55d829880d701a4035409581a20a62047c03f0042040c0838658811b00840d980d880d300fc09080210206041c0348ab10cb101a601080970cb100fe01081b3024e28942d18a608043008401f803515f601a4035c1b3161d00fe03480d6804301a40d98021131e04b2010c08d014601a406b80950642023c0d980db144a02cc4ed825304260844267803f152a145c0358020814701a4199408d80d200d40d9800113ae29b4142828901ae036c12980b3144a288408680e906660c8403d8213042201ac0a2808d134e1d74332873b0e461ccc3b381a901ed01a60348ac9014600d457d8192814706cc034819f025a2b1c0d98069033e04b45648aad0fca068c28c8035051229844e585f701d2084c51b8a1b01460cb41d18312814728dc0cd82cf066201ac3e8406980d206cc4c6812b006a0a8c57c406b853e02f2034c0a300d201ac50a40a380d201ac0d9854280d300d40d980b10366028c0358269006a2b7c01980e3021a066405b837701d22a5428b80350002031439584bd00d21c1439b86610e9e115c09b89d9084a1d4205ec39505620ad432240a3806a06cc05180b181a2023c04a82a31411028e1d1806b036603540598a2500660cc455d831301d2145c215406b836600d405180d10546275c06280b1054628742de828503c2079c0188a090c7603b403583d7072e0a7415482a0816306cc14b40a3806a06cc23088370fea035418a8331016202cc512803315760c4c1a480a3087a065c07881e1018a02f44a240eb807612fa05ec53f10cd02be4648691109d028e1df831e812711c4089408d8e2e1c1c37f8655072a1be4498835a80d3251c434894f0e56174a02ac5df0ac10126024801e806b00d408481b308b6024c0468a08806b116c18882b906660e8c02a811703660b4c0338127025a03ac1988aaf11a2084405e80010426)))) (q (q (ReplayFast.packedGroup 6 0xec41d78315017607bc282819f042a12c409081170a5e04f405041538132042416188190042054c199835e82a70c841998a0f0eb502660d682c303de02640bf818f02a502660d6809883e3008431241b9860a2c020d2c0210c29064e0108578816f1884366409b864a0bda001c7f9016e000c17a8003016e28c43fc400383e2008405b8003004e069400d80b7000607c401387f90136090c10d883881371efc0c987c28007008405b81b9087e1ea440a881103f6201c03680030b8a10d40a680310135000e0dc87a90042006c0e58003102a02dc40881fb100e07c4221823110060de41f9877e8463110c18e881283e307c43cd41fb86b20bba0f8c0b70ff228c405b87a103e200b40c987a283e300840fd81f08437064c41f41fb80361e520f8c1b90f2506960dc87af0f5a064e1b38193086502de3eb823100061fe410d879f004e07ec3dd80b704b618240f8882f0b2610640e58347034a0de440d425b862a0c6457e881a83f71e7c01381fb065220f20fdc7f90c1207ec417421b8ff21e641ef821a816f1fe441f87bb104600b41f580b6846306e411887a884870fac10dc441043502de05b85a504c908c60dc87ab03721fe422083df0f26086e3d383270ac50866074877283731fe410c87d700560dac54c87e1043206e43eb802b06d60be42cc85c104b616fc21f821b0486110441c87a1064e103a10dc2310fb506e63fc828f037228c440841b984321fe410d8291052603a40dc8829100d06e61e4844308de0d7419f85350bba1dcc0dc87fe85270a4440683e30f650a461e483df07d61eec074829106d6110c21f87750656279c411429184161dcc400421b843600ac1ef882f06d62a62147c7f907ba0f944064219902a1fe4015883f0432212a12dc36d0865090e20c877484330f7c220821884630d5c3dc85a50f9508be17b8a4d0b2a11344f9421b8646202210cc325081a0bda0e7c02b15fd06962218441007a0c6417f40b786aa0cea037c1070206228454186c900de02da0ccc7df140a14420cac1ad147228220c6c1ab0559031e27281f50e5a031a0c5ca5314a1061601083ac808301040ee416182c226f414f4173826a0a420b4c3690a5e12f204ec09d0b4d023604e808c81c702740714153813a13e20a8c09d07a5030e04e80c28293027420e413f813a0652096c09d0d81044e04e8988808302740204111813a107a07dc09d1075039e04e85ea81c302742ab40dd813a147a063c09d034902ce00a8444815f24dc444836b125102864198919110e052448e4093848609144664087871600041c940858b12161411785810526096a02fc6811551014e29484a0809b0c543da872a8017002c464402981221c5a005c04d119900260108262800b02740f080931446086c0058005112a1c7c1868a1512f2028447d820308e20aa40c68009015e044c096836706c222bc4fe89730cfa0df409f86a302e608ea002c00b12f2014c0508093001623a401d87e90fda288c10d80270416173c1b585930b3a16642cb89e10aa6151c2e385df00aa00a405782a9051e11f423f82450896113c235846d122212b4346852104ae073c00280c7030900162a38087000a0864042815102a615dc2ba805f0316140425c811080a701ec00580931446086c4bc85cf0b26037402980e111f6180c05940e183c2070c00a87d9015e002c0d78201054606642c7828d046102ce2e7859d0a8e0dac0138ae300a2050a029c5cf0b2e177c1b58203041e158447d400b81260784511821b03c617342cc85970b8e177c00580af0fb2080c47582a900a6159c1b5847d08fe113c22e84ac80a7078400582b1015d002e04981e11446086c2e685970bbe0ca40f182a90016220438f830d142a23ac05088d50406093c23883e908ba11e2005c2a90126288c10d85cd0b3a15142c9832903c60a5407d80a111d6002c02587e711ae014c07080b314e617ec3c188d480a7009c17480110571002e47587e700a6235c00581af01ce05a215cc1af11a903ee194824f02aa03ea14ac0931446078c1b588ea84370aa41ef8a8a81671c644b2409390da21a442d82b9015e0fac04980170062159c435836b0b9e02cc2cb844f0952129c2ef885510c608ec146856b10a629cc05081b9841611f2059c869057202bc04980310ace214442d83eb05d211540dc836b0b9e164c2cc859701ba1e2c22885c70bbe214c237885f052a268414680b310aa06bc050824f04350a5610182c881270784428886910b60fac0dc81c3040621ac160884d0422214c238809306c20d541b3886110be219c569829510c62174253831685830784428886910d6070c101885b07d60ba422a836b0b9e164c2cc85970b8e177c160878b10a60b2610780a1049e12ca160c1e1038621ac42d836b0b9e165c2ef82030be10ae60f0886910b60aa43ec8203127621ac158856706d6173c2cb85df0be221a442d802b0df62a2c26483da856300243ec42a990da1d5447642a391ae21540f1891081ef079c07b42a18992233211ec0210a39033e04e80ce828b184c0a28650812308f4048419b891e1ff204ec19b0faa0bf416a87eb0faa28dc3cb803b0139066e0cd8ac8853f1494205421995c6021402f8218853b132c0f28466827700ec09d84c905390026010800882770cbc09d429d94560a5a14cc32712dd0a5e0f18994852b) (q (ReplayFast.packedGroup 6 0xcc0b24125824a24d209bc0010ec5049642c812512660fdc49c412590b2079448b410f8b22043a020c77d008102260238739024a0a0c3b282690026198c0ff858d0e120ad4044875b014e1d8401086350ea60d3450140a78a522292044c5290026008431a8765024a09a433182d701120e9409b875f0ec2130c27380dd091a029c3ac41259326000416b819f098e09dc09280210bc6297c31a81c5045206ac57885851352160433181730eb20f6442286e482e7123429484df01ba1cc427082ab02e5067e09284dd0ec9049601084c10c6a1d94291899300020b5c26082770ea6198c03f818d030e04ac07a88170e11029e00082d704ee06ac16385290d3a029c52a86e4814f16144d4858d0b06228c0e382fb0eda1c82000c49f0712004c0004007800e029c0548ada8003198c00084290a12233a000c19f01b60b5c0448125000218d40d582c70b1a1c2415a8a030ea5067e5338738833715fc12c4195939e0e5a04fc0210426027a0c7ca1303f9050e1b58142830701fc0c1412586fe09a413b812503362a9c52a4125832a0224092818f015609a41bf81170e720ed453c866704f21952092c277038204920cdc6e10dce09e436e4195800218bc31b82790c55063e1c4849e81db0084076402b80560dd20c5c13d0a35060e1c78a868303136c002847b0d5d05fe27e824d048222da0a0c021028105ee0d581a90c2d05e61b4876e82ef0084575411982320e7a0baca13143e0b1209fc021027d05c622a8ab282df222c44a884d11220ee444c416b86f2026a0acc5d102b105a63de85870ae20adc10641658026111a0b1c50f13c5056e2be854b07f606240c180ca82a30ebc53783b08293093c45b409381260ce209fc3b1027d05061d780ed871a026a043c0ed010e026a09fc35f0135007e00f81d3155101060008040827b0ad415986508277009c11640c587da086202ac20700a9020e062840080b30e7402c40818102189c041861882631a0c448412980260b12083c10706d1043e4928857123224742378940820f0d8c08384bc818728440614109891e12341d38348820f052429b40358a2a00d41c34091865e0242081c32f1329026e507809b12bd03ee01088268137218449f833301f6242404d891f12c6173420988e30b2a175c2cc85bf06520a74265895b129a052c296409b927e009c07b88e3000a115404d896281f721844b1893f0b9a16642e384a9160e256a04dc93f12b6283c04d84c9093503be29d85cc810301fc040865081cb223432f40d792f225f4264896e8037008400d812a818f24b44948355126d022e0e8808b153e098428a81f3044e2b3c53140bb80fe2b12008c04b00210286019812a81330084020409183c604ea046c021067901e60f3882080df16dc38740418026027a017c5c3005e1924157868e805f0ad41534017800a02bc3394003800614ca009c0130382010403c802f02f6005c0378090808300bc00b8041011901be0378ace805f005c26d802f01320af40fe8079087605d40be8017002606c40a6878102b604a41354099802e0924282808d89b2176a03cc079002e04aa03cc02f002e004c0f78a3d057a2b3c52f816f02c603ec0f4403f93b603ba017c017005e07bc095817702120da4245876e805f00fc0178529094500be01f808d070a01e40178021029a0e3404c834f12a624bc49f8961111e082c0d94099806221ec13184e513ee0892046c4390a5e26dc1a240798872005c00981ad037e02340bc816502062a3c02f84e5018e12441a28078811b004c00b81bf005e039201fc02f087610e400b8013004200fc04685290a4e2a9c1d789b70c8e0c1413184150d1a228404c408d8042004c017803f033610ec21c80170a0a13cc0468aa10a0608dc1d784d90c8e0c1404cc091021d00fe40c83b0805f29c400bc0170a5200bc40c8831093900be00b85291032127442282c30a12123421c843b068a12f404681fd01ad005e0098017005e0b0c0df8194805f008405083b1062a005c05d802f0132041c1028169007d041e00b87810da5026600b8013014200841d8831503ce0ebc2d881b1017600bc13482bd03fa026406b80e7834612f206bc0170e161dbc36683d70f82114c09883eb03ed02661f383690dda1cd439f87710c721b2c0f6815c805f00840d8814d0062098c413887b150621041e2823b07ae16ec338817d01320b84017876e8177005c58a40a18666005c010835f12c6230449f832112c20fac3a9836712ba10ec3ad4099917a252c48381f701ad02362748878802f005c16181ef02ca05c427d80331032085401081030242054409f80bb0e560cc41d78b0b0ea501061378504802f005c0f78013004220640b882810206041c090815109ca02ec42483af071a18ec507878e802f05ec28484fb119e00cc0b780210206023405d8141075e0d3c37d83330ea5004e04c87d90362004c293818a8027026409e81c3002a005c009843908760d2c1e284bd07ae1dba009c0990386005c05082bd047600541008013027a010401081810a1228f424e826701ce26dc1c683af061d01060508099008213b40b58a15000a0da4350416b81322672020c099014213c40ba817d087205ac0208005038600541a58153897a1a8209ec0991429028604c8a150d6502660a9809909f6041c08182c31032080c01081b1029a) (ReplayFast.packedGroup 6 0xc1c1828281008100ae0088013039a00ac02e88a700f9017644c88910fb2222c0f0889507ee2132015c1cd110e11ec03e40118026073401683c90006003c015817f035e004414688428057004c0e68063000201740cb86fb00260734234813f098e149c26b8331034600ac11c84bd0b1e07dc0c8872480c700c41f8405d80020ccc09f402b8026073401583f1006215cc50540318056004c018836900ba2264449889101fe132444a405d80fa01744bb896b099225ca02ec193085d00c6000813f0056004c1f68031141627ac39e830502a203b2018c00f0e4e163c03e808103f900b601681ef0042004c53a80310006017405b80af03250176105813d03921d02018c8991112093c122887f00622212016c1ef00421aac009847b00fa2264444824b110d00ae21b81ef114a14ac094805d005600b401884ea80bb0004452852b0252139c21b8175147a00ac01684eb0d1a1b4408e8aaf06860502018c68d05021f62016c02b086e063c27380330fb213c428481ef0a5601cc0ba842300ee0ef400f402b886e0fca00dc209028500462f7824d117a21fc2b588b4801f0254004c94b002200241248037127203dc00188ed001e00fc01880fb10da256401d83550add003e00188cd12962264034820b02aa0344007805d00c625640b680f88013000c004801112962334015871f013e006c0f3817d10da23b40fd83e7157900ae47f8471129600b43e080690bd1002646681af122a08fc49380111296000c436802b11da00ec2b7800900d100ae436820f0022252c46681e700d6267403280f70386226412f821d002a0a6c06e802b00e100464a588cd005a07840028087006e245438f823f01be2264001892706d621b4008820f151a070c4ce821d002a097c14d80dd00561e0407c402b806e23340ab84ef0e3500460018899039e164c1b582e90f8223fc008802a810f00144bd80f7124e07944364081848e09fa03ac07503ce11ea03ac7810d5101c6203897080db239c0ce88ec80c3018403680b1096101b63958781000a0cc434d406180021e0414382690dda1e2417d8821000a06b434980ab0a4a06340cc807b0d4e05ac0a94053800204fa020c6c5025900fe1098031008208440098127028e05dc01f812702ee04540ed823b000a00dc3434041822a084c0188211002601b40bb80bd00ba049c0a3804100260afc16e4041800223cc49681bb05da04fc18a88bb03c204ac42c81e70502009446d823500762b74482403f842200c453b866e807b00040a040398002065a01bc3390126052448a402784162132001c86b01ae003408a8897004625e40138949000619042cc85c7007224940f28ab3089a25f401b89130766059201bc03712f900e64be800312f2252432085950bae009c14b88eb01ee244c01bc96f095225e400189490c8216642e383df0959009e14c8948801b25e44358003011e2524095886b012e003448980f711d6001455e400d811e252446587e712f9000e4a4896f064e000c08a8363097a0da4006897d0f4e164c2cc8595039616fc2eb80271052259a013c9790992040c16588eb12a2052c022400d87be25f2001c00306c6193c018801300d9000e000813f119625241f08327000604ac19880eb11d603dc11c82570721000e1c488cb12920f84193802705ee00f42ce89510a8a25e4001805703c200140f28697124a095c12e8390800725241f083270fe2003401b80390a72053403f81a7112e000c018806d013e053c063403d800225241f0803d06320bec25f81d906620dc41c780808033159402440018002006402084bd007e1a82023c96d1286219409d88e6807f000400c8041097a1bec0238331007e0012023c49f071200640008699011200143458086807f21144104019803212344674019803201c41a44019869200fc1a2801900ea0384043854f008e01040008a35085610641f38178807f014c000811f0212021c561811f0002234409581dd007e076a029c001036d0136009823c803b02a40664001808221142498001119e12341a48013002a127c1bd80a7003a04340f0816f0a9207040a24001893e0e2424986fb026e014c06982fb097a000413480db0026011c3a080e50dd21da43bd88a3140a2bc2000c49301a62b0c26e849f071203c4029800103d2071417d84bd08f61dac375810107b100060f4849f00c20134000406183d2127c02983490032077c249806101a501b603680bc81a70cc40c2406186f2018402285a1104a130c0cb80d30776058c08840d386f214a40cb4061808a1684414812a80ab11c4030802300ae2b6c29e854113de114402a813901a506a64ec84fe834b004c32f4191800a05c2061c1910185060e0d3818282071324081415f82be05ca07ec24701f9040e0f18102830b1cac09b40e5837e06940724081830a026a014c4db08f600a203ec0810cd61b3c03e81a8831f273c0c740538742014a01fc033154a007401f41a5835606920ffc331027d07f646482a1118907ee4a5836712ed0086010880e82f700840bd415180420542061c02101850206010808081cb008407241ed80420f0205bc021016d0516010814483a7008433441c9804207220e3c0210cb506fe010888c8367008431641b1804218a20d6c0210c3506a6010863c833f008430e4173804218c207cc02d01f215b42cc82f882cb))) (q (q (ReplayFast.packedGroup 6 0x5cc00e801f038e1d0c05686ab03520a9415d84290e5e04d40258300803f001c0d2800b0d86007434a81190e921aac55b81a905761c74397826d0336057a00ec173003a069c0d2401d834a1d34020802d0d2a1174010874502e6012400e8a41003e1d0c08d85e70bda17e42c1851105f61db45068271096e00a200fc0210e8a1d3400e8a41008200b434a845d02e601240298aa3060a29bc3a084b70e3a09c402d86e301820cd400f85fd00530134268401f80fe10c42ae854b0b52032c1b7818707c2028a00ec02d0d2a1d3401087450c1e05cc0248053062a00a43a484b9007a0dc402780f30906121401885fd0afa152c00e874100fe056c06583b70312007a018c695005a1d34010874500521d24020845d0061013e020845d0bce17e4018403d82e61d0c01e874080531d340b9802d00a61a5402785e70bda17e42c180290e3a29bc3b6864d0e85013e029874d0d2a00b4024811b0e8629bc138828b124101362558006806300c40b34027807e039a010c7410042004c01383688043013401f8020809b1d04024809b097a014c026837906610136024803a809701fc3a04049805a05cc1cd8740806309ec003402f854a00c401740478186038a01ec1830a9a046a01dc03901350076025801c806307cc0124029897609d422e84d4800f00a400382690baa1c0c0d981ab0062149401d82df0b1a1574385800704d200f416182bb0cae1bf403f813502b100f601887030a4a1c2c003826900c606cc355827304fa1a1c04580130dbe1f4c32b403b8e06001c13482a50d5609cc13e86871432004c09582dd006607a417989b303aa08ca003c007007a0a1400586b7007a00c403181b30e0614943ef803b0dbe011c0c68187031202b438685b1136e2a7439481c503d61bf437b808500260b72023c1b30e1601fc00986568077000c0d980310e061f7c2c585c90b0a16044d4858d0a96002c35b803d03c2014c18a80630c161834244830302ba0b342d787c503d6115401d807b042a01540d9807f0586195a01ec07300a600f438680e70e1500f61b8803c800f04ac023831510ae00c4031860b0c1a06cc00984db0cae1c5c29080490e061f7c2c685850b16152c4d485810b9201340f080070dbe122405582cd02ba16bc3e28497076a116401d807f00a9001e02681e1036600c402487030fbe16342a5855d09b61c5c29080130cae011c18a80f500c6182c306804f0e1e1c2c00384310266028a027c1b300621f7c2c6854b0026195c0858105009e1c340c1870a809f00c4248805f0e1605a435b404d8366004c32b86d10e1601fc01f88868093002c2ea86b6808f215c0d9870900a21a1c26d8717008e24844d188a8808f1c5c0d980130cae069c07a803100c61c0c29287df0b1a162c2ae85c900b21ad41b2806f09021b7c085810500be1adc0c5807714ae0ed2014c00b0d6d009e01f81cc804b00fc10a401f85d60ff200ac0690017080c04c8203008e00a400186fb003e095c141828113f21f640e180130f02287400a800b004a082c01380f704be0fe402783971392044c1f9807103da117403a40278052000c1018047003e0a043ec800b004a082c1418005009219fc357401f840600a402680050df6000c023801f08d21e0402486bf004e0bdc033859d13d615141f8805700e200ec23b808111b501260028003008e012403381af08a61f04301802500db0dac17840678f0211a400286fb00060fe4033807d11da01b4392822e80fb0bdc2ca85d70b6611dc03e8abd01fa21b2033c8550c0e2af446b404d83ce2672024cb131296216c4a388bd035e04bc483401f840600a437d804700661f64052812102460784024801f1116252c42d88dd128e008c01d8a2d0205007e0f0801f0f82180c1fb8604803f080c083809d043e033c00f80e9020a021c3b7404983c2081435f81070102019a014c04702560124026868d0051013610186d103c207a40e886bf040a273c25e808102490126101812b08f6136c0098a190da207a438b8049009a27e4008816501660352026c20303be00442fb4049808e04ac101847b09b61c5c35e80130142263436881e903a21a34024801101c5012610186d103d2074423d84db0e2e004c50c812b036a1d940948397066200440fc804901d201341e7808787be0f32026c26b03da221a023c8910112000c4b68865009a0c54023892103ca11ec4b8894309ee20d40e7844d0b32171c4ef84af0792122c1ea878104820594062890a808f013418a88910112000c10488f9128613dc0d781cf121a166c4b881bd0406250c174896d09521f9c46280a511ce021c023404d9122080c37d804c8113134c001408788aa11d42aa4027804e2162040c00304161e74178889880fb233446482f1117901de37a81b2800f01fc0648007031901ce01f8a14800300040bd407180021e22035c0010d5901a600086d880cb00040e940638002094a02ec0010119010600088768063000438a402d80021d2a015c0010ddd00964488895109a00ac012888101222262015c3e1111500964268891112a0cbc0128899026204bc44280f7110e09340f2822f1115003e007824f054a0924464803701ee22cc22a800310fe001423481fd0df622f41b58ab28023004401580db0fb100ae0008013039a00ac018813f002200b43ec83ef066607fc27784ed032e) (ReplayFast.packedGroup 4 0x38c1c080468033070400c4023804e12f200fc4690b1e1c9c39281f7099211541b587768033006442b803f062a080c19983311242249c23d888706a2060448c802307be06841fa8045021d00661998019000a007c012c04100710066198828b022e012c12f802f0066048c00c803b005600b402480250842020c283850f018a13c2017c007066203dc017820f006d00be025803d007100860178020803f085c00f4015842e0052023c217008d013610b806080330064010404b842e01e2024c1d7004101062d88020807b26dc010403b8aca008201ac221004100c61118020805b02e4010402b83ea0082014c283133d009e0d1803880030b6416d8000803f00a401080270712067c0558013003a01ac32586a10176007c00e402780ba026a00ac00b0cf6036c01480150016009c1cc80130056273450e8a25005a0c140dc8aa30e7a00d40ca8504805b002c032803a8057002c013839900ca026c01c8013060a02fc36a4015802a009e0088006802b00a400a800b0026194407280210056002c14089210d86009c36d402b83e200ac13480070d861b6c35c80d90da500ae05586c30c222a4c0b04029949626c4005867a804f09e4003402180561ba40d8800b0736026c01c8053004e1ac200fc2b5000d007600e86fb0e7100760d2800b0d86)) (q (ReplayFast.packedGroup 3 0x1600086da80071b4c000c0531496006426d80090026006407a84c7062a09a414480070506048c199801d005227643db8389000a01ac01f868d001a003c00b820f00020f240134001800a000c000896d10ca02d44a188e7121a08ac077400f854a296a000c0010b12162c2bd85c904aa094416684a9001e010c4ca400f910201b446e400d807e00140108031041e005a004c12b00320a0c19b8007144a0cc411c8023066208e40028333071200fc2348315001a131c0268009001e0fc400d89eb03ee007c39284f702e1008e01a820f0d55006600c803f0666008c172401b807e24d41078947112a21a400d88fa804f) (ReplayFast.packedGroup 1 0x2001c004800b0f0200340014001800a07840f3805300020094199400589b6002c23d80048003000400a400d80020042004c0010fb1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15135 : (runProg 6 (evenMask 217) (s15135,get4 s15135 0) p15135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6515 u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1074 u81 81) u117 117),(R Z2237 u108 108),Z3866⟩,⟨⟨Z263,(R (R Z6918 u24 24) u88 88),Z263,Z263⟩,(R u76 Z1428 76),Z2806,(R Z5223 u90 90)⟩,⟨⟨(R Z485 u12 12),(R Z7445 u98 98),(R Z485 u12 12),(R Z485 u12 12)⟩,Z1788,(R u63 Z3247 63),(R Z5535 u90 90)⟩,⟨⟨Z719,Z7635,Z719,Z719⟩,Z2010,Z3589,(R (R Z5832 u48 48) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z6600 u122 122),Z35,Z35⟩,(R Z1176 u88 88),Z2343,Z4789⟩,⟨⟨(R Z298 u102 102),(R Z6993 u98 98),(R Z298 u102 102),(R Z298 u102 102)⟩,Z1497,(R (R Z2909 u88 88) u118 118),(R (R (R Z5281 u48 48) u102 102) u112 112)⟩,⟨⟨(R u76 Z594 76),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u76 Z594 76),(R u76 Z594 76)⟩,Z1830,(R u63 Z3269 63),(R (R Z5613 u48 48) u112 112)⟩,⟨⟨(R u79 Z753 79),(R (R Z7736 u98 98) u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2062,Z3644,(R Z6015 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6684 u108 108) u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1292,(R u63 (R u15 Z2420 15) 63),Z4887⟩,⟨⟨(R u79 Z346 79),(R (R Z7088 u24 24) u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u126 Z1542 126),(R u127 Z3051 127),Z5366⟩,⟨⟨(R u79 Z647 79),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1896,Z3353,(R (R (R Z5721 u48 48) u102 102) u112 112)⟩,⟨⟨(R u114 (R u82 Z903 82) 114),(R Z7833 u108 108),(R u114 (R u82 Z903 82) 114),(R u114 (R u82 Z903 82) 114)⟩,(R Z2131 u97 97),Z3729,Z6156⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1388,Z2667,(R Z5148 u102 102)⟩,⟨⟨(R u1 Z415 1),(R (R Z7312 u24 24) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1631 u24 24),Z3124,Z5454⟩,⟨⟨Z702,(R (R (R Z7550 u24 24) u88 88) u118 118),Z702,Z702⟩,Z1936,Z3465,(R (R Z5779 u48 48) u112 112)⟩,⟨Z970,Z2151,Z3817,(R (R Z6379 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z6547 u98 98),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1086,Z2250,Z3884⟩,⟨⟨Z272,(R (R Z6948 u24 24) u88 88),Z272,Z272⟩,(R u76 Z1440 76),(R u63 Z2815 63),Z5236⟩,⟨⟨(R u76 Z498 76),(R (R Z7494 u24 24) u88 88),(R u76 Z498 76),(R u76 Z498 76)⟩,Z1800,(R u127 Z3251 127),(R (R (R Z5547 u48 48) u90 90) u112 112)⟩,⟨⟨(R u15 Z735 15),(R Z7640 u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2030,Z3616,(R (R Z5847 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6623 u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1235,Z2348,(R (R Z4809 u48 48) u112 112)⟩,⟨⟨(R u15 Z305 15),Z7009,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1502,(R u49 Z2921 49),(R (R Z5294 u48 48) u112 112)⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R (R Z7512 u24 24) u88 88) u98 98),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,Z1834,(R u127 (R u126 Z3292 126) 127),(R (R Z5648 u48 48) u112 112)⟩,⟨⟨(R u15 Z761 15),(R (R Z7752 u98 98) u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2077 u102 102) u112 112),Z3677,(R Z6063 u98 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6700 u122 122),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1300,(R u127 (R u79 Z2447 79) 127),Z5062⟩,⟨⟨(R Z376 u24 24),(R (R (R Z7092 u24 24) u88 88) u116 116),(R Z376 u24 24),(R Z376 u24 24)⟩,(R u63 (R u15 Z1569 15) 63),Z3085,Z5380⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R (R Z1920 u97 97) u102 102) u117 117),Z3395,(R (R Z5739 u48 48) u112 112)⟩,⟨Z935,Z2136,Z3746,(R Z6256 u98 98)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1394,(R Z2673 u50 50),(R Z5158 u102 102)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 (R u126 Z3154 126) 127),(R (R (R Z5477 u48 48) u102 102) u112 112)⟩,⟨⟨Z706,(R (R (R Z7556 u24 24) u88 88) u122 122),Z706,Z706⟩,Z1942,Z3506,(R (R (R Z5792 u48 48) u102 102) u112 112)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z2155,Z3829,(R (R (R Z6389 u24 24) u88 88) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6555 u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u82 Z1108 82),(R Z2266 u12 12),Z4758⟩,⟨⟨Z281,(R (R (R Z6954 u24 24) u88 88) u108 108),Z281,Z281⟩,Z1470,(R u127 Z2852 127),Z5258⟩,⟨⟨(R Z536 u12 12),(R (R (R Z7498 u24 24) u88 88) u116 116),(R Z536 u12 12),(R Z536 u12 12)⟩,(R (R Z1815 u97 97) u115 115),(R u127 Z3255 127),(R (R (R Z5573 u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z744 79),(R (R Z7649 u98 98) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2036,Z3620,(R (R Z5869 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z6656 u108 108),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z1260,Z2366,(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R u79 Z328 79),(R Z7032 u118 118),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1508,(R Z2989 u50 50),(R (R Z5323 u48 48) u112 112)⟩,⟨⟨Z618,(R (R Z7516 u24 24) u88 88),Z618,Z618⟩,(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116),(R u127 Z3299 127),(R (R Z5668 u48 48) u112 112)⟩,⟨⟨(R u79 Z787 79),(R (R Z7759 u98 98) u108 108),(R u79 Z787 79),(R u79 Z787 79)⟩,(R (R Z2082 u102 102) u112 112),Z3688,(R (R Z6116 u24 24) u88 88)⟩⟩,⟨⟨⟨Z160,(R (R (R Z6765 u24 24) u68 68) u88 88),Z160,Z160⟩,(R Z1309 u18 18),(R (R u49 Z2524 49) u50 50),(R (R Z5084 u48 48) u112 112)⟩,⟨⟨Z383,(R (R Z7132 u98 98) u108 108),Z383,Z383⟩,(R u127 (R u79 Z1595 79) 127),Z3093,(R (R Z5393 u48 48) u112 112)⟩,⟨⟨Z679,(R (R (R Z7537 u24 24) u88 88) u118 118),Z679,Z679⟩,Z1928,Z3418,(R Z5756 u102 102)⟩,⟨Z948,Z2141,Z3773,(R (R Z6358 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6826 u68 68) u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1399,(R u49 Z2707 49),Z5176⟩,⟨⟨(R u65 Z450 65),(R (R Z7399 u24 24) u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1733 u50 50),(R u126 (R (R Z3224 u118 118) u122 122) 126),(R Z5510 u90 90)⟩,⟨⟨Z710,(R (R (R (R Z7560 u24 24) u88 88) u108 108) u122 122),Z710,Z710⟩,Z1977,Z3528,(R Z5799 u102 102)⟩,⟨Z1048,(R (R (R Z2186 u98 98) u108 108) u122 122),Z3842,(R (R (R Z6393 u24 24) u88 88) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6576,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1153 u24 24),Z2326,Z4766⟩,⟨⟨Z290,(R (R (R Z6958 u24 24) u88 88) u122 122),Z290,Z290⟩,Z1481,(R Z2884 u24 24),(R Z5268 u102 102)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1822,(R u127 Z3259 127),Z5598⟩,⟨⟨(R u79 Z748 79),(R (R Z7694 u98 98) u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2043,Z3637,(R (R (R Z5975 u24 24) u68 68) u88 88)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6675 u108 108),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1285 u81 81) u90 90) u121 121),(R u126 Z2384 126),(R Z4869 u102 102)⟩,⟨⟨(R u79 Z340 79),(R (R Z7083 u24 24) u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1517,(R u63 Z3024 63),(R (R Z5348 u48 48) u112 112)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z7521 u24 24) u88 88) u122 122),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1885,Z3324,(R (R Z5713 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7765 u98 98) u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2104,Z3718,Z6147⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z6795 u24 24) u68 68) u88 88),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1364,Z2652,Z5128⟩,⟨⟨(R Z403 u88 88),(R (R Z7308 u24 24) u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,(R Z1627 u24 24),(R (R Z3120 u108 108) u122 122),(R (R Z5412 u48 48) u112 112)⟩,⟨⟨Z692,(R (R (R Z7545 u24 24) u88 88) u122 122),Z692,Z692⟩,Z1932,Z3454,(R (R Z5764 u48 48) u112 112)⟩,⟨(R (R Z965 u81 81) u115 115),Z2146,Z3797,(R (R (R Z6364 u24 24) u88 88) u98 98)⟩⟩,⟨⟨⟨Z244,(R (R (R Z6843 u68 68) u98 98) u108 108),Z244,Z244⟩,Z1407,(R (R Z2775 u50 50) u62 62),Z5198⟩,⟨⟨(R Z481 u12 12),(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1737 u50 50),(R u126 (R (R Z3228 u118 118) u122 122) 126),(R Z5522 u90 90)⟩,⟨⟨Z715,(R (R (R (R Z7564 u24 24) u88 88) u116 116) u118 118),Z715,Z715⟩,Z2004,Z3553,(R (R (R Z5811 u48 48) u102 102) u112 112)⟩,⟨Z1063,Z2193,Z3860,(R (R (R Z6399 u24 24) u88 88) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6535 u98 98),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1076,(R Z2238 u108 108),Z3868⟩,⟨⟨Z267,(R (R Z6932 u24 24) u88 88),Z267,Z267⟩,(R u76 Z1430 76),(R u63 Z2808 63),(R Z5224 u90 90)⟩,⟨⟨(R u76 Z486 76),(R (R Z7489 u24 24) u88 88),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1789,(R u127 Z3248 127),(R (R (R Z5538 u48 48) u90 90) u112 112)⟩,⟨⟨(R u15 Z727 15),Z7637,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2025,Z3613,(R (R Z5833 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6611 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1177 u88 88),Z2344,Z4792⟩,⟨⟨(R Z299 u102 102),(R Z6994 u98 98),(R Z299 u102 102),(R Z299 u102 102)⟩,Z1499,(R (R Z2910 u88 88) u116 116),(R Z5282 u102 102)⟩,⟨⟨(R u76 Z603 76),(R (R (R Z7509 u24 24) u88 88) u116 116),(R u76 Z603 76),(R u76 Z603 76)⟩,Z1831,(R u63 Z3271 63),Z5614⟩,⟨⟨(R u79 Z754 79),(R Z7741 u98 98),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2063,Z3649,(R (R Z6023 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6688 u108 108) u122 122),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1294,(R u63 (R u15 Z2421 15) 63),(R (R Z4898 u48 48) u112 112)⟩,⟨⟨Z349,(R (R Z7089 u24 24) u88 88),Z349,Z349⟩,(R u126 Z1546 126),(R u127 Z3063 127),(R (R Z5369 u48 48) u112 112)⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1912,Z3357,(R (R Z5728 u48 48) u112 112)⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z7836 u108 108) u122 122),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,(R (R Z2133 u97 97) u121 121),Z3735,(R Z6163 u118 118)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1390,(R Z2668 u50 50),(R (R Z5153 u48 48) u112 112)⟩,⟨⟨(R u65 Z434 65),(R (R Z7313 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1653 u88 88),(R u63 Z3137 63),(R (R Z5460 u48 48) u112 112)⟩,⟨⟨Z703,(R (R (R Z7551 u24 24) u88 88) u122 122),Z703,Z703⟩,Z1937,Z3467,(R (R Z5783 u48 48) u112 112)⟩,⟨Z980,Z2152,Z3823,(R (R Z6380 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z6548 u98 98),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1096,Z2256,(R (R (R Z4405 u48 48) u90 90) u112 112)⟩,⟨⟨Z273,(R (R (R Z6949 u24 24) u88 88) u98 98),Z273,Z273⟩,(R Z1442 u90 90),(R u63 Z2826 63),Z5237⟩,⟨⟨(R u76 Z500 76),(R (R Z7495 u24 24) u88 88),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1809,(R u127 Z3252 127),(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112)⟩,⟨⟨(R u15 Z741 15),(R Z7641 u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2031,Z3617,(R (R Z5848 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6628 u122 122),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1236,Z2353,(R Z4816 u90 90)⟩,⟨⟨(R u15 Z308 15),Z7012,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1503,Z2981,(R (R Z5299 u48 48) u112 112)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z7513 u24 24) u88 88),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,Z1836,(R u127 (R u126 Z3294 126) 127),Z5653⟩,⟨⟨(R u15 Z766 15),(R (R Z7754 u98 98) u108 108),(R u15 Z766 15),(R u15 Z766 15)⟩,(R (R Z2078 u102 102) u112 112),Z3680,(R Z6083 u108 108)⟩⟩,⟨⟨⟨Z147,(R (R Z6703 u116 116) u118 118),Z147,Z147⟩,Z1301,(R u49 Z2514 49),(R (R Z5069 u48 48) u112 112)⟩,⟨⟨(R Z377 u24 24),(R (R (R Z7093 u24 24) u88 88) u118 118),(R Z377 u24 24),(R Z377 u24 24)⟩,(R u63 (R u15 Z1572 15) 63),Z3086,(R Z5383 u102 102)⟩,⟨⟨Z669,(R (R (R (R Z7530 u24 24) u88 88) u98 98) u122 122),Z669,Z669⟩,(R (R (R Z1922 u97 97) u102 102) u117 117),Z3397,(R (R Z5747 u48 48) u112 112)⟩,⟨Z940,Z2137,Z3756,(R Z6292 u122 122)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z6804 u24 24) u68 68) u88 88) u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1395,(R u49 Z2701 49),(R (R (R Z5161 u48 48) u102 102) u112 112)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3166 127),(R Z5479 u102 102)⟩,⟨⟨Z707,(R (R (R Z7557 u24 24) u88 88) u108 108),Z707,Z707⟩,Z1943,Z3517,(R Z5794 u102 102)⟩,⟨Z1023,Z2156,Z3830,(R (R (R Z6390 u24 24) u88 88) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6559 u98 98) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u82 Z1119 82),Z2300,Z4761⟩,⟨⟨Z284,(R (R Z6955 u24 24) u88 88),Z284,Z284⟩,Z1471,Z2859,Z5261⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R (R Z1817 u97 97) u115 115),(R u127 Z3256 127),(R (R (R Z5577 u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z745 79),(R (R Z7650 u98 98) u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2037,Z3632,(R Z5955 u68 68)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6660,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z1273,(R (R Z2369 u48 48) u62 62),(R Z4859 u102 102)⟩,⟨⟨(R u79 Z331 79),(R (R Z7054 u24 24) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1511,(R (R Z2990 u50 50) u62 62),(R Z5330 u90 90)⟩,⟨⟨(R u15 Z619 15),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u15 Z619 15),(R u15 Z619 15)⟩,(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116),Z3317,Z5669⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z7760 u98 98) u108 108) u116 116),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2083,Z3689,(R Z6131 u98 98)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z6779 u24 24) u68 68) u88 88),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1311,(R u49 Z2597 49),(R (R Z5098 u48 48) u112 112)⟩,⟨⟨Z394,(R Z7158 u108 108),Z394,Z394⟩,(R u127 (R u79 Z1598 79) 127),Z3094,(R (R Z5399 u48 48) u112 112)⟩,⟨⟨Z685,(R (R Z7539 u24 24) u88 88),Z685,Z685⟩,Z1929,Z3420,(R (R (R Z5757 u48 48) u102 102) u112 112)⟩,⟨Z949,Z2142,Z3774,(R (R Z6360 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6829 u68 68) u98 98),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1401,(R u49 Z2719 49),(R (R Z5183 u48 48) u112 112)⟩,⟨⟨(R u65 Z452 65),(R (R Z7400 u24 24) u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1734,(R u126 (R (R Z3225 u118 118) u122 122) 126),(R Z5511 u90 90)⟩,⟨⟨Z712,(R (R (R Z7561 u24 24) u88 88) u116 116),Z712,Z712⟩,Z1978,Z3536,(R Z5800 u102 102)⟩,⟨Z1051,(R (R (R Z2188 u98 98) u108 108) u122 122),Z3847,(R (R (R Z6394 u24 24) u88 88) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6583 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1154 u24 24),Z2327,Z4777⟩,⟨⟨(R Z295 u102 102),(R Z6972 u98 98),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1482,(R (R Z2906 u116 116) u118 118),Z5270⟩,⟨⟨(R u79 Z550 79),(R (R Z7503 u24 24) u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1826,(R u127 Z3260 127),Z5601⟩,⟨⟨(R u79 Z749 79),(R (R Z7724 u108 108) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2046,Z3639,(R (R Z5991 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6676 u108 108),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1286 u81 81) u90 90) u121 121),(R u126 Z2393 126),(R (R (R Z4872 u48 48) u102 102) u112 112)⟩,⟨⟨(R u79 Z341 79),(R (R Z7084 u24 24) u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u126 Z1535 126),(R u63 Z3025 63),Z5353⟩,⟨⟨(R u15 Z634 15),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1892,Z3328,Z5714⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7788 u108 108) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2110,Z3719,(R Z6151 u108 108)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R Z167 u12 12),(R Z167 u12 12)⟩,Z1366,Z2664,(R (R Z5134 u48 48) u112 112)⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z7309 u24 24) u88 88),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,(R Z1628 u24 24),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z5413 u48 48) u112 112)⟩,⟨⟨Z693,(R (R (R Z7547 u24 24) u88 88) u108 108),Z693,Z693⟩,Z1933,Z3455,(R (R Z5770 u48 48) u112 112)⟩,⟨(R (R Z966 u81 81) u115 115),Z2147,Z3799,(R (R Z6371 u24 24) u88 88)⟩⟩,⟨⟨⟨Z247,(R (R Z6851 u68 68) u108 108),Z247,Z247⟩,Z1409,(R Z2776 u50 50),(R (R Z5204 u48 48) u112 112)⟩,⟨⟨(R Z482 u12 12),(R (R (R Z7408 u24 24) u88 88) u116 116),(R Z482 u12 12),(R Z482 u12 12)⟩,Z1765,(R u126 (R (R Z3229 u118 118) u122 122) 126),(R Z5525 u90 90)⟩,⟨⟨Z716,(R (R (R (R Z7565 u24 24) u88 88) u116 116) u122 122),Z716,Z716⟩,Z2006,Z3566,(R (R (R Z5812 u48 48) u102 102) u112 112)⟩,⟨(R Z1070 u81 81),Z2212,Z3861,(R (R (R Z6400 u24 24) u88 88) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6536 u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1084,(R Z2240 u108 108),Z3875⟩,⟨⟨Z270,(R (R Z6946 u24 24) u88 88),Z270,Z270⟩,(R u76 Z1437 76),(R u63 Z2811 63),(R Z5225 u90 90)⟩,⟨⟨(R u76 Z489 76),(R (R Z7490 u24 24) u88 88),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1796,(R u127 Z3249 127),(R (R Z5542 u90 90) u102 102)⟩,⟨⟨(R u15 Z728 15),(R Z7638 u108 108),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2027,Z3614,(R (R Z5843 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6612 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1179 u88 88),Z2345,(R (R Z4795 u48 48) u112 112)⟩,⟨⟨Z300,(R Z6997 u98 98),Z300,Z300⟩,Z1500,(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z5283 u102 102)⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,Z1832,(R u63 Z3273 63),Z5615⟩,⟨⟨(R u79 Z757 79),(R Z7744 u98 98),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2066,Z3661,(R (R Z6046 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6695 u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1295,(R u127 (R u79 Z2443 79) 127),(R Z5059 u90 90)⟩,⟨⟨Z353,(R (R (R Z7090 u24 24) u88 88) u108 108),Z353,Z353⟩,(R Z1547 u90 90),(R (R Z3068 u115 115) u121 121),(R Z5373 u102 102)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R (R Z1918 u97 97) u102 102) u117 117),Z3359,(R (R Z5734 u48 48) u112 112)⟩,⟨⟨Z917,(R Z7839 u122 122),Z917,Z917⟩,(R (R Z2134 u97 97) u121 121),Z3742,(R Z6168 u122 122)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1392,(R Z2670 u50 50),Z5154⟩,⟨⟨(R u65 Z437 65),(R (R Z7314 u24 24) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1656 u88 88),(R u63 Z3140 63),(R (R Z5469 u48 48) u112 112)⟩,⟨⟨Z704,(R (R (R Z7554 u24 24) u88 88) u116 116),Z704,Z704⟩,Z1940,Z3498,(R (R Z5784 u48 48) u112 112)⟩,⟨Z990,Z2153,Z3826,(R (R (R Z6382 u24 24) u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6551 u98 98) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1102 u18 18) u24 24),(R Z2263 u48 48),(R (R (R Z4407 u48 48) u90 90) u112 112)⟩,⟨⟨Z275,(R (R Z6951 u24 24) u88 88),Z275,Z275⟩,Z1447,(R u127 Z2840 127),Z5245⟩,⟨⟨(R Z510 u90 90),(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z510 u90 90),(R Z510 u90 90)⟩,(R (R Z1812 u97 97) u115 115),(R u127 Z3253 127),(R (R (R Z5562 u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z742 79),(R Z7642 u122 122),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2033,Z3618,(R (R Z5857 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6636 u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1254,Z2355,(R (R (R Z4822 u48 48) u90 90) u112 112)⟩,⟨⟨(R u15 Z309 15),(R Z7014 u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1505,(R (R Z2986 u50 50) u62 62),(R (R Z5307 u48 48) u112 112)⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z7514 u24 24) u88 88),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,Z1837,(R u127 Z3295 127),Z5656⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z7755 u98 98),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,(R Z2079 u102 102),Z3682,Z6087⟩⟩,⟨⟨⟨Z153,(R (R (R Z6717 u24 24) u68 68) u88 88),Z153,Z153⟩,Z1304,(R u49 Z2515 49),Z5077⟩,⟨⟨(R Z378 u24 24),(R (R (R Z7094 u24 24) u88 88) u122 122),(R Z378 u24 24),(R Z378 u24 24)⟩,(R u63 (R u15 Z1573 15) 63),Z3087,(R (R (R Z5386 u48 48) u102 102) u112 112)⟩,⟨⟨Z671,(R (R Z7532 u24 24) u88 88),Z671,Z671⟩,Z1925,Z3399,(R (R Z5748 u48 48) u112 112)⟩,⟨Z941,Z2138,Z3763,(R (R Z6294 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z6805 u24 24) u68 68) u88 88) u122 122),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1396,(R u49 Z2705 49),(R (R Z5168 u48 48) u112 112)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u126 Z3213 126),(R (R Z5490 u48 48) u112 112)⟩,⟨⟨Z708,(R (R (R (R Z7558 u24 24) u88 88) u108 108) u116 116),Z708,Z708⟩,Z1944,Z3519,(R Z5797 u102 102)⟩,⟨Z1025,Z2169,Z3831,(R (R (R Z6391 u24 24) u88 88) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6563 u98 98) u118 118),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1126 u88 88) u118 118),Z2317,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨Z285,(R (R (R Z6956 u24 24) u88 88) u116 116),Z285,Z285⟩,Z1478,Z2871,(R (R Z5264 u48 48) u112 112)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z7500 u24 24) u88 88) u122 122),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1818,(R u127 Z3257 127),(R (R (R Z5581 u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z7665 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2040,Z3633,(R Z5959 u68 68)⟩⟩,⟨⟨⟨Z88,(R Z6667 u118 118),Z88,Z88⟩,(R (R Z1282 u81 81) u90 90),(R (R Z2371 u48 48) u62 62),(R (R Z4864 u48 48) u112 112)⟩,⟨⟨(R u79 Z334 79),(R (R Z7068 u24 24) u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1512,(R (R Z2991 u50 50) u62 62),(R Z5333 u90 90)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z7519 u24 24) u88 88) u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1871,Z3318,(R Z5673 u102 102)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z7762 u98 98) u108 108) u122 122),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2084,Z3690,Z6139⟩⟩,⟨⟨⟨Z164,(R (R (R Z6793 u24 24) u68 68) u88 88),Z164,Z164⟩,(R Z1314 u18 18),(R u49 Z2598 49),(R Z5105 u90 90)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z7293 u24 24) u88 88),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,(R u127 (R u79 Z1599 79) 127),Z3096,(R (R Z5404 u48 48) u112 112)⟩,⟨⟨Z688,(R (R (R Z7543 u24 24) u88 88) u116 116),Z688,Z688⟩,Z1930,Z3430,(R Z5758 u102 102)⟩,⟨Z951,Z2144,Z3793,(R (R (R Z6362 u24 24) u88 88) u98 98)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6834 u68 68) u108 108),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1403,Z2757,(R (R Z5187 u48 48) u112 112)⟩,⟨⟨Z459,(R (R (R Z7401 u24 24) u88 88) u98 98),Z459,Z459⟩,(R Z1735 u50 50),(R u126 (R Z3226 u122 122) 126),(R Z5514 u90 90)⟩,⟨⟨Z713,(R (R (R Z7562 u24 24) u88 88) u118 118),Z713,Z713⟩,Z2001,Z3540,(R (R (R Z5807 u48 48) u102 102) u112 112)⟩,⟨Z1052,Z2189,Z3848,(R (R (R Z6396 u24 24) u88 88) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6584 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1168,Z2330,(R (R Z4780 u48 48) u112 112)⟩,⟨⟨(R Z296 u102 102),Z6974,(R Z296 u102 102),(R Z296 u102 102)⟩,Z1494,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z5273 u48 48) u112 112)⟩,⟨⟨(R u79 Z555 79),(R (R Z7504 u24 24) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1828,(R u127 Z3261 127),(R (R Z5604 u48 48) u112 112)⟩,⟨⟨(R u79 Z751 79),(R (R Z7726 u108 108) u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2049,Z3641,(R (R Z5992 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6679 u108 108) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1289,(R (R Z2396 u102 102) u112 112),(R Z4874 u102 102)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u126 Z1536 126),(R u63 Z3037 63),Z5356⟩,⟨⟨(R u79 Z645 79),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1893,Z3351,Z5715⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7801 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2116,Z3722,(R Z6152 u108 108)⟩⟩,⟨⟨⟨Z194,(R (R (R Z6797 u24 24) u68 68) u88 88),Z194,Z194⟩,Z1369,Z2665,Z5138⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R (R Z7310 u24 24) u88 88) u98 98),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,Z1629,(R (R Z3122 u108 108) u116 116),(R Z5421 u90 90)⟩,⟨⟨Z694,(R (R Z7548 u24 24) u88 88),Z694,Z694⟩,Z1934,Z3456,Z5771⟩,⟨(R (R Z967 u81 81) u115 115),Z2148,Z3810,(R (R Z6372 u24 24) u88 88)⟩⟩,⟨⟨⟨Z261,(R (R (R Z6875 u68 68) u108 108) u116 116),Z261,Z261⟩,Z1412,(R (R Z2778 u50 50) u62 62),Z5212⟩,⟨⟨(R Z483 u12 12),(R (R (R Z7409 u24 24) u88 88) u118 118),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1770,(R u63 Z3237 63),(R (R (R Z5528 u48 48) u90 90) u112 112)⟩,⟨⟨Z717,(R (R (R (R Z7566 u24 24) u88 88) u118 118) u122 122),Z717,Z717⟩,Z2007,Z3575,(R Z5814 u102 102)⟩,⟨(R (R Z1071 u81 81) u117 117),Z2214,Z3863,(R Z6448 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6539 u98 98),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1085,Z2245,Z3881⟩,⟨⟨Z271,(R (R Z6947 u24 24) u88 88),Z271,Z271⟩,(R u76 Z1439 76),(R u63 Z2814 63),(R (R (R Z5231 u48 48) u90 90) u112 112)⟩,⟨⟨(R u76 Z496 76),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1798,(R u127 Z3250 127),(R Z5544 u90 90)⟩,⟨⟨(R u15 Z732 15),Z7639,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2029,Z3615,Z5845⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6616,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1180 u88 88),Z2347,Z4797⟩,⟨⟨(R u15 Z302 15),(R (R Z6999 u98 98) u118 118),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1501,(R u49 Z2920 49),Z5285⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R (R Z7511 u24 24) u88 88) u122 122),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,Z1833,(R u127 (R u126 Z3291 126) 127),Z5636⟩,⟨⟨(R u15 Z760 15),(R (R Z7746 u98 98) u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2075,Z3663,(R (R Z6048 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6696 u118 118),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1298,(R u127 (R u79 Z2446 79) 127),Z5061⟩,⟨⟨Z366,(R (R Z7091 u24 24) u88 88),Z366,Z366⟩,(R u63 (R u15 Z1563 15) 63),Z3071,(R (R Z5378 u48 48) u112 112)⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1919 u97 97) u102 102),Z3380,Z5736⟩,⟨⟨Z922,(R (R Z7845 u108 108) u122 122),Z922,Z922⟩,(R (R Z2135 u97 97) u121 121),Z3745,(R (R Z6238 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1393,(R Z2671 u50 50),Z5155⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1657 u88 88),(R u127 (R u126 Z3153 126) 127),Z5471⟩,⟨⟨Z705,(R (R (R Z7555 u24 24) u88 88) u118 118),Z705,Z705⟩,Z1941,Z3500,Z5786⟩,⟨(R u82 Z998 82),Z2154,Z3828,(R (R (R Z6384 u24 24) u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6552 u98 98) u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1107 82),(R (R Z2264 u12 12) u48 48),(R (R Z4537 u48 48) u112 112)⟩,⟨⟨Z276,(R (R Z6952 u24 24) u88 88),Z276,Z276⟩,Z1452,(R u127 Z2841 127),Z5247⟩,⟨⟨(R u15 Z531 15),(R (R Z7497 u24 24) u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1814 u97 97) u115 115),(R u127 Z3254 127),(R (R (R Z5568 u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z743 79),(R Z7644 u98 98),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2034,Z3619,(R (R Z5864 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6655 u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1259,Z2357,Z4849⟩,⟨⟨(R u15 Z320 15),(R Z7020 u118 118),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1506,(R (R Z2987 u50 50) u62 62),(R (R Z5308 u48 48) u112 112)⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R Z7515 u24 24) u88 88),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,Z1838,(R u127 Z3297 127),(R (R Z5659 u48 48) u112 112)⟩,⟨⟨(R u79 Z786 79),(R (R Z7758 u98 98) u122 122),(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z2080 u102 102) u112 112),Z3686,(R Z6095 u118 118)⟩⟩,⟨⟨⟨Z154,(R (R (R Z6734 u24 24) u68 68) u88 88),Z154,Z154⟩,Z1307,(R u49 Z2518 49),Z5078⟩,⟨⟨(R Z379 u24 24),(R Z7131 u98 98),(R Z379 u24 24),(R Z379 u24 24)⟩,(R u127 (R u79 Z1589 79) 127),Z3091,(R Z5388 u102 102)⟩,⟨⟨Z677,(R (R (R Z7536 u24 24) u88 88) u116 116),Z677,Z677⟩,Z1927,Z3417,(R Z5754 u102 102)⟩,⟨Z943,Z2139,Z3765,(R (R Z6350 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6819 u68 68) u98 98),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1398,(R u49 Z2706 49),(R (R Z5174 u48 48) u112 112)⟩,⟨⟨(R u65 Z449 65),(R Z7368 u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u126 Z3219 126),(R (R Z5503 u48 48) u112 112)⟩,⟨⟨Z709,(R (R (R (R Z7559 u24 24) u88 88) u108 108) u118 118),Z709,Z709⟩,Z1946,Z3525,(R (R (R Z5798 u48 48) u102 102) u112 112)⟩,⟨Z1046,(R (R (R Z2183 u98 98) u108 108) u122 122),Z3832,(R (R (R Z6392 u24 24) u88 88) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6568 u98 98) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z2318,Z4765⟩,⟨⟨Z287,(R (R (R Z6957 u24 24) u88 88) u118 118),Z287,Z287⟩,Z1479,(R Z2883 u24 24),Z5266⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z7501 u24 24) u88 88),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1821,(R u127 Z3258 127),(R (R (R Z5582 u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z747 79),(R (R Z7692 u98 98) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2042,Z3635,(R (R (R Z5974 u24 24) u68 68) u88 88)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6672 u122 122),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1283 u81 81) u90 90) u121 121),(R u126 Z2380 126),Z4866⟩,⟨⟨(R u79 Z335 79),(R (R Z7082 u24 24) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1514,Z3018,(R (R (R Z5336 u48 48) u90 90) u112 112)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1873,Z3320,(R Z5708 u102 102)⟩,⟨⟨(R u79 Z792 79),(R (R Z7764 u98 98) u118 118),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2086,Z3703,Z6140⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1341,(R u49 Z2610 49),(R (R (R Z5111 u48 48) u90 90) u112 112)⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z7307 u24 24) u88 88),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,Z1606,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z5408 u48 48) u112 112)⟩,⟨⟨Z689,(R (R (R Z7544 u24 24) u88 88) u118 118),Z689,Z689⟩,Z1931,Z3452,(R Z5759 u102 102)⟩,⟨Z960,Z2145,Z3794,(R (R (R Z6363 u24 24) u88 88) u98 98)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6836 u68 68) u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1405,Z2769,(R (R Z5188 u48 48) u112 112)⟩,⟨⟨Z478,(R (R Z7404 u24 24) u88 88),Z478,Z478⟩,(R Z1736 u50 50),(R u126 (R Z3227 u118 118) 126),(R (R (R Z5517 u48 48) u90 90) u112 112)⟩,⟨⟨Z714,(R (R (R Z7563 u24 24) u88 88) u122 122),Z714,Z714⟩,Z2002,Z3542,(R Z5809 u102 102)⟩,⟨Z1057,Z2191,Z3854,(R (R (R Z6398 u24 24) u88 88) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6596 u118 118),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1171,Z2338,Z4788⟩,⟨⟨(R Z297 u102 102),(R Z6980 u118 118),(R Z297 u102 102),(R Z297 u102 102)⟩,Z1496,(R (R (R Z2908 u88 88) u116 116) u118 118),Z5275⟩,⟨⟨(R u79 Z557 79),(R (R Z7505 u24 24) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1829,(R u127 Z3263 127),Z5606⟩,⟨⟨(R u79 Z752 79),(R (R Z7731 u116 116) u122 122),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2051 u48 48),Z3642,(R (R Z6011 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6683 u108 108) u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1291,(R u63 (R u15 Z2417 15) 63),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u79 Z344 79),(R (R Z7087 u24 24) u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u126 Z1541 126),(R u127 Z3050 127),Z5363⟩,⟨⟨(R u79 Z646 79),(R (R (R Z7524 u24 24) u88 88) u98 98),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1894,Z3352,(R Z5718 u102 102)⟩,⟨⟨(R u82 Z902 82),(R Z7813 u118 118),(R u82 Z902 82),(R u82 Z902 82)⟩,Z2122,Z3726,Z6155⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1376,Z2666,(R (R Z5144 u48 48) u112 112)⟩,⟨⟨(R u1 Z414 1),(R (R Z7311 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1630 u24 24),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z5427 u48 48) u90 90) u112 112)⟩,⟨⟨Z695,(R (R (R Z7549 u24 24) u88 88) u116 116),Z695,Z695⟩,Z1935,Z3464,(R (R Z5775 u48 48) u112 112)⟩,⟨(R (R Z969 u81 81) u115 115),Z2150,Z3813,(R (R Z6375 u24 24) u88 88)⟩⟩,⟨⟨⟨Z262,(R (R Z6887 u24 24) u88 88),Z262,Z262⟩,(R u76 Z1426 76),(R (R Z2779 u50 50) u62 62),(R Z5222 u90 90)⟩,⟨⟨Z484,(R (R (R Z7410 u24 24) u88 88) u122 122),Z484,Z484⟩,Z1787,(R u63 Z3241 63),(R Z5532 u90 90)⟩,⟨⟨Z718,(R Z7633 u98 98),Z718,Z718⟩,Z2009,Z3578,(R (R Z5819 u48 48) u112 112)⟩,⟨(R (R Z1072 u81 81) u117 117),Z2229,Z3864,(R Z6495 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15135 ok15135)
