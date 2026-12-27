import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123556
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
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 38
def sndPort (b : Bool) : Nat := if b then 29 else 56
def common (b : Bool) : List Nat := if b then [] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8,16,32] else [6,34,36,39,46,54]
def exclR (b : Bool) : List Nat := if b then [13,21,25,28,31,61] else [24,40,48,57,58,60]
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
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit ≥ 2 ∧
    (common b).length ≤ 2 ∧ (exclL b).length ≥ 4 ∧ (exclR b).length ≥ 4 ∧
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
    (degree : ∀ p ∈ [0,29,38,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem disjoint_exact (w : List Nat) (b : Bool) (cut : PoolCut w b)
    (dis : common b = []) :
    missing w (exclL b) = 4 ∧ missing w (exclR b) = 4 ∧ missing w (outside b) = 0 := by
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  have left := cut.left
  have right := cut.right
  have eight := cut.eight
  have z : missing w (common b) = 0 := by rw [dis]; rfl
  simp only [region,missing_append] at bound
  omega
end Q7.Orbit123556
namespace Q7.Orbit123556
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,29,38,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123556
namespace Cert123556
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
end Cert123556
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert123556
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))))))
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087563907) (leaf 58638879653990817760051331)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 21442020302851) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))))))
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 84122371432581) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 6198790635083801870468) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))) (.fork (leaf 7379454317793297612932) (.fork (leaf 7379454317793767399558) (leaf 7379454317793767399556))))))
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 23640372502531) (.fork (leaf 23641312026627) (leaf 78624544874627)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 94017707663491) (leaf 111609893707907))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 81000834017453136398098436) (leaf 112709673787531)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028))))))
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 7527046286980976582794)) (.fork (leaf 7527046286980775231620) (.fork (leaf 7527046286980976582788) (leaf 1171471)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863667727))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 18143082815497) (leaf 26939175837705))) (.fork (leaf 26940249612301) (.fork (leaf 26940249612297) (leaf 79724190736521)))) (.fork (.fork (leaf 88520417992845) (.fork (leaf 97316511015053) (leaf 97316511015049))) (.fork (leaf 88520417976457) (.fork (leaf 97316510998665) (leaf 114908697043081))))))
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97317584773261) (leaf 114909770817677)) (.fork (leaf 114910844559501) (.fork (leaf 97317584773257) (leaf 114910844559497)))) (.fork (.fork (leaf 114910844690577) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))))))
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46730922074131) (.fork (leaf 46731190542357) (leaf 46730922074117))) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 83418980840616371656237060) (.fork (leaf 117108257235091) (leaf 117110136283283))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)))) (.fork (.fork (leaf 7822230218758660702340) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))) (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 47832447000599))))))
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47830836371475) (leaf 47832447049751)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546404981246148614) (leaf 100615582834835)))) (.fork (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145171))))) (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 6715326495144419672198) (.fork (leaf 7895918115861830975622) (leaf 7896026202252887867526)))) (.fork (.fork (leaf 7896026205551489900678) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653))))))
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 18143619768329)) (.fork (leaf 31338296188951) (.fork (leaf 48930482233367) (leaf 31337759301641)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 48932092846103) (leaf 18143619751945))) (.fork (leaf 31338296188949) (.fork (leaf 48930482233365) (leaf 31337759285257))))) (.fork (.fork (.fork (leaf 48929945329673) (.fork (leaf 48932092846101) (leaf 31338296188937))) (.fork (leaf 48930482233353) (.fork (leaf 48932092911641) (leaf 48932092846089)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 88520954929301))) (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))))))
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88520954929289) (leaf 101715631349911)) (.fork (leaf 119307817394327) (.fork (leaf 101715094462601) (leaf 119307280507017)))) (.fork (.fork (leaf 119309428007063) (.fork (leaf 88520954912905) (leaf 101715631349909))) (.fork (leaf 119307817394325) (.fork (leaf 101715094446217) (leaf 119307280490633))))) (.fork (.fork (.fork (leaf 119309428007061) (.fork (leaf 101715631349897) (leaf 119307817394313))) (.fork (leaf 119309428072601) (.fork (leaf 119309428007049) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))))))
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50029859676187) (.fork (leaf 50029859659787) (leaf 85231410240267290920763402))) (.fork (leaf 85232590957988797898440714) (.fork (leaf 120407194837147) (leaf 120407194820755)))) (.fork (.fork (leaf 120407194820747) (.fork (leaf 120409073901723) (leaf 6862900449933387776138))) (.fork (leaf 8043492070650799079562) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 33537319477275) (leaf 33537051025429))) (.fork (leaf 33537051025421) (.fork (leaf 51131384569883) (leaf 33537319477269)))) (.fork (.fork (leaf 33537319477261) (.fork (leaf 51131384602653) (leaf 33537050976269))) (.fork (leaf 51131384569877) (.fork (leaf 51131384569869) (leaf 103914654638235))))))
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 103914386186381)) (.fork (leaf 121508719730843) (.fork (leaf 103914654638229) (leaf 103914654638221)))) (.fork (.fork (leaf 121508719763613) (.fork (leaf 103914386137229) (leaf 121508719730837))) (.fork (leaf 121508719730829) (.fork (leaf 1302559) (leaf 18144022454295))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 34636831121431) (leaf 34636696870935))) (.fork (leaf 34636696870927) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 86441664369572064459407374) (.fork (leaf 88521357615255) (leaf 105014166282395))) (.fork (leaf 105014166282391) (.fork (leaf 105014032031895) (leaf 7010483411371519295630))))))
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (leaf 53328528744465) (.fork (leaf 53330676293649) (leaf 87045020344130017658339344))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 87046201075363972785569808) (leaf 88521357598865))) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617))))))
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084274890716363292816) (leaf 8264866511433774596240)) (.fork (leaf 8265006124671624773784) (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008)))) (.fork (.fork (leaf 8265006124671490523280) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 98417364983939) (leaf 124805644050563))) (.fork (leaf 94019452690563) (.fork (leaf 124806046703747) (leaf 1351717)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 88253503491431971867082756))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))))
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88255274414894044227608580) (.fork (leaf 125905424130211) (leaf 125906229469349))) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)))) (.fork (.fork (leaf 8412526037914533249156) (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56628540137507) (leaf 56628540203047))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427555))))))
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 6715398561535624495238) (.fork (leaf 8486322024707362447522) (leaf 8486285992611741450374)))) (.fork (.fork (leaf 8486322021408760414342) (.fork (leaf 8486322024707362447494) (leaf 8486322024707295297670))) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31339370061863))) (.fork (leaf 26940786663433) (.fork (leaf 57727649128487) (leaf 31338833174537)))) (.fork (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 31339370061861))) (.fork (leaf 26940786647049) (.fork (leaf 57727649128485) (leaf 31338833158153))))))
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57728185999397) (leaf 57727112224777)) (.fork (leaf 31339370061833) (.fork (leaf 57728186064937) (leaf 57727649128457)))) (.fork (.fork (leaf 57728185999369) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716705222823))))) (.fork (.fork (.fork (leaf 97318121824393) (.fork (leaf 128104984289447) (leaf 101716168335497))) (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 101716705222821)))) (.fork (.fork (leaf 97318121808009) (.fork (leaf 128104984289445) (leaf 101716168319113))) (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 101716705222793))))))
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128105521225897) (leaf 128104984289417)) (.fork (leaf 128105521160329) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (leaf 1400875) (.fork (leaf 58827026571307) (leaf 90067113590792198824411146))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 129204361732267) (leaf 129204361715875))) (.fork (leaf 129204361715851) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 1417261))) (.fork (leaf 33538393350187) (.fork (leaf 33538124898341) (leaf 33538124898317))))))
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 33538393350181)) (.fork (leaf 33538393350157) (.fork (leaf 59927477755949) (leaf 33538124849165)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 59927477723149) (leaf 103915728511147))) (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 103915728511141) (.fork (leaf 103915728511117) (leaf 130304812916909))) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130304812884109)))) (.fork (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 34637904994347))) (.fork (leaf 34637904994343) (.fork (leaf 34637904994319) (leaf 34637770743847))))))
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 105015240155307)))) (.fork (.fork (leaf 131403519221931) (.fork (leaf 105015240155303) (leaf 97318524477583))) (.fork (leaf 105015240155279) (.fork (leaf 105015105904807) (leaf 7010555477762724118670))))) (.fork (.fork (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189333009)))) (.fork (.fork (leaf 62125695688745) (.fork (leaf 35737416622097) (leaf 62125695688721))) (.fork (leaf 62125695639569) (.fork (leaf 91880723694654925561987088) (leaf 91882494649641645491191848))))))
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91882494649641645491191824) (leaf 91882494649641645356941328)) (.fork (leaf 97318524526761) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 132503030849681) (leaf 132503030800529))) (.fork (leaf 7084346957107568115856) (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992))))) (.fork (.fork (.fork (leaf 8855301943827497320592) (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096))) (.fork (leaf 133602945179827) (.fork (leaf 133603213631667) (leaf 133602945163411)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538930286629) (leaf 33538930286613))) (.fork (leaf 33538661720085) (.fork (leaf 103915996995749) (leaf 103915996995733))))))
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 1499191) (.fork (leaf 31339772796967) (leaf 34638441930791))) (.fork (leaf 34638441930775) (.fork (leaf 31339772698647) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 105015777091751) (.fork (leaf 105015777091735) (leaf 135802505339063)))) (.fork (.fork (leaf 101717107859607) (.fork (leaf 135802102669479) (leaf 135802102669463))) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647))))))
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 66524279136309))) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))) (.fork (leaf 94300641436780481776877608) (.fork (leaf 94300641436780481776877592) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 94300641436780481776779288) (.fork (leaf 94300641436780481642561560) (leaf 101717107974297))) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 101717107875993))))))
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136902151184537)))) (.fork (.fork (leaf 136901614182553) (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024))) (.fork (leaf 9150449853405433594008) (.fork (leaf 9150418326558640242840) (leaf 9150449853405433495704))))) (.fork (.fork (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 34638710399019))) (.fork (leaf 34638710399003) (.fork (leaf 33539064422427) (leaf 105016045559979)))) (.fork (.fork (leaf 105016045559963) (.fork (leaf 138001528627387) (leaf 103916399583387))) (.fork (leaf 138001394393259) (.fork (leaf 60) (leaf 188))))))
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 4094124085) (leaf 4094124061)) (.fork (leaf 4362575925) (.fork (leaf 4362575917) (leaf 4362575901)))) (.fork (.fork (leaf 8389140541) (.fork (leaf 4094074925) (leaf 4094074909))) (.fork (leaf 4094009373) (.fork (leaf 782415583890226380142081835036) (leaf 12953559227))))) (.fork (.fork (.fork (leaf 12685107381) (.fork (leaf 12685107373) (leaf 12685107357))) (.fork (leaf 16980091067) (.fork (leaf 12953559221) (leaf 12953559213)))) (.fork (.fork (leaf 12953559197) (.fork (leaf 16980123837) (leaf 12685058221))) (.fork (leaf 12685058205) (.fork (leaf 16980091061) (leaf 12684992669))))))
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16980091053) (leaf 16980091037)) (.fork (leaf 76169411036728538709721244) (.fork (leaf 1564735) (leaf 35738356146207)))) (.fork (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (leaf 69823216607263) (.fork (leaf 96111964126363120197550110) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (leaf 140200551768223) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))) (.fork (.fork (leaf 9371810785588751548574) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646))) (.fork (leaf 35738356260913) (.fork (leaf 35738356260897) (leaf 70922862583869))))))
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738222010417) (.fork (leaf 35738222010401) (leaf 70922862567481))) (.fork (leaf 35738221944865) (.fork (leaf 70922862567473) (leaf 70922862567457)))) (.fork (.fork (leaf 106115691421881) (.fork (leaf 106115691421873) (leaf 106115691421857))) (.fork (leaf 141300197744829) (.fork (leaf 106115557171377) (leaf 106115557171361))))) (.fork (.fork (.fork (leaf 141300197728441) (.fork (leaf 106115557105825) (leaf 141300197728433))) (.fork (leaf 141300197728417) (.fork (leaf 39037293846531) (leaf 109414629007491)))) (.fork (.fork (leaf 111613652263043) (.fork (leaf 116011698774147) (leaf 124807791796355))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))))
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681115943859833552900) (leaf 97926681115943860034904068)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 8412670172896167502018))) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))) (.fork (.fork (leaf 8412670172895966150788) (.fork (leaf 8412670172896167501956) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 56630687948871))))))
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 113812943986883) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 118211393151171) (leaf 127008023109831))) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1646665))))) (.fork (.fork (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 57730333745223))) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 44535120437257)))) (.fork (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57729259970569))) (.fork (leaf 48933703852041) (.fork (leaf 57729796874249) (leaf 57730333745161))))))
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 128106595147913))) (.fork (leaf 119311039013061) (.fork (leaf 128107132035269) (leaf 128107668906181))))) (.fork (.fork (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107668971721))) (.fork (leaf 128107132035209) (.fork (leaf 128107668906121) (leaf 8560262142083443769540)))) (.fork (.fork (leaf 7969930299079227113608) (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288))) (.fork (leaf 8560262142083443769480) (.fork (leaf 8560262142083443753096) (leaf 1663051))))))
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 58829979639883))) (.fork (leaf 113813212455107) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 113813212455051) (.fork (leaf 129207314800843) (leaf 120410416439435))) (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 114912724033677)))) (.fork (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541))) (.fork (leaf 130306960629901) (.fork (leaf 8707854109071898132676) (leaf 8117504253868195217548))))))
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707800064226900869260) (leaf 8707854109071898132620)) (.fork (leaf 8707854109071898083468) (.fork (leaf 78) (leaf 206)))) (.fork (.fork (leaf 5436465227) (.fork (leaf 5436465223) (leaf 6376005711))) (.fork (leaf 7449747535) (.fork (leaf 5436465167) (leaf 5302214727))))) (.fork (.fork (.fork (leaf 7449731147) (.fork (leaf 6375989319) (leaf 7449731143))) (.fork (leaf 5302181903) (.fork (leaf 7449862223) (leaf 6375989263)))) (.fork (.fork (leaf 826977195171021643198180671502) (.fork (leaf 14027448523) (leaf 14027448519))) (.fork (leaf 14966989007) (.fork (leaf 16040730831) (leaf 14027448463))))))
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13893198023) (leaf 14966972619)) (.fork (leaf 16040714443) (.fork (leaf 13893197967) (leaf 14966972615)))) (.fork (.fork (leaf 16040714439) (.fork (leaf 13893165199) (leaf 16040845519))) (.fork (leaf 14966972559) (.fork (leaf 16040714383) (leaf 71939277558301698440085646))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 53331750412365))) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 114912858317001))))))
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (leaf 132505178595473) (.fork (leaf 1728595) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63228026200147) (.fork (leaf 63228026216531) (leaf 63227757748243))) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (leaf 133605361377491) (.fork (leaf 133605092909251) (leaf 133605092909203))) (.fork (leaf 1744981) (.fork (leaf 51133264076869) (leaf 51133264076821))))))
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933972254741) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 119311307530389) (.fork (leaf 121510330785989) (leaf 121510330785941))) (.fork (leaf 117112149942421) (.fork (leaf 121510599237829) (leaf 121510599237781))))) (.fork (.fork (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (leaf 48934106587159) (.fork (leaf 52232775720983) (leaf 48934106488855))))))
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 65426915254295) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 135804653084887))) (.fork (leaf 122610110881943) (.fork (leaf 119311441649815) (leaf 135804250415255))))) (.fork (.fork (.fork (leaf 9076798002144061571270) (.fork (leaf 8191327264458147414166) (leaf 9076798002144061571222))) (.fork (leaf 9076770979996205891734) (.fork (leaf 9076798002144061472918) (leaf 9076798001593970114710)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 53332287348809))))))
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (leaf 66526426767385) (.fork (leaf 103972048106303450790821912) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))))
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)))) (.fork (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 104576584825608357357961290))) (.fork (leaf 104575551798932480008470554) (.fork (leaf 104576584825608357357961242) (leaf 104576584825608357357895706))))))
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 104576584825607806998102042) (.fork (leaf 138003542139035) (leaf 9224371956933029675210))) (.fork (leaf 8191345281055680184474) (.fork (leaf 9224371956933029675162) (leaf 9224371956933029609626)))) (.fork (.fork (leaf 9224371956382669815962) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (leaf 53332555817037) (.fork (leaf 51133398294605) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660))) (.fork (leaf 105181121531399715324264476) (.fork (leaf 123709890978005) (leaf 123709890977997)))) (.fork (.fork (leaf 123709890977949) (.fork (leaf 121510733455565) (leaf 139103053766869))) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 123709890928797))))))
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 9298167940976811344076) (.fork (leaf 9298167940976811344028) (leaf 9298154428528259072156)))) (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 53332690034767))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701903) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 52232909938767) (.fork (leaf 69825364451407) (leaf 52232909873183))) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364353055)))) (.fork (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 122610245099727))))))
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612367) (leaf 122610245034143)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699514015)))) (.fork (.fork (leaf 1843297) (.fork (leaf 70925010329689) (leaf 70925010313305))) (.fork (leaf 53332555800609) (.fork (leaf 70925010313249) (leaf 53332287299617))))) (.fork (.fork (.fork (leaf 70925010280481) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 141302345490649) (leaf 123710025179297))) (.fork (leaf 141302345474265) (.fork (leaf 123709890961569) (leaf 141302345474257))))))
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 123709622460577) (.fork (leaf 141302345441441) (leaf 9445746397716005191888)))) (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 1859683))))) (.fork (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63229100089443))) (.fork (leaf 63228831621187) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782147))) (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 1876069))))))
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 55531981545509))) (.fork (leaf 59930430971941) (.fork (leaf 57731139018789) (leaf 64328745918501)))) (.fork (.fork (leaf 59930162274341) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681061))) (.fork (leaf 125909316706469) (.fork (leaf 130307766132933) (leaf 130307766132901)))) (.fork (.fork (leaf 134705812644005) (.fork (leaf 128108474179749) (leaf 130307497435301))) (.fork (leaf 9003074085041039229124) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))))
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 65427989127207) (leaf 57731273252903)))) (.fork (.fork (leaf 108203214782563847118798918) (.fork (leaf 108203214782563847118798886) (leaf 108203214755541699262988326))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 108203214782563297027211302) (leaf 135805324288167))))) (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 9076870068535266394310) (leaf 9076870068535266394278))) (.fork (leaf 8781695141208057757862) (.fork (leaf 9076843046387410583718) (leaf 9076870068535266164902)))) (.fork (.fork (leaf 9076870067985174806694) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (leaf 66527500755045) (.fork (leaf 57731273498697) (leaf 57731273498665))))))
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 108807751488355205487591464) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (leaf 128108608659657) (.fork (leaf 128108608659625) (leaf 136905372803303))))))
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144)))) (.fork (.fork (leaf 8855486620552901755048) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (leaf 9150666052578913616040) (.fork (leaf 1925227) (leaf 109412288176133265261609034))))))
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411845445267746617638954) (.fork (leaf 109412288176132714901618730) (leaf 131407546245291))) (.fork (leaf 138004616011947) (.fork (leaf 9224444023324234498250) (leaf 9224444023324234498218)))) (.fork (.fork (leaf 8781713157805590528170) (.fork (leaf 9224444023324234301610) (leaf 9224444022773874507946))) (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 62129722712141))))) (.fork (.fork (.fork (leaf 59930565189709) (.fork (leaf 62129722662989) (leaf 110016824881924623630434348))) (.fork (leaf 110016824881924623227781164) (.fork (leaf 132507057873125) (leaf 130307900350669)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 9298240007368016167116))) (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))))))
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929871) (.fork (leaf 62129856897103) (leaf 69826572574799)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 61030076833871) (leaf 69826438324303))) (.fork (leaf 61030076637231) (.fork (leaf 69826438291535) (leaf 61029808201775))))) (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 132507192090831) (leaf 132507192058063))) (.fork (leaf 140203907735759) (.fork (leaf 132507191861423) (leaf 131407411994831)))) (.fork (.fork (leaf 140203773485263) (.fork (leaf 131407411798191) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 1974385))))))
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926084202601) (leaf 62129856913457)) (.fork (leaf 70926084186217) (.fork (leaf 62129722695729) (leaf 70926084186161)))) (.fork (.fork (leaf 70926084153393) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991730552880) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 141303419347121))) (.fork (leaf 141303419314385) (.fork (leaf 141303419314353) (leaf 132506789224625)))) (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))))
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))) (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))))))
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 66528306159717))))) (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))))))
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215895)))) (.fork (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (leaf 135805995376855) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 9372063017957162926262) (.fork (leaf 2039929) (leaf 70926621139049))) (.fork (leaf 70926621139033) (.fork (leaf 70926621139001) (leaf 70926621122665))))))
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926621122617) (leaf 66528305946681)) (.fork (leaf 70926621024345) (.fork (leaf 70926621024313) (leaf 70926620893241)))) (.fork (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956299993))) (.fork (leaf 141303956299961) (.fork (leaf 136905775456441) (leaf 136905775325369)))) (.fork (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 136905641238713))) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 141303956054201))))))
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 67627683504219))))) (.fork (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 138005018665179)))) (.fork (.fork (leaf 138005018534075) (.fork (leaf 70926889492541) (leaf 70926889361469))) (.fork (leaf 68726792364093) (.fork (leaf 141304224768189) (leaf 141304224653501))))))
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224522429) (.fork (leaf 139104127525053) (leaf 2089087))) (.fork (leaf 70927023824959) (.fork (leaf 70927023792191) (leaf 70927023726655)))) (.fork (.fork (leaf 70927023595583) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 115457101795695841518534718) (.fork (leaf 141304358985967) (leaf 141304358985919))) (.fork (leaf 141304358953151) (.fork (leaf 141304358887615) (leaf 141304358756543)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))))
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70926889590881))) (.fork (leaf 70926621089889) (.fork (leaf 70926620958785) (leaf 116061638510497148122693696))))) (.fork (.fork (.fork (leaf 141304359002361) (.fork (leaf 141304359002353) (leaf 141304359002337))) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358904033)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751841))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))))
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))) (.fork (.fork (leaf 9482761497348356702400) (.fork (leaf 3187075) (leaf 3219847))) (.fork (leaf 3252619) (.fork (leaf 3285391) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3211529))) (.fork (leaf 3227913) (.fork (leaf 3260681) (leaf 3326217))))))
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3244301) (.fork (leaf 3326221) (leaf 3178773)))) (.fork (.fork (leaf 3195157) (.fork (leaf 3227925) (leaf 3277077))) (.fork (leaf 3293461) (.fork (leaf 3326229) (leaf 3162391))))) (.fork (.fork (.fork (leaf 3211543) (.fork (leaf 3522841) (leaf 3162395))) (.fork (leaf 3195163) (.fork (leaf 3293467) (leaf 3326235)))) (.fork (.fork (leaf 3522847) (.fork (leaf 3178785) (leaf 3211553))) (.fork (leaf 3244321) (.fork (leaf 3178789) (leaf 3195173))))))
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227941) (.fork (leaf 3260709) (leaf 3309861))) (.fork (leaf 3326245) (.fork (leaf 3162407) (leaf 3211559)))) (.fork (.fork (leaf 3162411) (.fork (leaf 3522863) (leaf 3178801))) (.fork (leaf 3211569) (.fork (leaf 3244337) (leaf 3309873))))) (.fork (.fork (.fork (leaf 3522871) (.fork (leaf 3178809) (leaf 3211577))) (.fork (leaf 3277113) (.fork (leaf 3309881) (leaf 3326265)))) (.fork (.fork (leaf 3244349) (.fork (leaf 3162431) (leaf 3350935))) (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3260741))))))
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293509) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3375433) (leaf 3424585)))) (.fork (.fork (leaf 3490121) (.fork (leaf 3539273) (leaf 3490125))) (.fork (leaf 3490127) (.fork (leaf 3473749) (leaf 3490133))))) (.fork (.fork (.fork (leaf 3359063) (.fork (leaf 3408215) (leaf 3490135))) (.fork (leaf 3211609) (.fork (leaf 3342681) (leaf 3391835)))) (.fork (.fork (leaf 3473755) (.fork (leaf 3490139) (leaf 3244381))) (.fork (leaf 3375457) (.fork (leaf 3440993) (leaf 3473761))))))
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3375461)) (.fork (leaf 3457381) (.fork (leaf 3359079) (leaf 3408231)))) (.fork (.fork (leaf 3457383) (.fork (leaf 3506535) (leaf 3539303))) (.fork (leaf 3211625) (.fork (leaf 3359083) (leaf 3391851))))) (.fork (.fork (.fork (leaf 3457387) (.fork (leaf 3506539) (leaf 3178861))) (.fork (leaf 3244397) (.fork (leaf 3342701) (leaf 3285391)))) (.fork (.fork (leaf 3375473) (.fork (leaf 3457393) (leaf 3506545))) (.fork (leaf 3473779) (.fork (leaf 3506547) (leaf 3252619))))))
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3359103) (leaf 3383707))) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3211649))))) (.fork (.fork (.fork (leaf 1179664) (.fork (leaf 1245208) (leaf 1294366))) (.fork (leaf 1376296) (.fork (leaf 1425454) (leaf 1490998)))) (.fork (.fork (leaf 1638472) (.fork (leaf 1671244) (leaf 1736788))) (.fork (leaf 1753174) (.fork (leaf 1785946) (leaf 1835104))))))
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1867876) (.fork (leaf 1884262) (leaf 1917034))) (.fork (leaf 1966192) (.fork (leaf 2031736) (leaf 2080894)))) (.fork (.fork (leaf 1114120) (.fork (leaf 1146892) (leaf 1212436))) (.fork (leaf 1228822) (.fork (leaf 1261594) (leaf 1310752))))) (.fork (.fork (.fork (leaf 1343524) (.fork (leaf 1359910) (leaf 1392682))) (.fork (leaf 1441840) (.fork (leaf 1507384) (leaf 1556542)))) (.fork (.fork (leaf 1605700) (.fork (leaf 1769560) (leaf 1802332))) (.fork (leaf 1900648) (.fork (leaf 1933420) (leaf 2097280))))))
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert123556
namespace Cert123556
open Q7.Orbit123556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,29,38,56]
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
    xs.length + cs.length = (common b).length + 1 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
  if b then [7,11,14,19,22,26,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,43,45,51,53,63]
def which (s t x : Nat) := if x = 99 ∨ x = 99 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = (common b).length + 1 ∧ s<2 ∧ t<2) :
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
end Cert123556
namespace Q7.Orbit123556
open Cert123556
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
end Q7.Orbit123556
namespace Q7.Orbit123556
open Cert123556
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
end Q7.Orbit123556
namespace Q7.Orbit123556
open Cert123556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 29 38 56 = [1,2,3,5,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most common.length-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = (common b).length + 1) (pc : ∀ y ∈ cs, present (assign p) y) :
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
  rw [List.length_append] at sum
  change cs.length + missing w (common b) ≤ (common b).length at sum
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
end Q7.Orbit123556
namespace Cert123556
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 17, 33] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), ⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 7, 19] (by decide)), (m.upC 3 0 [2, 7, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 7, 35] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [7, 11, 19] (by decide)), (m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [5, 6, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.upC 4 1 [5, 0, 20] (by decide)), (m.upC 4 1 [5, 0, 36] (by decide))⟩⟩, ⟨(m.upC 4 1 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [0, 12, 36] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [7, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [4, 7, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 37] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩, ⟨(m.upC 5 1 [7, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), ⟨(m.upC 6 0 [7, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 7 (by decide)), ⟨(m.upC 7 0 [5, 3, 15] (by decide)), (m.upC 7 0 [5, 3, 23] (by decide))⟩⟩, ⟨(m.upC 7 0 [5, 15, 23] (by decide)), ⟨(m.upC 7 0 [3, 15, 23] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 15] (by decide)), ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 3, 15] (by decide)), ⟨(m.upC 7 1 [5, 3, 23] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 7 1 [5, 15, 23] (by decide)), (m.upC 7 1 [5, 15, 39] (by decide))⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 23] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩, ⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 10, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [13, 1, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 0 [11, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 10 0 [8, 14, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)), ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 27] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [10, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 3, 43] (by decide)), ⟨(m.upC 11 0 [10, 27, 43] (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 15, 27] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)), ⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩⟩, ⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩⟩, ⟨(m.upC 11 1 [10, 9, 3] (by decide)), ⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 15, 3] (by decide)), (m.upC 11 1 [10, 15, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 43] (by decide)), ⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 3] (by decide)), (m.upC 11 1 [9, 15, 27] (by decide))⟩⟩, ⟨(m.upC 11 1 [9, 15, 43] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), ⟨(m.upC 11 1 [15, 3, 27] (by decide)), (m.upC 11 1 [15, 3, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [15, 27, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)), ⟨(m.upC 12 0 [14, 4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩⟩, ⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 4, 44] (by decide)), ⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 15, 29] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 5, 29] (by decide)), ⟨(m.upC 13 0 [12, 29, 45] (by decide)), (m.upC 13 0 [15, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [15, 5, 29] (by decide)), ⟨(m.upC 13 0 [15, 29, 45] (by decide)), (m.upC 13 0 [9, 5, 29] (by decide))⟩⟩, ⟨(m.upC 13 0 [9, 29, 45] (by decide)), ⟨(m.upC 13 0 [5, 29, 45] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.upC 13 1 [15, 9, 29] (by decide)), (m.upC 13 1 [15, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)), ⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)), ⟨(m.upC 14 0 [15, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 6, 30] (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [15, 12, 10] (by decide)), (m.upC 14 1 [15, 12, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [15, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 47] (by decide))⟩⟩, ⟨(m.upC 15 0 [11, 7, 47] (by decide)), ⟨(m.upC 15 0 [7, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), ⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 11, 47] (by decide)), ⟨(m.upC 15 1 [14, 7, 47] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)), ⟨(m.upC 15 1 [13, 11, 47] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)), ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), ⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 18, 0] (by decide))⟩⟩, ⟨(m.upC 16 0 [17, 20, 0] (by decide)), ⟨(m.upC 16 0 [18, 20, 0] (by decide)), (m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)), ⟨(m.upC 16 1 [17, 24, 0] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 20, 0] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 17 0 [19, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [16, 19, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [16, 26, 50] (by decide)), (m.upC 18 0 [22, 26, 50] (by decide))⟩⟩, ⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 23, 3] (by decide)), ⟨(m.upC 19 0 [18, 23, 51] (by decide)), (m.upC 19 0 [18, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 23, 27] (by decide))⟩⟩, ⟨(m.upC 19 0 [17, 23, 3] (by decide)), ⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [23, 27, 3] (by decide)), ⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨(m.upC 19 1 [18, 17, 3] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)), ⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩⟩, ⟨(m.upC 19 1 [18, 27, 51] (by decide)), ⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.upC 19 1 [17, 23, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)), ⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩⟩, ⟨(m.upC 19 1 [17, 27, 51] (by decide)), ⟨(m.upC 19 1 [17, 3, 51] (by decide)), (m.upC 19 1 [23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)), (m.upC 19 1 [23, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.sepC 20 (by decide)), ⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.upC 20 1 [21, 22, 52] (by decide)), (m.upC 20 1 [22, 16, 52] (by decide))⟩⟩, ⟨(m.upC 20 1 [22, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 23, 29] (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.upC 21 0 [23, 17, 29] (by decide))⟩, ⟨(m.upC 21 0 [23, 29, 5] (by decide)), ⟨(m.upC 21 0 [23, 29, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 29] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 17, 29] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)), ⟨(m.upC 21 1 [23, 29, 5] (by decide)), (m.upC 21 1 [23, 29, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 22 (by decide)), ⟨(m.upC 22 0 [23, 20, 18] (by decide)), (m.upC 22 0 [23, 20, 30] (by decide))⟩⟩, ⟨(m.upC 22 0 [23, 18, 30] (by decide)), ⟨(m.upC 22 0 [23, 30, 6] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨(m.upC 22 0 [20, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [23, 20, 18] (by decide)), (m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)), ⟨(m.upC 22 1 [23, 18, 30] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [23, 30, 6] (by decide)), ⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)), ⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [19, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 19] (by decide)), ⟨(m.upC 23 1 [22, 19, 7] (by decide)), (m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩, ⟨(m.upC 24 1 [25, 26, 56] (by decide)), ⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩⟩, ⟨(m.upC 25 0 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)), (m.upC 25 1 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 30, 18] (by decide))⟩⟩, ⟨(m.upC 26 0 [27, 30, 10] (by decide)), ⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [27, 30, 18] (by decide)), ⟨(m.upC 26 1 [27, 30, 10] (by decide)), (m.upC 26 1 [27, 30, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)), ⟨(m.upC 26 1 [27, 18, 58] (by decide)), (m.upC 26 1 [27, 10, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.upC 26 1 [30, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 19, 11] (by decide)), ⟨(m.upC 27 0 [26, 19, 59] (by decide)), (m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)), ⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), ⟨(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), ⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 59] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)), (m.upC 27 1 [26, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 59] (by decide)), ⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩⟩, ⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 30, 12] (by decide)), ⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 1 [29, 30, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)), ⟨(m.upC 28 1 [29, 30, 60] (by decide)), (m.upC 28 1 [29, 20, 12] (by decide))⟩⟩, ⟨(m.upC 28 1 [29, 20, 60] (by decide)), ⟨(m.pinC 29 0 (by decide)), (m.pinC 29 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 25] (by decide)), (m.upC 29 0 [28, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25] (by decide)), ⟨(m.upC 29 0 [31, 21] (by decide)), (m.upC 29 0 [31, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 61] (by decide)), ⟨(m.upC 29 0 [25, 21] (by decide)), (m.upC 29 0 [25, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [21, 13] (by decide)), ⟨(m.lowC 29 0 [28, 31, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [28, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 25] (by decide)), ⟨(m.upC 29 1 [28, 21] (by decide)), (m.upC 29 1 [28, 13] (by decide))⟩⟩, ⟨(m.upC 29 1 [28, 61] (by decide)), ⟨(m.upC 29 1 [31, 25] (by decide)), (m.upC 29 1 [31, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 13] (by decide)), ⟨(m.upC 29 1 [31, 61] (by decide)), (m.upC 29 1 [25, 21] (by decide))⟩⟩, ⟨(m.upC 29 1 [25, 13] (by decide)), ⟨(m.upC 29 1 [25, 61] (by decide)), (m.upC 29 1 [21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 29 1 [21, 61] (by decide)), (m.upC 29 1 [13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)), ⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [22, 14, 62] (by decide)), ⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)), ⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 29, 23] (by decide)), ⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)), ⟨(m.upC 31 0 [29, 27, 15] (by decide)), (m.upC 31 0 [29, 27, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 23, 15] (by decide)), ⟨(m.upC 31 0 [29, 23, 63] (by decide)), (m.upC 31 0 [29, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 29, 27] (by decide)), ⟨(m.upC 31 1 [30, 29, 23] (by decide)), (m.upC 31 1 [30, 29, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 29, 63] (by decide)), ⟨(m.upC 31 1 [29, 27, 23] (by decide)), (m.upC 31 1 [29, 27, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)), ⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 15, 63] (by decide)), ⟨(m.upC 32 0 [33, 34, 0] (by decide)), (m.upC 32 1 [33, 34, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [33, 36, 0] (by decide)), ⟨(m.upC 32 1 [33, 40, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)), ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)), ⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 37, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)), ⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [35, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 32, 38] (by decide)), ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), ⟨(m.upC 34 1 [32, 38, 42] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 43, 51] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 43, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [39, 43, 3] (by decide)), ⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.upC 35 0 [43, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩⟩, ⟨(m.upC 35 1 [33, 39, 43] (by decide)), ⟨(m.upC 35 1 [33, 39, 51] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [33, 43, 3] (by decide)), ⟨(m.upC 35 1 [33, 51, 3] (by decide)), (m.upC 35 1 [39, 43, 51] (by decide))⟩⟩, ⟨(m.upC 35 1 [39, 51, 3] (by decide)), ⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.sepC 36 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 36 0 [37, 38, 44] (by decide)), ⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.upC 36 0 [38, 44, 52] (by decide))⟩⟩, ⟨(m.upC 36 1 [37, 38, 32] (by decide)), ⟨(m.upC 36 1 [37, 38, 44] (by decide)), (m.upC 36 1 [37, 38, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 1 [37, 38, 4] (by decide)), ⟨(m.upC 36 1 [38, 44, 52] (by decide)), (m.upC 36 1 [38, 44, 4] (by decide))⟩⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [33, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩, ⟨(m.upC 37 1 [36, 33, 45] (by decide)), ⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [39, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [33, 45, 53] (by decide)), ⟨(m.upC 37 1 [33, 45, 5] (by decide)), (m.upC 37 1 [33, 53, 5] (by decide))⟩⟩, ⟨(m.upC 37 1 [45, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), ⟨(m.pinC 38 0 (by decide)), (m.pinC 38 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36] (by decide)), ⟨(m.upC 38 0 [39, 34] (by decide)), (m.upC 38 0 [39, 46] (by decide))⟩⟩, ⟨(m.upC 38 0 [39, 54] (by decide)), ⟨(m.upC 38 0 [39, 6] (by decide)), (m.upC 38 0 [36, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 54] (by decide)), ⟨(m.upC 38 0 [34, 46] (by decide)), (m.upC 38 0 [34, 54] (by decide))⟩⟩, ⟨(m.upC 38 0 [34, 6] (by decide)), ⟨(m.upC 38 0 [46, 54] (by decide)), (m.upC 38 0 [46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [39, 36] (by decide)), (m.upC 38 1 [39, 34] (by decide))⟩⟩, ⟨(m.upC 38 1 [39, 46] (by decide)), ⟨(m.upC 38 1 [39, 54] (by decide)), (m.upC 38 1 [39, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 38 1 [36, 34] (by decide)), (m.upC 38 1 [36, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 54] (by decide)), ⟨(m.upC 38 1 [36, 6] (by decide)), (m.upC 38 1 [34, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [34, 54] (by decide)), ⟨(m.upC 38 1 [34, 6] (by decide)), (m.upC 38 1 [46, 54] (by decide))⟩⟩, ⟨(m.upC 38 1 [46, 6] (by decide)), ⟨(m.upC 38 1 [54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 0 [38, 37, 47] (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 37, 55] (by decide)), ⟨(m.upC 39 0 [38, 37, 7] (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 47, 7] (by decide)), ⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [38, 37, 47] (by decide)), (m.upC 39 1 [38, 37, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 7] (by decide)), ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)), ⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.upC 40 0 [42, 56, 8] (by decide))⟩⟩, ⟨(m.upC 40 1 [41, 42, 56] (by decide)), ⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)), ⟨(m.upC 40 1 [42, 32, 56] (by decide)), (m.upC 40 1 [42, 56, 8] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [43, 45, 33] (by decide)), (m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)), ⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 33, 9] (by decide)), ⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)), ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨(m.upC 42 0 [43, 40, 10] (by decide)), ⟨(m.upC 42 0 [43, 46, 10] (by decide)), (m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨(m.upC 42 0 [43, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), ⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)), (m.upC 43 0 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 59] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)), ⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), ⟨(m.upC 43 0 [47, 35, 11] (by decide)), (m.upC 43 0 [47, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))⟩⟩, ⟨(m.lowC 44 0 [45, 46, 40, 36, 12] (by decide)), ⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)), (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 44 0 [46, 40, 36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))⟩⟩, ⟨(m.lowC 44 1 [45, 46, 40, 36, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 44 1 [46, 40, 36, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [44, 47, 41] (by decide))⟩⟩, ⟨(m.upC 45 0 [44, 47, 37] (by decide)), ⟨(m.upC 45 0 [44, 41, 37] (by decide)), (m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩⟩, ⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)), ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), ⟨(m.upC 45 1 [44, 41, 37] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [44, 37, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)), (m.upC 45 1 [41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩⟩, ⟨(m.upC 46 0 [47, 42, 38] (by decide)), ⟨(m.upC 46 0 [47, 38, 62] (by decide)), (m.upC 46 0 [47, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [44, 42, 38] (by decide)), ⟨(m.upC 46 0 [44, 38, 62] (by decide)), (m.upC 46 0 [44, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)), ⟨(m.upC 46 1 [47, 44, 38] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [44, 42, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 38, 62] (by decide)), (m.upC 46 1 [44, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 47 (by decide)), ⟨(m.upC 47 0 [46, 43, 63] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩⟩, ⟨(m.upC 47 0 [45, 43, 15] (by decide)), ⟨(m.upC 47 0 [45, 63, 15] (by decide)), (m.upC 47 0 [43, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [43, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩, ⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 43, 15] (by decide))⟩⟩, ⟨(m.upC 47 1 [45, 43, 63] (by decide)), ⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), ⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.sepC 48 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)), ⟨(m.upC 48 0 [49, 52, 56] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 56, 32] (by decide)), ⟨(m.upC 48 1 [49, 50, 56] (by decide)), (m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)), ⟨(m.upC 48 1 [50, 52, 56] (by decide)), (m.upC 48 1 [50, 56, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 56, 16] (by decide)), ⟨(m.upC 48 1 [52, 56, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 49 0 [48, 53, 33] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [51, 53, 17] (by decide)), ⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [53, 33, 17] (by decide)), ⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩, ⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)), ⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [51, 57, 17] (by decide)), ⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 33, 17] (by decide))⟩⟩, ⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)), ⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 58, 18] (by decide)), (m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 34] (by decide)), ⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)), (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))⟩⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.lowC 50 0 [48, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 48, 54, 58, 34] (by decide)), (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩, ⟨(m.lowC 50 1 [51, 48, 54, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 48, 58, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [48, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 49, 55] (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 49, 59] (by decide)), ⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)), (m.upC 51 0 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 19] (by decide)), ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 55, 59] (by decide)), (m.upC 51 0 [49, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 55, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [55, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 49, 55] (by decide)), (m.upC 51 1 [50, 49, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 49, 35] (by decide)), ⟨(m.upC 51 1 [50, 49, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 35] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 35] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 36, 20] (by decide)), ⟨(m.lowC 52 0 [54, 48, 60, 36, 20] (by decide)), (m.upC 52 1 [53, 54, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [53, 60, 20] (by decide)), ⟨(m.lowC 52 1 [53, 54, 48, 60, 36] (by decide)), (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 52 1 [53, 54, 48, 36, 20] (by decide)), ⟨(m.lowC 52 1 [53, 54, 60, 36, 20] (by decide)), (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))⟩⟩, ⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [52, 55, 49] (by decide)), (m.upC 53 0 [52, 55, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [52, 49, 37] (by decide)), ⟨(m.upC 53 0 [55, 49, 37] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), ⟨(m.upC 53 1 [52, 55, 49] (by decide)), (m.upC 53 1 [52, 49, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 38] (by decide)), ⟨(m.upC 54 0 [55, 50, 38] (by decide)), (m.upC 54 0 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [55, 38, 22] (by decide)), ⟨(m.upC 54 0 [52, 50, 38] (by decide)), (m.upC 54 0 [52, 62, 38] (by decide))⟩⟩, ⟨(m.upC 54 0 [52, 38, 22] (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 50, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [52, 62, 38] (by decide)), ⟨(m.upC 54 1 [52, 38, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [50, 38, 22] (by decide)), ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.upC 55 0 [54, 51, 63] (by decide)), (m.upC 55 0 [54, 51, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 51, 63] (by decide)), ⟨(m.upC 55 0 [53, 51, 23] (by decide)), (m.upC 55 0 [53, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [51, 63, 23] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩, ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), ⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), ⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 23] (by decide))⟩⟩, ⟨(m.upC 55 1 [51, 63, 39] (by decide)), ⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.pinC 56 0 (by decide)), (m.pinC 56 1 (by decide))⟩, ⟨(m.upC 56 0 [57, 58] (by decide)), ⟨(m.upC 56 0 [57, 60] (by decide)), (m.upC 56 0 [57, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 40] (by decide)), ⟨(m.upC 56 0 [57, 24] (by decide)), (m.upC 56 0 [58, 60] (by decide))⟩⟩, ⟨(m.upC 56 0 [58, 48] (by decide)), ⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)), ⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩⟩, ⟨(m.upC 56 0 [48, 24] (by decide)), ⟨(m.upC 56 0 [40, 24] (by decide)), (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 58] (by decide)), ⟨(m.upC 56 1 [57, 60] (by decide)), (m.upC 56 1 [57, 48] (by decide))⟩⟩, ⟨(m.upC 56 1 [57, 40] (by decide)), ⟨(m.upC 56 1 [57, 24] (by decide)), (m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)), ⟨(m.upC 56 1 [58, 40] (by decide)), (m.upC 56 1 [58, 24] (by decide))⟩⟩, ⟨(m.upC 56 1 [60, 48] (by decide)), ⟨(m.upC 56 1 [60, 40] (by decide)), (m.upC 56 1 [60, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [48, 40] (by decide)), ⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩⟩, ⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)), ⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩⟩, ⟨(m.upC 57 1 [56, 59, 49] (by decide)), ⟨(m.upC 57 1 [56, 59, 41] (by decide)), (m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)), ⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 56, 62] (by decide)), ⟨(m.upC 58 0 [59, 56, 50] (by decide)), (m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)), (m.upC 58 0 [56, 62, 50] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 42] (by decide)), ⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)), ⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.upC 58 1 [59, 56, 62] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 56, 50] (by decide)), ⟨(m.upC 58 1 [59, 56, 42] (by decide)), (m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)), ⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [56, 50, 42] (by decide)), ⟨(m.upC 58 1 [56, 50, 26] (by decide)), (m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 63, 51] (by decide))⟩⟩, ⟨(m.upC 59 0 [58, 63, 43] (by decide)), ⟨(m.upC 59 0 [58, 63, 27] (by decide)), (m.upC 59 0 [57, 63, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 59 0 [57, 63, 27] (by decide)), (m.upC 59 0 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 0 [63, 51, 43] (by decide)), ⟨(m.upC 59 0 [63, 51, 27] (by decide)), (m.upC 59 0 [63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 63, 51] (by decide)), (m.upC 59 1 [58, 63, 43] (by decide))⟩⟩, ⟨(m.upC 59 1 [58, 63, 27] (by decide)), ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)), ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), ⟨(m.upC 59 1 [63, 51, 27] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 56, 52] (by decide)), ⟨(m.upC 60 0 [62, 56, 44] (by decide)), (m.upC 60 0 [56, 52, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)), ⟨(m.upC 60 1 [61, 56, 52] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [62, 56, 52] (by decide)), ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [56, 52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)), ⟨(m.upC 61 0 [63, 53, 29] (by decide)), (m.upC 61 0 [63, 45, 29] (by decide))⟩⟩, ⟨(m.upC 61 0 [53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 63, 29] (by decide)), (m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)), ⟨(m.upC 61 1 [53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 30] (by decide)), ⟨(m.upC 62 0 [63, 58, 30] (by decide)), (m.upC 62 0 [63, 54, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [63, 60, 54] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 59] (by decide)), ⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [61, 59, 47] (by decide))⟩⟩, ⟨(m.upC 63 0 [59, 55, 47] (by decide)), ⟨(m.upC 63 0 [59, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)), ⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 59, 55] (by decide)), ⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 55, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 55, 47] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨(m.conC 2 (by decide)), ⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 5 (by decide)), ⟨(m.conC 7 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨(m.conC 9 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨(m.bitC 3 2 (by decide)), ⟨(m.bitC 3 3 (by decide)), (m.bitC 3 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩, ⟨(m.bitC 5 2 (by decide)), ⟨(m.bitC 5 5 (by decide)), (m.bitC 9 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 (by decide)), ⟨(m.bitC 9 2 (by decide)), (m.bitC 9 3 (by decide))⟩⟩, ⟨(m.bitC 9 4 (by decide)), ⟨(m.bitC 9 5 (by decide)), (m.bitC 10 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 1 (by decide)), ⟨(m.bitC 11 5 (by decide)), (m.bitC 12 0 (by decide))⟩⟩, ⟨(m.bitC 12 1 (by decide)), ⟨(m.bitC 12 4 (by decide)), (m.bitC 12 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 5 (by decide)), ⟨(m.bitC 15 0 (by decide)), (m.bitC 15 1 (by decide))⟩⟩, ⟨(m.bitC 15 2 (by decide)), ⟨(m.bitC 17 0 (by decide)), (m.bitC 17 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 17 2 (by decide)), ⟨(m.bitC 17 3 (by decide)), (m.bitC 17 4 (by decide))⟩⟩, ⟨(m.bitC 17 5 (by decide)), ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 (by decide)), ⟨(m.bitC 22 5 (by decide)), (m.bitC 23 0 (by decide))⟩⟩, ⟨(m.bitC 23 1 (by decide)), ⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 5 (by decide)), ⟨(m.bitC 27 0 (by decide)), (m.bitC 27 1 (by decide))⟩⟩, ⟨(m.bitC 27 3 (by decide)), ⟨(m.bitC 27 4 (by decide)), (m.bitC 27 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 2 (by decide)), ⟨(m.bitC 30 0 (by decide)), (m.conC 5 (by decide))⟩⟩, ⟨(m.bitC 33 1 (by decide)), ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩, ⟨(m.bitC 34 0 (by decide)), ⟨(m.bitC 35 0 (by decide)), (m.bitC 35 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 4 (by decide)), ⟨(m.bitC 35 5 (by decide)), (m.bitC 37 4 (by decide))⟩⟩, ⟨(m.bitC 38 4 (by decide)), ⟨(m.bitC 41 3 (by decide)), (m.bitC 41 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 (by decide)), ⟨(m.bitC 42 1 (by decide)), (m.bitC 42 4 (by decide))⟩⟩, ⟨(m.bitC 43 1 (by decide)), ⟨(m.bitC 43 5 (by decide)), (m.bitC 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 44 3 (by decide)), ⟨(m.bitC 44 4 (by decide)), (m.bitC 45 2 (by decide))⟩⟩, ⟨(m.bitC 47 0 (by decide)), ⟨(m.bitC 47 2 (by decide)), (m.bitC 47 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 47 4 (by decide)), (m.bitC 49 0 (by decide))⟩, ⟨(m.bitC 49 3 (by decide)), ⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 3 (by decide)), ⟨(m.bitC 50 4 (by decide)), (m.bitC 50 5 (by decide))⟩⟩, ⟨(m.bitC 51 1 (by decide)), ⟨(m.bitC 52 0 (by decide)), (m.bitC 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 52 3 (by decide)), ⟨(m.bitC 52 4 (by decide)), (m.bitC 53 0 (by decide))⟩⟩, ⟨(m.bitC 53 2 (by decide)), ⟨(m.bitC 53 5 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 0 (by decide)), ⟨(m.bitC 55 3 (by decide)), (m.bitC 55 4 (by decide))⟩⟩, ⟨(m.bitC 56 3 (by decide)), ⟨(m.bitC 56 4 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.bitC 59 0 (by decide)), (m.bitC 59 3 (by decide))⟩, ⟨(m.bitC 59 4 (by decide)), ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), ⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.bitC 62 3 (by decide)), ⟨(m.bitC 62 4 (by decide)), (m.bitC 63 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7] [] 0 0 (by decide)), ⟨(m.poolC true [11] [] 0 0 (by decide)), (m.poolC true [14] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [19] [] 0 0 (by decide)), ⟨(m.poolC true [22] [] 0 0 (by decide)), (m.poolC true [26] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35] [] 0 0 (by decide)), ⟨(m.poolC true [37] [] 0 0 (by decide)), (m.poolC true [41] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [42] [] 0 0 (by decide)), ⟨(m.poolC true [44] [] 0 0 (by decide)), (m.poolC true [47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [49] [] 0 0 (by decide)), ⟨(m.poolC true [50] [] 0 0 (by decide)), (m.poolC true [52] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [55] [] 0 0 (by decide)), ⟨(m.poolC true [59] [] 0 0 (by decide)), (m.poolC true [62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [3] [] 0 0 (by decide)), ⟨(m.poolC false [5] [] 0 0 (by decide)), (m.poolC false [9] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC false [10] [] 0 0 (by decide)), ⟨(m.poolC false [12] [] 0 0 (by decide)), (m.poolC false [15] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [17] [] 0 0 (by decide)), ⟨(m.poolC false [18] [] 0 0 (by decide)), (m.poolC false [20] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC false [23] [] 0 0 (by decide)), ⟨(m.poolC false [27] [] 0 0 (by decide)), (m.poolC false [30] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [33] [] 0 0 (by decide)), ⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [45] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC false [51] [] 0 0 (by decide)), ⟨(m.poolC false [53] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert123556
namespace Q7.Orbit123556
open Cert123556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 29, 38, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123556
namespace Packed123556
open Replay
def s0 := Cert123556.trie
theorem start {f : Nat → Bool} (c : Cert123556.Roots f) : Good f s0 := init c
end Packed123556
namespace Packed123556
open Replay
def a0 : List Nat := [1879216128,5100441601,2953023490,5100507139,9395474436,5100638213,9395605510,9395867655,36243148808,37316890633,39464374282,43759341579,37316956172,39464439821,43759407118,52349341711,39464570896,43759538193,52349472786,43759800339,234555518615963271040208916,28589718409237,46181904453654,81366276542487,151735020720152,46182978195481,81367350284314,151736094461979,81369497767964,151738241945629,151742536912926,310099059052575,327691245096992,362875617185825,433244361363490,327692318838819,362876690927652,433245435105317,362878838411302,433247582588967,433251877556264,50579951030313,85764323119146,156133067296811,332089291673644,367273663762477,367277421858862,59377117925423,94561490014256,94565248110641,314498179502130,340886458568755,376070830657588,50583172649013,59379265671222,59379802542135,332092513292344,340888606314553,464033908625466,340889143185467,85771840229436,94567933251645,367281180872766,376077273894975,499222576205888,376077810765889,15839432770,14228557891,12080549956,3129662335560851464176511356997,51814174790,50203365447,50203103304,50202579017,67920302154,51813978187,51813716044,51813191757,67920498766,48592490575,48591966288,67920105553,46444482642,67919843411,67919319124,304677644092857763022901333,142953424654422,142951814041687,142951813517400,283691450142809,142949666033754,283691449880667,283691449356380,424462765559901,424462765297758,424462764773471,565200790982752,424461154685025,424461154160738,565200790786147,424459006677092,565200790524005,565200789999718,437658516033639,446454609055848,464046795100265,21745733738,21745602667,25504026732,29798994029,21743767662,20134989935,25503699056,29798666353,19059413106,29799452787,3307908780684086561796530835572,56109666421,56109535350,59867959415,64162926712,54498922617,59867762810,64162730107,54497087612,59867631741,64162599038,53423345791,64163385472,59865796737,287757110233195797568491650,178141555626115,213327001587844,248511373676677,178141553791110,213327001456775,248511373545608,178140480049289,248515668775050,213326999621771,248511371710604,459650896269453,494836342231182,530020714320015,459650894434448,494836342100113,530020714188946,459649820692627,530025009418388,494836340265109,530020712353942,213330760142999,213330760011928,279301994811545,213330758176922,208931639759003,279301457809564,279301457678493,208930564182174,279301455843487,494840100786336,494840100655265,560811335454882,494840098820259,490440980402340,560810798452901,490440978567334,560810798321831,490439904825512,560810796486825,248519427723434,248519427592363,279306290303148,248519425757357,244120307339438,279305753301167,244120305504432,279305753170097,244119231762610,279305751335091,530028768366772,530028768235701,560815630946486,530028766400695,525629647982776,560815093944505,525629646147770,560815093813435,525628572405948,560815091978429,31947657406,33021399231,31410196672,31409672385,33021464770,31947067587,31946543300,33020809413,33020285126,33019236551,26577834184,22281818313,3664450022650534889795930886346,66311590091,67385331916,65774129357,65773605070,65772556495,67385397456,66311000273,66310475986,67384742099,67384217812,67383169237,60941766870,60940718295,56645751000,302267762492004626020765913,266113224184026,266113223659739,257312835670236,547622564827357,547622564303070,547622563254495,538822176313568,538817880297697,279308438048994,266113761120483,266113760596196,266113759547621,279307900653798,279307900129511,279307899080936,261711419117801,261711418069226,261707123101931,560817778692332,547623101763821,547623101239534,547623100190959,560817241297136,560817240772849,560817239724274,543220759761139,543220758712564,543216463745269,279308974526710,279308974002423,270508586012920,560818852565241,556420268658938,556420268134651,560818315170044,560818314645757,552017926656254,552013630640383,283707557974272,283707557449985,274907169460482,565216898617603,565216898093316,556416510103813,3387146617999360958356053496070,1949364705284801585234122927706658224410899,249923909747528241232157641070361710877,249923911005428855758410904575608394034,2436534410577549752471422538039,4197862872450208056,4197862853926195513,30507031911845075185228310884684094,302264220284772689967223111,297430878387507287804907856,3603071038128361809,454608945811617181524201863,30508131202599960350695448744595852,53426365061067953050007,24502240283960079206180948271927704,3723878398533872701722057806234,308310176881662084819227044,2476167837747515523390018851245,20284816446847217958186242070188462,280487797456394575026212327043375829441,3026667452375732674,1361292982038416950169921350765528063971793,1101574351789164911667016324238964133090678866740515308,27747534777405380680921423966867951,3724002918926400748655388365303,20690494355526118389606937511039487]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 49927278044223323118505304278721291515811856717648236819337298076109288407150999385275762451733642293636427719408434810548005596013802162916245189958873654995847457658465940369255796666338474589707696716798514661082357611225113031230622157021766372058141752541228927756122997215301884345015755555776331963822078036710386976195107549489752745682506084734910172655138915901741618477671647800025294407157078504948105565618071118206352951318511800174681910763911594648372696539183313702470601031602514933764746629709833738797524706664908963367404880159992880390339981407558942273852743107374107396148524987279446218848022286611838652454169618254631888663175228781820579200613957645638287977702210030778833028409342221700882574204138946007083122339545361541913364745284321702371501277360983074088189059800950229683145695505184084422489072105393517281710516880376577074595349086075734496362634921026649669905189828896398607817270101498497686802269790076864948306483457041858153651281357370353973227658428434280413621528596862692718119660019977768904213006559313137362994367206363180968239737366742041131957288556054843552977182549920359696218742955826637198460457236114424768902486427369587896044553621816561887398123839520439881267971728119279429530745614360876234577460685485915871035100785019888886239739606460153215305252707824710442422329316672375202312257244655529101637999848793511604307389816442098646563600824691387271353755913770375229888540953244899300291350206761840385211965735555913154957876884920054163391390453587881776037598286153557380533092025870163224288955201426885932207594492632203619009446981065730806579273176138960437492613942552165238811607274571335585311134482358403378241117484962331336638005316748193822293749172917410594417735388227742051130460639541646240947006039674008885300892039794903268547354336439531801820472760800761614352377127275771304781087873978932939654062812211298569519668272726942958178457824059766222680079215609528537572244266898007628253564241627995593107688929556012937959591922484890511168493157624227675243189771121643497559971181364549878103930290729739870470566824407874018919459438153189267228092255411521893637070391542057158741367923327522052355171733538801800004267873403492752648494337116950408003311595677511085431683756879392102660281624304464963660222580097160974833447079023817085998353980946390412320643262016466070852889400831174953442791313219336011930794920556198600917110567814377706829873370482627202895428826922403678786699981821682622914192852459174415798977217702515540081212375279717765124644669956786739916824111606433786936340756139039123862929777826910885111961546076957264616130216041254931118476561438919496710696838109156012648770479736479649707501325406834450138140390939317066743016877799379846724740705149186549902547507915253921798388213847072044595299832760319898326678327091645721759167991339070818162198992229469770899626792795876168060027440886155554701739300451842778284403010511088687247378639382618880778653738660896749270180366458623313525596123799706648142248703767327675654003865497302292812936178161816198289898968580173512080292086993611047925110916191579002640709124261334288218191086066939074402394140128377130643588715829640130422824639281421876722786384981084027680995086932285394241399018142446521247599838463618168055813145562085494682007988338517217920612203273558266724611920775177189788994962489319193287612659143674854535525258720339483695801681039405911944114083740769391407661752300266837286131724667735776028960363901141637034179742140432833124979971130861721380202871982915108379429799376749649693149236679749900019407153967667603942309765478182896632973644788986528252134080925361904480578348772252560486323769953932680939302314604357303261333736177211420699311211410388810393480681808854404746222789492795215878439981169719755904090577213008744542749652652521551248795759420615786782923840996956841181186)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37635519638874768249346,283159803533686816647234044293746529017,2436559801414575300723966415610,30506853736732035994074366707733247,2047302233750989254247882681419387236291348,283159803533686817680287756616230736767,3723999292148941935559291179908,283159803533632414689446596753819472826,2047376678956473274625520123936830129214416,308308849310783845366469588,2297868199150041191821785994201,18823876313603518124832317005349417753155736568,37635645535139331511295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 60159598107870165970591427921317571094012888056411490907411066920830854172581069411029738713230848799989801010314923610364660162038669792309169785319033096824767694620814828887816186397216573821159236081623041560827142318349801150413588915101726070202694257228015550435938882793455370056881073493549463205549926251684293611033137918876239598152867076821707959244575794131991593554138685157870187314168280845653551090727911699376904583111470800004620672471745473195243480974300175053550251274147158922631944877683479268840132088266104763181508636829850820572990976263960078254338846232306430042107391370347718112937243649172356778164452877643793655099635852149268373168730814599722468264571473505823140965165964304504808823117360434814430841308587041995556741042428241526396126352356095643831764228861396845662186284159256688117890082192136933578546046450040911250863849704921939118267148782530607819446017405298457214949858493155752212849751427566826160901990494823111255105212001563330290245247019749041961840588999791939209616170849520078908851640113743011908571920613847824052636326911262535816689269450672787378610945251951463258205116508125473550212624448792757354805790188259228251340741819119114732225087560644962903171765387919385207151782479880158710248822265228011914878199263962068063360082265983978976692560392074408795764367375853113675560574536941433108345086610898833175105668264014323844488167909238694096207977757294788274293286190566171884683714252974689359440233651353616423343806959874932697054937665351445506858565732305622140519981291842092822498038107685949840988439379977206452761618938505551423079174003195161948729448888122246134603036192241320753143474189624330511544998899912003887159198600702096352421320040753839685195855982689293650800666210990834989869393829734681915998109614026776990955150884867059353731571880710008371060163233386875462924233233211260586536477415940986388923086009209380494214187266153461410292630429181370778008695624162797463513065673075052840762971954163555146351415948969436458585106066331331270150469413813765992238783986089132788989877022574035240093649154036203605730360999460461059566758819279776869361493757828698396958641534654353987498780785269535038493413691650624364302018190382171688074157346790782195935427621767933259910023874313551562402812302361333153140039888046902826725952759811118722548629341758086541139967544673636019130066532987708900284019816966135567647543488683721929148990814486411588162980801247311432792148047986456686283717009262040381421334258267375558817285663473952788801106815769162475174636471729779396006841284972427982565421098402091721126892550273854057093367288508002174357433634828060154302246999726829011520307743521695875504575858855607390978796)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [283159803533713413015265489140248187933,27747505092232913331623535883523102,3387146615933379665296112653346,34564949998992186005116222882616403,1916639787271567757556193727715729146156145,4219223683935332738862500418748,413466503845205009981183166,4219210384569968411594942059727,29045579306868981710263159607203024,29046668694103995566762836107662547,20690524067295101344456241720104160,3545761329430765245983588062440,29046936251167873387168164322448623,256315298033426040512189680,3819386759437653244,3783404701688874467268780037379,36307083919984821998858,30993958420879588387892744974701841,36307372150338692289815,3783414382244602111494958028059,4341982440586482985,30993829664235168836615215971603761,3783442187687594455427417150800,2545504570385942277030763304290,249912470468511781690182614816017585513,3909597323737437546,297431321127621378237994347,36307065698849938249078,283156558348082526630388850061614028190,33649887972278143161760,33649887976676994979233,444922632609780044658873786,37928397549502689613248,2476152119645536937992629065153,36454819997740756211146,4107652328552961484,4431984071101879768,2079967346078542099346685496969588359763423,461841541372670032493647359]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1232496135080561331244219354199843873033346092638979221235160779932952823686262605834714363574474461631751784506868903827909828374747602218534947767738940067734802817041165101979954186518211247178001232003910408650565840869666107206500016632003494785839037181718342203067071650979923148056907751850225202279233266526211832930313234029534706039580452527484679737895576896711423744156127424913250167780468230875694057618522476266326300984798700788721354398784863452382969485495591248068322158706389345493246618003504039399747630892211628617501755689819866489218465048652033103602977600755650038002236991193707945320268829453795459150110090819919415411772970004826871227688453008660024427680918133028889376171093212725445341057204719995854229277197574393226627927325274286670723255997151943459456766423174156320550602029003739927644550939675865750823799646051168191988419929047308986922286025242996378464847380972102812844283999005778712521035141236654705001405365134278861485544422894382141615208187529881667540722093936911785987624680489706308298803200022989709813503120708862839089234697210419457643945538895988755076285436293300428169257358059039466839758016813059360919316761079295863576902436951719911647647175701113090013212571066575037896240302150605734101087975899130219404218594452650255424547688629202788467440896906675257283013950420104161686308237632396632853059237570822300126925053653028477473889583902955515554428741246470121798827370126433877784466197000371628978922519013337073010556969896058227019738506106235262087880063103031784594299096297676027607787726828717318021445291560775262293169032879067812451364471167526516234412887130877016024822337377154755062128453787367624396294130137344241924646168386485442051910442516213668853446403781571285176161824939764604565708443633786265889208236275068572515942358405289002008061082345698634405198880949498515653690027411212610763802368664898158411677236894306654238159584965330765230404402340276978425109545471690209403484548801035112293775069552668335246542988240106079047200323782683990463906330729189476335419560527682629721915476251577237717406810002032223344268900840898801526582514990623612923971735440812727560856011280908042432940360867544073339544644072137291048825312552812674987281143022572421158779318192848381970562311256087450342058047519882654480627521140116140028612986223229744854676725521232609276667996059394049255478950674582378853349650519505184604004260634734887139428171883980552428332106583033262797384014808114704356383244750868844442261277305084947243615263799750204989855653094133687974770545198388643222504731626819747834934324255647070598433337391546836780849746074670725114663169229440360407817571795383391153771856340811176916865403598339784052199325120942510038667019852059743352476666180)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30994067380156260210358124410770949,297430435683905840179516934,3783577605974466118445655889464,4219361501478660643198792865375,253913055326264185965124422275185743498,543186126313100,253913055326121532570727832862581298841,2738379903229204122,29371464704719395927725691543721644,3545751653300508791590522918579,3819386768028636854,259950340192061296191772343,29047837504159243016776896141367028,3873361789540669175,272040927166411198479243014,1949355411886157376587629942694947923466059,170161873954818710859507398701225842511,2047376677820668305641045870480256689510240,742392420707865902115593849662705724251149984121788264,3026685046708541289,2387030107485604628278695204716,122046761267892570932354989745632775737427893720956,29045579300823467150449076143953789,3545602942732975950733078894463,3545768585642284520659148347274,283159803533761769900476198708606932965,1035732607258122330624224593551551751195342084835645439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 311062616044156917102691892794529066809455135963001481097600793633107678434158647068004998173479401253886640121577940334140331619026992827271704656247296647523413460244308073417658266073245284182424195728820654889427304235864006940794706491696325215986178692744856872219157782959869446562036734474834819806828992482161759702394517668303163121782151246618092429257337799221836692890562092772834760854042253508341538343351833833957453960136494882121559719776390674980733743551449725937677683870954663958437484813713479843965588283383618998069766940977851819564705393178640637602715827929257750402848328706254035756897453606511085856409544447790121162388768049121519185588470995967572620139692828914157202635931963136942988194542564455177777419996935944839347170436368738660955328479938453360098870597335968289497276658179351487725064687535188568235580943037109952362645433733920834658946610208707874291628085800629597328289243220414756989120990326262260682549164391265487838680173063843843869926195078819902401989361753011252864438651907825244924248168776823760203005940654398929466868882749598297397084546486996176719277399936988680012716513209219877404789762906063547039114280455367705691145569891740013041846124376386500324338523980787879889308230207336547304969467435491259599853368691241696487113021825648291788121602468437331126858948460750882301110743796602456501473145777535084441391940191799964403263435360748844066318736163237164231983509613565751552428008758180079026596555366397878342047088573523150703103033465390157360295714971308194273112921668872027884184284346285952678975260971441091693010172370039760314360008696107388128437921785166983667608578209950762436916863569835024554522671110898280609373173945661154551464702553843006666180073630151595064712068953088739797726736877835098354921289514194771697205659622390159790751160870278013526439496022831636418152524584923145213356541619810825892346853754962967937066404249404467564627488690214088500774055760200543049481015726075370463347089835525502671937808124885892010639920922201478742622643071464901548136234095131696951576799138588206910393315754239647017798829711617040553926338341522883432326234569775334984430134038584926727307100997104251411736771950296978654265001335985907356850361087882867847660986294486995940381894185723305743724966398667423915776817846537559788688237364594025161553718386886341810332262861903526108903973975974789403251980518109439181962307699231663414858944020098618810397217402255007570522314823675510571637631040827445773198825504735386678088458210866746188966557281992170913284572622822677594936614909801028374747802984663304233503689898147310168938246538253948373455798477820047176959374260019417442870714948729289778463311433983586162896992686889110633560168318)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3426951730051672039255781906441,27748644013998002375240720600242212,227318758992334146198808573122332825649,19001628875219690921998858031322888051716560970,309522645683378490714069067,413470045620067165436319821,2319534774807091177001813724526719732062313,4341982436559919212,2319614536843270293092802087517489384396936,2991172657556837972732939573408,37633682033887359047856,19960248367119130367852582339385526,37783526042583935785172,20203666937310206272443706560977128,413467832172910107242961129,27748871940054778054925065334790386,50474777848140199598324,301058097739669773256726777,20771653708128887128181934636964096,3387313469244967762573305026846,3387313470130501849205169166645,365123787337478440741738812,3585487850972715408204091398509,8337703711824903476903375736786028299717581805704285690240,3387117599499919441774668192129,3387187718082918857590791969154,3387146614605033941403101763973,20447016246937021062462282889304454,240618016109009827773751926618206738843,1275223770039864184847224222432690997387866660050082285,231611788816924589853836155804872151456730558817396071127281095091832662759935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1574717966265391812184206755810363155819730490528047714456224776080698002509366266634890221476302769846588385294256183638354209033076936854081367610502592058006787513046727049936903452533840226202665544554860177768912546194258801223423737953759206697393577211973590645820788036750096982791841508654162314712831669042264533415944677455130929774056110520370377701345744119553106501818330725621801072233763787923251710319188867110855369541460349832533159329781140925529313433974602289805343190827540099278866815925662511305581305526833327488384479345502962941792406443351053729377756417439406870272113742304497150554242573870991252100782845199922556753536718431042841278557076066953314685474375670927995391370610579977133599207179933969674735353331435995004221553736794091587611803002165134715733743596522706813552895015942713413325980086102321019249411163540812426956430324901141566668114942965849334126742227862316317802872351647657388571034512531425984188782129716873826392505074302965087023922293978285325917073621049422868528309972275201585603709771705355943810795104482618870223983972494024349691563225833133202743622214732081985483928190942637690824577377857247961681600250002971201327508981657991273855511518603154218448998150199222631859007086539130255002618631380791831324947457760177633647282350623169761830473677802578669471323200452630813995936705625441653783889485663737071038492689717452070195447897332856769812018987973143730790962783607834335681958004280508014081427449207135158901716262077942961726090301340142391713895503567618652140142927819401785105354418619448190411880769536715268701719906381040117869072879813709352328344025921976356300515779527054252295634575084854272229651261244765229208395100540107892685106945158225857577765228073809756134098927591097784651419552864574177321109987564500781240908540447537646635512624029205356773574021783511932465733810032003375016421131231788704709007526735953249620530323040147848517447660662962244795502633264043808793778623303732717476312024440364122845840173677795234742107834907819611116361286028971760500892049298947502759737179874239865491227133821032892019888610713350994006765057431866814043279253123627111160988798349390717015481790594542825863864887394014664630868311590347480258512713138397422871318656157564625374227707080782553363085442665694818600927267737198935090533565943322015033607151980799026387763899629610077279591324827871156838662559889816517300311933637011076092405519811574880087487053046315647763252861686505731597014564669645411426931291992735894109954952479574007581781870225635748214911343361199302346606782159477344469315536016072399462497773901873088713515573038886902920510313186429794542620232131794339817127222459252159344768848493066095577004037534090798764639503302711180162342064604596281213)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2319618524852310992804892635966148479064656,2535602259293041131964632177248,237959560117439996027962326896154548856,227318758932928740350206640112652229256,283159803593117609791807171115605072550,1023752676954095042022901080612447917379795992591440562,124969809274727826264635982817105321008983202044606,154207973503794774086768453831868783303,30993750436059667884268355164281549,9367636498449578975083942114072408081395464647632353991380,2319618511626367420154211062060659574512356,155666963539018968768435169003308886203072897587959,20771653705709708026081644263021306,432832192380894143848848129,34562256037133444213933948009224977,26612987502290521352875533198957337,26611551488218172852912762692770586,515055235116921577407814466,1949355413833278603266100240810996220599151,3545761310391959856294810393465,18823527807296902135986355555394429906477390736,2258240817937717703992761523092,241809959085481563311446933,170161386879854807168638966252072737692,130818313561959511576710268597023236221587696655273,15879829441090860029991845297471636796122864571,8730076449275182047040653251314862980657390108323765066691,130084351337956898913492089724862120853981144325081,71515314992921553726041648564685493667706326629281597428472815,183036565487774157364431785709976733449079909178402202976522321030853571994406421348523007]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 27084764446055453988093632212439643854650031370673665106403273047318303350788202846729883922263772144311910163435371447733551219173430199010107366959540655451225183133798244790367439632395616960286021005589096431490456843630135228740265597834590523540756621729884041585221660610472306322100861641393715242453054488240896930921499747912455855841992542048583772067941053196409937277265038488404113929464028960307356168162511847563244537202465150962844824125478190449311496009066541796419001889006792759222461975925642301620239510910455398580558007797225795436691901423188487006706345748720920914834198933527330392784978809487269497610719434731505765858221494516540398278181759081484012879573257754105811824927756157053668158438735899757500543275216408070147604414357497937786043586862146471837778780932730426254497513063474548804956270523780028151267813425393896469419052622882470605135322207276467814176729201374113427477981361598796476409000471033511497659521910950117402757597634174935411346997600170205504985190992462453840271903727884628600683654078380474582305594394805957104529097048994892515141585342354853816946372947382503368589100775970901335731937520863065566167710937835702147176511102727431849176520148351592957978621268123383246415323267773275516781133433046152755896225390943681936455731023931782792461586187230915466860816248978683860591275383755858727580279394182218457048977758279237365401427970650726063074810142086381621904474807686987482659277193996736702357714244457787370316688587115002297513948348346397582567696443060881903429445035135279797658060641277236579085148056387369116385556128478041127756874760694956862516796231002867467936658526122788157833982807344395818970471981770576327433594221941915746789630200672271283987302031654443165863441395135132141778150215276884067609755445614671212430386031252240983773759374766658167350365805334881925444407718669927712390028999367000041578532880269231930462077857715151322064430050948009407791383325039278890785723545539549911689761642236693036689275950955356620734121188848847236009089564759243968927289070759625683797925077313545256563635930486349418498810834675439723799337977785917294832941627815234480515528461055484790902306181182888505133598816738637172789513462005506343038363625050159646956135578539894932534925083342374221253837099165304280507515187530733824890686517853303514190376819757711832236289981551956870110076398245743177716317786627447114085327567045567049450924631296022136304130170811322546324683795776353402400670971748986917770917749979857596519583710210897510189044434535771963650613148775718633368125455764431736731072877185378487923706707579399723723624500922501830119246024026226376893561846845229199829489568801374452328484506651543135782845192064828995936125)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [34889963928161373219524677685484724,256315298015407240734973109,217629671805757906921594038,1873084308919725137155333652641699212827865,2436527157022686272829116292324,3837508939078311141,20122458125140060321739421760265449,4215617770109443314,353021097515449992912084213,432812859022166797050911991,4612246832446938363,4197858482991668476,4179595095272496592415257500989,4341982475213610302,27748644000698489779555535394774336,432812859076212192945839436,701069717356885026391627392695793492383718032458395887599532416493,2319614536843270293092801943364917913198074,8386833351733679454558382905246255307027545680633215098367]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 101802201205923573838002356435454607642725709655397340488035888184678629563861216640208860210639183695637558699800495485807672563990136213241269353210720221504782681579518550209615805539792072480109682448621790738127181030579290413925352112929725485739817579776884088993571061368808241747166570372622038441192999094961258153383917664899226898938841034843058132939444963326543934678646866997871889544338215932035342611732104948683324055103655740780216283358847262779399614642605550249375258332553572792060434011363707032204649697127068885853269743955800649234818598641947079040653730540553089801556407182720640704397964351243919265518597817256769712276416919698567208757648178376261942306932520376265237049977600718600675757812603944544306736051690071290201937155483367805203707613387125001357245455055945014196990705777423450253357012491025157436292786137155666285136095304935250877248161684622295483837242477634159839114616988634879704742420502176063227365410798977812769415241882200184864819151746872824708371534455339292467916988558457278384736429478767552728051645591597004387820729083732581912648082590212948042419529183238977404972200869179892570328812350499783224525230817036327081394360844322936339163670939090016320559733595653234251700287352767309237203752200787073510815288357756923867439542671546210109196097922306422476133007843471479931599133072613266262277849979317078267722006157473553286952318417978239944250751438301795580234084962803799604738102158388940863260622516026500649977120679533932941333286632302768587398913690512816890319551829163919917155479326546572819750167498822918921312844948076864412059322657674460181730683974311262305782492346948653678882081727938277101601007111081883837029190804740659807841646647966726180125903212327888425197396657036246203961545486935731175326965789823587318608619641443565061921381479427462493218373382615463024179820911980102904253738432165589705197755961556134608275869568890675852777263750211471927896231536378969751830306407021720715022827330075805284581689012367551314869597761628401291991677610066696470285296411935882200886261645628404178699902906206441070719549006792479892796676497833183182995686727639639720111184085819731618146126881935331924482292316578758807155279571951504774173890688898136130882477662178272238686715809933668079910224763074285333849491029232382646091103503131993563912116399988415233318082531351245798457497909634382981856085413390377308963793570239989243945812035435431627437650777845037973612534078063383974666748970663925240294707121110435294080475603916301122223444878825153053903721577196573492192649741112273126968392249064813597664070613590709101567374936470648037078944735921049493684791015650058696974391050047905870039895720274591485472746423841390410012045404747752005150283362171433560704760)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2341425844219887510524786296681877668634191,37783525835875749764702,237952582958629191580588844589402824288,1275221577609100228226680800300480944080878348884254308,2319645110547516741136241956782435328040582,3426771576194632727051549089415,1071676047775770884900623418588430943275493816160820887,71918962142241711568186376433720083387241516838444045817683608,34565009563991446804633602570821283,30995067645382803609683550849474234,68174284824251,103358656913084,103362415009469,349683625467582,384867997556415,384871755652800,72575552954049,63778922864322,63778922602179,72575552757444,72575552495301,63777311989446,204516948090567,204516947828424,354084893597385,345288263507658,345288263245515,354084893400780,354084893138637,486027362737870,345286652632783,486026288733904,486026288471761,98967590444754,98967589658323,107764220337876,107764219551445,98965979045590,239705615670999,239705614884568,389273561177817,380476930301658,521214956510939,389273560981212,389273560194781,521216030318302,380475319688927,521214956314336,521214955527905,402469848456930,402469310537443,125358553865956,125358553341669,116558165352166,398071264616167,398071264091880,406867894509289,406867893985002,398067505995499,538809289842412,538809289318125,138554304208622,138554303684335,129753915694832,420063644851953,420063644327666,411263256338163,191334621355764,226518993444597,226522751540982,472843961999095,508028334087928,442057097453305,472843424997114,508032092184315,472843423031036,200131788250877,235316160339710,235319918436095,481641128894208,516825500983041,516829259079426,191337842974467,200133935996676,200134472867589,472847183617798,481643276640007,468448598138632,481643813510921,472846646222602,226526510554891,235323140448012,508035851198221,516831944220430,516832481091343,508035312230160,237952014833128081023195582734624104212,3819318589717258005,283159803533632414687789232504770436886,4197796883228532504,237948119471569671467905612413959184157,155668748252002918979276027315158456021500153798469,137397123104862960516197897216182308556286850277198,3723878398533908730527936585551,4053716910395891536,33208048929976234581841,19001498186849127921530096404485563267584597856,310730242706691533187096434,37635249493291911290740,37781400101662962786180,285818584499468958146280422544138543094,283159803533713413015265286825813712888,70713611312845395654340145665123848965701295368129772660695039]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 396196012267178409596657608252674857744403380345595352523966720471281798464959627194831388434474311611661103109194498632065386113347836856262544298672195641575742927237596481052544873894335102431367155605628063266482914270519931628441696961218000690129415885430213395933345933097709179531332817239757699881007985946903419272079851373476704554527998678244686124242102305938984972242944753761615581968207780443909518547549388659782468585388907331287083981039301618281349074446373584417215372437179104357837147769149212050957828092810088478155734527985509600371300164593068508869703038141305343897040863451355136504200058010692261373587891045806002239791798889240602178992519773918111738604254816260259383191789734533571210825174997231227832959276158669619047663366870469615409057160079229412366220539144264725683214857034733459451357439712667153379670726166807416198710076938340599700296813373385210351539196514392183597093989672880376513163477569856542816183629211895114581104594951366142220048162448764526311771135641211743599689281963540678984374549208406944919380488167272045083103935536727509350903361662695458659393877899674720244648053399979748036746032948222523125672541925492299814844575475011943559694733390511778355542867112499856964727474866066574107950023102230635677240000813681243213408254868204615977540954591832787857732471409584579965909460115689438785132285283368528963759158636290201441955127211957343076205329255837012708139767050284657392613656755888522462526206428142698456843346730116304401762058880566978497162175005159771552035434912154071213289492828631481824706233998454545041757886227227619840214719941135146977592082119996172019564615943756201697811480815763371639877049101371221843440997911803012120436560398910793400449339840095962799186466658640967532154699367116113480935283287895826514095788486131684093525688512909252880642411945904187520991036594105390659416127731624701376820818393244037182733241609009784209884243701884492091349619747535695217163967698804592733435628122082576426389751991809158693072320276230476719661686832317387056833741037723083508464221893750941664907101418602788693124471958060314488581737299694358726090511930046403897492504121265509369281337975753795833156672043885594820890776793979947922612048254102812672953847748251317568008886860350462544853956058669479307451182454878101533136571422340346035917229402231438535475095578019161621201243271823574937243283550243535938644187327596716319080607106400311011366483026109826670732052572769706133877448267293961772553745918008795311049694761799543191679359988098274449053015155472527539344727593101568557037761547695415210198550610820795823640823059176780267819198374134623195252129616202241077942869155976286352652246031309373554753092444303422751341450922226081309965490961186859865065895792289248499188558568285785657462543085995677001161752203126807006935773692132182857189341172461555347985849117908164220368417670546996715265671745813405098925553442758671471627163655410849670363013206496130825809620750730522898316440241644389254879905977165595032221427553211904605318343236748201793125527875327468827159594191578020)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [155666695875642043302742670798909032880040217714737,25151386377148496864262984116674610,308312834077724145003831357,547622560079934,3545873761894001303667904094285,1071674586273970197850678684191298485967936789285216348,4259028799823954033772277833852,25151356648453666738968736727507069,3070400820073408397461642485904,1949355413833278603266102240686323006709924,130819027354601212460991917886714231792900780630182,2387030109551766098334315225261,221999331653596882535899560543594520767,283159803216747570073868391830275170608,62872953505483591000374,34564950121093843774322050348065094,29046401315982537740842286386487626,309522645683396082897756491,4219332487110821253245704053111,52835961124759393771898,3585383876416126629207369261441,2297756703324161041830505363365562562060685,218011647547330978536412175463204823443,2319602565515748343711972799125668118634929,3545761311277421658803172778420,4630248003527221688,26613066905766171269430141512851931,4179596303310872686555043701232,2287988852481435370007933002237,37930991895586268488191]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1168985324609912027401668574221541011393652138520487651425269709629588763417267221793534304450204227109146659350150617579490271740827439047278975990366768552115383419227072205732551551048838447351020196500033828742000529633705795645296580400713910609753075294417155414465839842655537751055205112498807786386846852742258464631481884223611077690369186973983538590555043397179406535920317425197332663355282911871990148218214755139898485769497928099613913676612587575541896270827405511428301979438847819257006216158508111326080724838324036789381288438333458403132428300193867881258538149303880569741959881386131099123352260688171847077826831100651315530757023781393436758306099432699691618833252236392302738192776521088031949861374226355765712666558784917317991953701805765240958958194138604160743986123367382116037746926485561322373195684144803452533163392282564492391222975008745862242265264724019761671792376871266207134708065399182578025450370094875899029365046250933044803308586699021672416667095321313844339362934107357929523688847450831676751646485725294162328514974478664738870744313104720279060599013721491795473675285006125049046384228605847898677627249217157487612278759481434193582193907999231490337870440901660873836777529760121916639656537916785744737717556675304121266694890477890303754192118986401061036823823626443103524145204548607999362544247148883064226559249057840174031334729141849325646902458863097193279967139021332196698577941257204528186259552550941977593182189462567427451667363595722396549315835451112178489379989014710391594478781869033169227182684389001907420701215477616972060255435411713447751572021419588669832365879953548469078240894458936769339849737271465106638837682745771957039978339314581383984615926200807593337460767586010058404590878696039371021983197169440460669152010427857816152433041407965124141187748593384024049941360495351975400326526824468036457747272561507537535008472155893180494080050841873493660177990315641237392753917693709079749290312158377098352953774572885664888173385650536183140906467757391711672117254441236512435270372415397844318776872794824010457018224416106235673993737421940337859661092062903509523970572174271133820725428780457577767778281053368333176375343911867170917565759047310663736290693769076930785316685774893542888390939346244581492404747304542680120805607534677530487840382510013178100997080709586767653998817636529494163509906272895297622523848525909199260712781435677702605601779359868414371887681416088145660190875446894010800807335345928098126485103680806745226372456221315649284452777975679897620511315630345636021795986391290521797454885642856016358127340808018477227231932860431791535672162894719975737177792729538807114782396591316000604377680422055272504433257198850808540292071852)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3644806206341876476106888749584,27747505066845028379806764226290295,63464474675380554572577,105504219938,34565405588732086161562688199861033,34889963928156946000876622675452819,237959558750578877307443045896886494102,34565405704789112436520878454580135,3170659493001536424,137397568656976928561962444476576407812475372938188,280497614400165707546982751545232270325,3644785636744314784339470066678,605617593285513289486929737658324550621127059072463584557984424959]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 480061124521905680256130821966923118274766021076786200475645142783177066479540098918630875643426445017429279704947584765978876030202063557399363655093806656015394148494186552722044271322395671544592732761400586750731463054165524691029455706940405442293599183670444130061638213586769081280044220207462187748656973772126858817879587482770884564766890516174948204585957322116165970440611415007615659105147723212003311279425016928665879132634363011349685329682913025181882708896420560114072436099869674613217279280236492986080669814573726413802916384247238515451983947992262934442716455320240218727421822367534220016350719069696967852771706825581407952759294112459224494578240634260791203684354732479962641923248124519414869463370524134585984774127385967058239952266501824935027138838549989153104334512002024284535186086357871068083175929510284003081486770248374660874193342958038478265049151386433733567705196486882125066330020028973506849521996468692410655257417940593774281827258425165627271480538526147670042959880448050101073194210584469630171453867494604340901554115273996330102900797905476360592720412556600821639563660429384441034377915697289375797700112602654545303608502740926438197082345612613000476460878168250495994028472183996104710495375043775197184279149397663651272588505012170645762301708768667063152341587778546013313131848402376289914352561429150486119161150795286420607793663774113229704390607526445673953653741628403200405035928127262046552430304844367269381638564313971592655352723715712424150444612823616089881364070019434103986787397438335645828605906447684164127562564042470394768814616528645387655775590357314319926496950983467661244928443187444076392209550542032670079309184330975447369168034311662274885238575845663472427888205670391310681722066939158013942015906580643690216485286586000856385161094739630350893001173487191041576924706551405196305638099982119236135320271562867741977737008723752995976755407217648651000026523331343850201832633680540256751959890459034753640977539059837122256750556550084001606509585469760238318194524668051504946553013487943350028107864621345857948755226602312429502137264710982045502200606661286471771206836729659724043812089845435047530911750953976782888682079430140190362102528178481466227304501277787779461334056201800293489361541365731071249353875991607831215451522882707850360249360238042753333494502756116678575926836541003809454654028997542198396662891423605146308046938234016551487141152808735612096933474775654970456539166158755079340565979650122049905020568288379524469043353672485584421300327062203584749187952590545075450628617895010987809844268452896469740729682782873171182935165953536847925632074271426689630060189939964777942897500252550279756571661572391356953695751821)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3426765531565534653905675658260,3426890069669026760994796938266,519900976540996778941719943,283154610048349022968498768663673054604,519900976540996819475506584,302266581756288517380842905,155668748252072040701028661644177702024230531769823,4259028799823845947372630975998,30508131318657872357628145075267071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 143689992687396942364595454458721298875640075397935101275643901097672047938374183390735958797051811612177995638604902235608355799440052059392745426573287528450411342765650888402883550031038259051761280994057858123150869428166443138622729134236871136671007009076473242983031398982242415089204054152250720467316364519076491691634803506615237465325609172537628482860460432890187303489062051867261128503905028605538697274912544982142299040265673519988034615995360781636689717868872056398361125736187091288267898963999569710039416563821304412120213346956566598712289371867994443882685183769190969957124000590188328324831141589381944584906036704564334735110203865460693329394560670027899325307862874310450861050734133999854591589352094597461872266985567468242278654363809439295339000499686165731411240019200024423977276798171443479649720997488763647976166230587604990919856658635129135082250833245192281618479108238670005733471490270804818608003721346404953205156660414645669083823529091417695302701564634431778215138950993845030139966198210215777184217669180765914139394288435689837919240373445081189278045984618313123340845668628562321775356762622703793061300245514922507953210485966853982567878112517453227766228525726166326398283480225660477811106125698598488349501911492337299674273331363506973540688639701330042485142312746086755445737827372729036539340034793216247134975477320986014887321251616313729152331460513397982574778011755044750274589803543954920538149194951007452927964894501309580776026230993317837193203923464929966656399503737868749228931871976106995341893769143181440686050422479231172331283290782706313564304685080524796514135098297322349154334809026483537393819781966074381449940284756098732299901602370419756680389799946307601668843354802666896857143497748623328791076564938021515936056324846141326589777443380599718097713260792981074951216634283365347136327147269115678211781174897808014313965265831002894291391350128762843033866584542036652554208521704766881648022945198502751481912452848253875701019160722658617432238308401314694531284098145302180501603648925979677144024597285213709329928480931643268434079868354023194137783749185564835012145771948790193961585597700673548856722188403080116712697817601370994517423368056204540385485155046620194198163009103356411024646820494687197001416583127018406166089681065753526546072061720827362723596810164522381361151807753434056728490535419891116456782025932259240794222844328834218056877063238229718932027001894524102019215314754147443487384946979228633224715769242094099413913833572224714053135724537070960876085515277743980247438147904629864016088965084400768219142130112311436572971097988347716096499444560917877678801597566618275852934861999656697576032184)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [63464474675414645876256,170826406842879796293745368316207703587,4630175438444209764,3426765531565516626313026643557,106040829548,146896327061164568514500655124624778870,62871133978665829050177,418321541707644868284360525,62871133978636298528651,301058541308323032106542988,2466271568035193687977556617106,1399409924694473345780312340000035537463219,34241048552939268089781,432833374522071991985088443,2139411874120737879908752205762,20771653691197875121538542181590990,19002184216707201021094847329751881437163071487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 32734269706393270336141713425458751959570594380769848902474055448804710112256906307367746818732495393101530539990640504393687566701212015479217662145316112288627986797596958001363139919328579095323553197083529924670762752634928727388977291303686529738834887650029439962883574161328613591053169312570553818947999250484061297857041989588706756698579030898643444643629546940999174392365559906893431982771958106315385100571170846864627461593384578500049347403470294614417832790009990979429121473207454938499891684073426611737122429061482662717416485811448894645121841216190527892016420268085861333995932124368442893537872390519493600053703866724838748160797816046040023975993876588870299892019452606615936232550217091412167364204527166951075697754416994096318049494980063966917209025951856399969856133581504985443285417258971900997322360026335728075413737868221919208705945211445114267015981347043422818656395268001036282445946527060343663966828633766730023284765788260449590576105490630652471427918884724267934443671218674774717394088216481829155780726675726742947532686108107112232559244161992293265941935198683144281284273712661662965830690371748253034832724062218377329401018999086406986368345500138881466323000024156323254507009559798259472736113714241598078791118329059470239304351499063265286742245671054818349561356422161502209330667670788528200105622430093513538466439867654972791017948327429184050762223134032422057658048134330474681809829456461036532868965923526313822700369850665574244659454189571188625260333824946030513514894984257968523075548958285197816166890585883331271356141809677177273148228553075868950862881691568642715744623784188716777635102968328274713299770143901526869209258634207189971961305392445235938544709633209425579659909843097499745338169714923335449460134035239728794780090146271626003248339948474002530968649291700332503075063625378615049620776441735598744368879786336106079305472147604833361349894465529067599429662195230687491298828275842033979238791630944807053027248673998584780892743312452950569748680123443326197884717050533285500862616647086811155052066170196325111778385826103460440222343945195676010408158545100971518466845001368266583138907793363331088553066579371505942160713617392002193771649279364739639345971905019698340699344961761004818561702128972784445062250286059146035328687609631047772732318531643289004391208753314687817156030620170780611402266953515574691242421455964916163951098752577490761894791973508133458739823168999380194145379051439750943955430218065924478842616752847801209984836419504706711810579311070926369640941434177447606811240878324182089476251646425155790741346449546665281926745122507109378057339696091804796165741181368032818830396490002111888233059867517419200159899314722234532629765816977277)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4219332487110821266442260097039,37783327851210686638107,297431321127621378238097436,62874106543536161990947,27748485644716813630629720649607471,515040182537728659434023266,3909566521305344355,30507289548458513492896221381732718,3314915422323386735,2545511824531173769771818101117,4219354262828676138203908188628,310731423892980929686940124,8876983506437430918143724006413169638201355630445895854569,618761342666249562411792044760627349159935596036477639976513448447]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 648942513619580613566946660689194727819296409776666213372920668984736436532003037594127600976072396167415984941433867289321597116136402014773675488828790847368606813791123948885920490751213652616562635058950672776862956890041120087763548358581875563361131386011179980162100429703317077839972030425257704753416037830244423705480398372149100634820608493609069574573597709146324326710182109785055384722891482471353908856601027297389325867073630786874996260503050436089652654146921919331285080370612484771396939602152903048190423470230890877726768299705963633308291217541684377751154522037049198245707856869969210679541384898777786932892364388250888969301424677573185149897599594368181632503264516381039735877869131938618432037947780251909742074813459284871587491497130240452111315887125988671328101757569936601166056845305955551429912959814650881996775910192363245733190726191996620922552252898337015039666843175377593760135327141976268470866399737470177177410849639339802327577453737864138695420145377679563014610006917633305316611854744022317601174631634395242777569383704282024908669411818007469829369933223676880909212177198660198079704323119606311587296728810408554989953999945074927835064058412508400000982375433550362305067693592357943642642436096802711473032650386536209904282075532697774953599441511997590656898661115240695374979790052203707853570241205528422504772776423107938553933564984382779620395099525110133219925999284429461891389658983308332840410025807570005567091349959294242344975353319609351816750456289672915168283850288863790153460983099583403968236044142452172289651212950714176205533830852459626528131784764406751100999359129083508566688911271511622221875204014479921201365782674520216016179209319427231446187246792664334175410668256869435365151599686692754437319861536061522924065468211198031043350140797102517307021292582761678270051769398043238511820604557084926337018445553639484982983764357611465471239259964394797987392017715038032484727654643863841850374561859371437500174282450353915810817723311430787229560853604772845777484275615680296641078881892725219823866124323966622282875778431163102914460438524337740427271635169585711419051537066381584571855267652127624981422483853326554881279535408609470960546485257339048712624013048408498680891803849090610099777478434065563955072784616144985309451931077539339475392631737579510520605300287211638999302561895437656950368233512372936101167553010374314069209084837159588490017467247186034124394311674846900534916207781928409513476962590176400685215485809997843316522343817305233850044654777966746737934084087331157819083137679342530607421286234896945193278074266923923438090852243547734930178296768824615172063108770606058984197018418155821121808065420858928299490413821)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3387260262191925419701377411710,425579819604384251300326024,233964980100912857535559434699464288913,297429844829407202635983511,297429844829543546374892194,309521317175450220971207342,63464474675414649056099,4219354246595523338940724849581,36307372185549641296815,3387305003221933211249887456180,19002097105085883466743604037431977553011452887,37770777850670427171575079907421044402094009804869406882140417845661576163,19960248368332926758498999389596648,10750157117879667195870765882308361690883599350,168829806154250709509782867364028328959]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1043204931038299732136943136402855309082735238344351927889193230287401385132768562793859513658570478299413759098331345239064904850229326379762421251849932907360856096200613036599112230425054039244241976646524161105877207830844367667338607603843841592068832293861375796123713456844726405714749770674306069493945016354619999755896194100885711451815424910046058149057090069172446193957680333936796564136406697932420299976268724773290477621219487159731560945876843575075106081270315878355401540946546257836674093495822966916277902034404376247575045418803161677695413182756575792234939191414414193489370526568335559935818262840297924168769989983572829385297316834846188180865820878675095278617413122729472156222724367467152906522222457129477715293136406795915079675590827264989857397260460842214182935321786294082326415573463948209340545840914458565221097841294502670934990128746044722828112020751460376110348839073293584969541339849092212821889588419496122525166803729960550924492303200926722772052648790957523279354317875003304591742357238786380045989635676354580680102060568349593840631249279736668292687180939679509317359757846552384459758979444056644618159494919410631411153661753447930635526537638551141526729587956483765518896978996547715613534822836948330636742520657673515834454478066999824230083200361515704046730750326345461941235404130119958981016420974274676229895475190395420096418583293847355936618758863987421140506745861051511838547243585028196830234243515167614440778343734331751169495448045254357256890034222730956897030971689884807809136833155006963526255209514728030592498723106278351167918711295322841035258829457488611266795577992715242270681058434192226041992160600335966314983086291085767019330321106821336094929813171529943238373683025712385923419126102069541928974181355223170593538810617382088784766317784536013190829662818733660591134545797451244671250921960139869663430874859631324171020552126486077864867681283459113752298287320016594665128916911417354503681019620039300783724771921846740845212231920210671793303959804479606881172599118399836760128306398349146856844807066983850124140120266537006725851178909340922097215829124055572262680087540001251207473469253930550857619811934908518312558032373464063106974378748885079752029855107344423923592809154873997950840327407082538058347512224436439074072378053742976623989497726604693785687357965458602284816490791436979255153385031673468460335914887979961600803892306506130976038860828617905342530248694799104911509080540767007850588081010696266728465035980969759221410293536783734190146322811826019798255448467607148801682257958752222867313460592167583310948913771437125468415021616055844560641457353268918064856900585137731543190877276330327272631017108487363736604539868)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4219210384570563150658611227690,413489380276114893949938733,170161387176988224695444980241721437233,1017786097902484855091840757315964812785855002977807424,7747128256276212927,283156557070493333955758405414431730912,34563741758632332487645694308691187,27748485644715189722607904278424831,15969195756749187788444736401796458735713627396,7747128256271986158,63464474675380558278139,19960218657771983098508938563595775]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9608434239706785307377760374417348201587725487975419967866104939031414198281570758044368728474241027557199920085690079714153241173819426737548622533572257326645645940305496010989898793781228077001092634860038763585153639123698093519038049644131486510806046591846610142514497584595953685807822591493743763428012705752479843310688050086146404885652030947820576502751548968814233134011016978359357365296382671748219440289604174072201861635426153988481853413244357948009184139375478274021839658887208829923537348826880059601918192807359739049118692286896372682720971280647270613210162669752014680366364920357677237254488125272343904112279342712667068264659663791059474019786344456012364255587171191200341353245953936896990849806199719693556111681805899650898766848747776284066257915821122510629292218225900874051379621354350568350741574356891413804108520493427694368614517817757816716201372841725757063016940679693235334867503064729885080557806641439689462308763522144529405689777639862485240695862345545941877953161251654490716361415043717538424359944061158032832618627506919241988632422861682486571532528346976440417858322240510728917774885244049950690208733240185125784079623828316880922659247935462256554413815153464390301268834128138483430596985777469992837029512084710992696926608093369204719609487138052979705078279358788408930838054407154467576439465151577172683426089115518479373685679911505849647490606513679890562253764826219378128901777045740898276544275545642929294251401768753357537827735876035009419415333992080081544353541367278100548772387065038684791745312474066506726075170139982792111332749170358718850805646128129406651572313901331139499322349367173111701601446278581579706593291808376452535200954576063076080835429071331153017421819863799583246619816021015138655198932670128210734521964346936346839737648491594080138967472150013282239535517723496153659259025207651337224184845478949360345848568445173757087559902717828890925036373185252723676970905259303616343090703215375422971490037300790814324661841738188961008595139050113183389153100359600078912628333081345752532923521156036154374646995242394929381369330750471317954248315412112667219145746509256240978499987545295346752964173456570862086656641216669202349234151269910061024859446844153919332161806941811882826193932130902611247216665009133108478328568670227567230954890507171271707351253799075371333541949144021493094507944600210765131072323373631525210644063055166715480470393470411678532043162176671009017629219216528386151005016664102597880380855145607798139643688385640738442923514893208256909863742848672075771261242208814262090925976313221874082545522457076460851546074671009703536746074332376760805366239552953803091956889609339155082759726578424500970695145037181)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4259028799820981374305558048524,309522645611320860434083600,1862225845909233012059700857809025463201559,2846466286233038616,227318677486323269448296981577102208802,19001623424719726219140603676822490867245985598,37635789718512968445761,3422856675698126658,560818310426435,37635231219377247006535,10446252951781052942741852420183791876631116168278500454264,155668748284728511505244798034869494691788292304810,285818584499269463247320947724768751615]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1944707112645154150005783378529127980122825945968370818901870963740727058229230436222853503841618289160534717787328117685905662115488713501319981508515449747712618011361116147743500075151748325298181750099189599328004494566194751362359254232227315640487749726888863249086563562564240499301315375158238371754131568341661085263239721274329635202095792617862407545937940789983231639917732561405231742655890542920369653501269898210632862135016567361571308938839217487053910352828600929802554261963771060074505546449267952442579611865429467625898405441034523124952059824993756502578504167742029956733396425275057835356292881900788596788762136509138152588580781476698585146033614232590875453978187549548713006898867401330846159175131510651876465300369318838145734506232433213719084028524285026426493417767478753343961144058188654292998232597233163999616493888305899724589693118082247610961645401587992741027090251062094404336039113019038369913726126334200058347677950316194696432683488932525703023956758534143153480584977844678626778118551995435248913981688453923965689496633117385455981049027777508861195896794428582661255241308244487304947456091183723557681941206764851503088984201313893131205647988728239455139809401255746746345939023010698944329766508766614809042223162226088597169301845920270594401135384620105657161598472661563171948773537473788354247800043355070866178379653047442464962150651759689365908628487438905257840266103132128482284423300304381284664347307638487991762846559972376675595297738386518010192977228130344664149350624479488066129400883915365983226573847195542686269751637852532219522501201236593812466434380150429650251762458585027675776972396163526018599584378507851357255548310592652068125746913217451228239479188339679910666608901286401742007603008112454958708210363323097038761906041052152528204676275873053908873757629785159211493467772532671923935232227338459518393135461822391941677916620618503497625480698860641313399150696051069844093547176631344587491005172632409120337206889869683503723125846136639693742429910876527994579679546875633110109625484133547483922509959797418606374696055477484588291553117318743814054090257268960574664190950854122277142866586481743283438758364156823250066718735121995365571894782384711349638898187664279875301575046025545845485357161972765472429973043876201681348568346042107992263829803205917422562642821804356850490140222391527806149404023848939938179111357036430874116384795588456086668694923870978351212006907847426141373585264910998137048270902840422566775918289339725544045499433555896114173117505790714082738747762634692584910502112951509060367712898278258938169427688997783134052051230921833766975240338767912315621921586601687328506402569328543950291666079101)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [63464474675371964674108,514605536751690,32765381115404344995921,3248508213046511327673200717914,4341982440048570462,26612908274128007088537939655569517,2319618525339564228536130806414680761053575,1949327498017046927878458519667252715434442,37635267507688001417678,19002184216042749203137404815402087933073240541,15969195731490529444410358782979438285236548066,16147601718344897839362284195290087922453787113,281698755190048214223139307,16147601718344897839362298362875938485553410541,4826370241189892958944817758425641794264125680704280185446154749456895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 211133181292511869893592221391710959653638526767338278396670565757145874530042767995899344555817537828558983545310725008938686633162730937158569626246785942018721541171194065447719999108010119752661116318309136062753967391372421698661665113168949496670794686430756439885410732997156579407118237289768643289700186942514691006732609789904332275531373481965637885947660892926147249211016812791689827957182464590940495136807278842351729374464314329790461962363633956980449971489568463834632725712538429633310901763486650016542340135357726484220931470817752611053054958539457298194200998438657552415082377150066699106570143977813801183076036438682201346936092297251358912724404401226770677968434423310828487695559979856091434958781023793601503887497387325178112556600898737537908493106175231470047254802486868588090576900437230008485754817236073541711681594439930649716465356892232273755405743408162604775562843062066593489120022934328411804133699769814494402606264016853549097212922160929308470306640994565755826290342971940461728119145696125969765669446918773617410579760726705146929402892551748864889479134661234569380842976952137972584514796546299876616794698848852656846669541265270805002208088646299109799901697896217169683204140765535092514315513749694030277221231863395276954042339516486834676595437600837412252505019870404918423380431623199452284805357814442000704629419450935206926928803242624561419065951331383693959765271055097663039070443766055806144561128065301263118007891472860186057867728991303765522810001309988620271958732917630499704604181795258949794913429690444109671071025889528987948348711330628322367352084144304379186176565735368117131427988004647382954066005206545398977214879157226875276836706584874314314312678213653388453502595159735489116469389682968896531888428568679190366764382682560772369828634770919599332307615036799093375193894702224653662743765238079832392272105575659617355294565420958782975410813643728633918837955928824485839687848733403586153144015943759755237655945659947062141969485809984640590933169569548587469499240067302565074745931314093736280747833246792105316958573798913207750061207328439054411764057608149080164323336831669323580686174038544492330006210525120414888665102137636346219812576852139655827029143076603095568933493206074610588351529627244497328387691053645484167820659781415172693677404049312877152293701667729967060044477796188013818108543774165970826910232975759141688256533935332402990066431089039648059041699514293857301970881584543032238733677948888925359519632329562383903659683289966499341682854225662611634928479058830606617524419001008070764429759787373354381095263185887740100977952264586043909100982487931082687367747840782113836726261856882418487469873837758465221039363132966769395924964044927541223668784)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [63464474675371965461134,237952501640791232294615670929230082709,251482546378152096529920662,1785972688088829768109213577864304795562664,283159802335295575000728458669276771153,345780973827292418875536214,425574506257277764753699672,3909597289106912090,3909597296893408093,2545513031243636332328206775139,2525699947904145312671838745448,432833079085648368460051308,3157337311885450308183792889062202077242615428043230261184937467300035590053114853,589161343048269344858817511624100990685839632186112144627128808441,8043234082957234644664043221887470610012582379867389572095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4348801908455666292008282205503857473185699473120272809568125986687883063476036410892871366007216599776822274364040900038009298537591409764252471968270358334751866266874358783204675067196257115500312351565276730453718029636898417778600134714968064126791252240715859127451990940893184856930832361299548485648742384093401167377616159904449831758230415392459513275390721504700364862423709908266679133109773040930327861087448424524693754044149014565168464780912192969451813041292087719528245223039526598573559319758690604455057545448996245464804222906559488968967541904763718611622291423668981430118125663703054351833958303053242017580174267585169907337921652047618140721919790391468664184179459351171264067659504907060531718462145873476707001442477847669273579471271107563989693267247784975097721525183866267864922677015553662123730660569969015721178091003255850495291453954130941761080889940058360061927578739008998182414413029341295552534881730175659250759354834574480927220368079864787400998673973521907888281379583156834283509427671320830588803134588013317444479618994929400402683756786044264327750819380980671639905069808418068944291742819780637289218740699067278662964374737943683010710914737490795994178243545255929301408490674419018036514774235955272282392934376744490812512097599586189534306176369403763336777343929493040533768814416524699306034888101640852101763928382593982451261249500761272613044033067905399258224612613700145990874892281531114385717856008324430281798579420896931665288480112162516690600271844460660228294467549620431145193652635058623901492102763247869673672086933575989832500327851151242714972295808088468948814794904294239478729959030184676929389971332369969695515553217384894080195954234243474283917087757253622482968533948036058494129702260892116475122004288297748048928079476742422866316676151528551863690811946749666166080806691123650450956876215026491888719198697352032303696371149712243457954957082429929667221237536536669090754469739091840854070169749847287645630708716341528825040280374793576635175373782989538749110756181790577706631991755498023559940008830250999068946893831779227277982755488148410210341084242814143877195916760578981733523991595075033784304445451230270284143112726178793280943360343910782485786307470333742717915264329048328453656859896821812898793408569244628320741972053832660724103258815708545132100050678350706012766338175304979855539500259260011063152620288896349528304109834710717572250835417425926743522915453167401512293742247210878420262589610519657332033451649091057616216975309091219637659456617199446170175852720791913172112248385609513299098928903588440797899188350732146478160838368103542233671186107594488236515366503321932069696231795864835319115450477703787643699093882387254630383210997629776)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [7747128256271005054,291385511419893322547508611,2436534410577603795666950993284,36307228050542167897481,134474119367415805709359775368222766474332571678124,4594162034587514288,17526111598868221945779632288085430,1101613449723397497337616655412904279233996789707945443,4197862881038185956,34565405712046062113773483237586410,3070322219674024808777025009131,134474298061938171061720783128211108450634242438639,6569355066078916409608493436241542427103215329228896433572567918956870866839963016401606455489367549046896127]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2102644876455955880184519505712720272930275960810310909402215222677242948620756568348778844201761233119801494048877650446410880800458555361234432629912036698543614865405555064273698465364452600114702625194525180294794315828185043812135792701978685614326907383611957290314633873219078952143844740133269807600919835654777712918680015847337339994169339668883363644261136242138541236972542740909991723354408364135412482127802044279553710170769624422042971341819157417707472795808970702970296546424911635021304449320047928615370882470666452779338293073449605901163309069511315134874803162707715089819307097435920983173613214838823916027071849063220296148012683431392024787808760092946116934837946755576820089788496954019148318602071829684363318619718187600650709664985654959621846643810549658173393227884710785557829580566204254477572886170792150160522782514773373908922009902132836944055958234358416956293187120401368303744631405159656618387184071999199319240433312548625328546806915938255057131203857683326476369187407799727889713940282631396700532598826844603975592452264454102549105709976501176180565280209974923552587077400891692932217416269256358936597607419705364999260069356876313025472696239631168777420204527468324687192835929207163112005060519077240495146533581635157219445530330905336072102898007958939892720345370434618911654267185840659394005882297312826700065433145078543739137979668502193753870744048469308947737991221380213257698958607465354741245423314664256850065316818012987823116906261117447916592332097158321347652185837608321538870253635684084698409536950693417720602217259215674045685257492630213690665919262774179272313735127909721422492004129065020610780383924034443672252856401320690955066429323317560846710025060252554347737346216556828871678711055702748558029962897077468877831269157352606465226978968649393254862732693708734093307217024780005283540589991745856232936773067251278033036521775597794387834216543279734216521088553334997472745316486657147976473810448950996511144750573328768808465658440822285514023879979935626775247076846330522534059702669889603712040498001899802832754403236103361326646756106342827838457519448971070434707505284189965065938553716120032062622427488119974761804078704063435224942691816173655594578995391349767929103681381364977035098353867842644343189651025419439769874857218153713173537334796134520342549175917858294749293170795350675285237405262513919398320966917264809485681264226143194644483325039191729869381150443271743920269231775305451222788597629649403999975626745162795793932666104985152689818625906142400300672875682116375704759175182970913434398247595829545819089630267915084519398867148878234591215045994389332812522977650241517737893933085262620934739805921999634070316)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1287191276197409680066558153638985597694695567372564023,297427631472456270426682939,297428516934256602317108805,945694367233746,2228543553259936508739571955422,4219209176530187249347264755460,4219354254564678976543854933916,310731571484684016557995959,25152723518041361700094369825798080,3170903603910522817,2535602259292626761237436086211,309521760167556969634510806,165508845664149887319713433426563151833,36307263822048095680477,4468045847563384800,206051111059794838589236172319294797808,515040330255866809957005311]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 866469349998399142068316090274929040262827462893807013041706776575551738334680368460751354584384089788288808298355262902993241618986680768273538564707500555593779943979615521735515829193496902663731246771578724411463198964247348105530370805804140970374633671871809891824320315456357448720464636885400483472112657320543345665008431234015620070625988063103437317690171718466792525340346911049548490256885877249686335190142203328876328277421009562314308354072366602246885313551958891848652146500983397930923077263522769833844490782892977513237780231191362718893304531425490244861019221377670519847066104376533511072472337200475563464380850059133968943406088138324355182996649139306576521229054998893037321726743312670834177187051760904297066937950077968303605948933086546573896253105902847284348377092067718751077679693795081800511197571807810805825355492584827435340915968204548445976294502487319107601859223028580598714759329994405338262977597719535441883436047555358289210932639521407140489138993162117262802600002852294880973515348505060621021999604531881313880104086391315508331868999522160505524376138817815648105532296221119249154026018542270107694226910591769747421673181072106419833042040829767489493602866089353871308959686616584023865077098863666053508842461948883618726030551038927413263239799080789297537800365194576105363239208012299724897001827522835137470501019038306212645141411262673876612349014462650112800060524320072087258140654461247838447205717655321036281090560792286103621265358036251338176277642640506430339914490850973773349921615515856669680202451449675328096487755774326829002632932556666404252717664291694743646645546838890903169402583641862913309971936704660299966757345862082210131586954310620830441828582644899589766528802790936116917501435943932334338880775649745704879023811917222974764713842609613680166179797392015979732081056053477399055018985976318495912196394768245184539333020226727992508006481859431178654256394307272978095586980755524309127613276649030486948438066962530431516516789726141537594507454433315358132199027797821426013090050153303967152669288073961559503777168996701893394898604557213448321790461642021004039622139403614629939187288960205994418851214055010838023345645256630108697486552964905192274360178158783648808413074873752975800075264577266351256991007699099749295255087830721158988674834512936659195002120611573703899900284771798089981873774438073776657478359630818335449362880272532432430246198231101252906537057272310245938536010786118096416348823313305537332504757531033304532370390044439791726017329823666210879653277148244770637259263350570975522419961870434844500103574277503914660735850788100047343435433298776608362688278977992269946045124328876691962873637841490627564106550360)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [62872088827549007001605,20771415994623435874225600439531527,2535609512847544453414556317718,137392216407329279865806072866531830577649461508130,1101570331633746298801752243965231713962181006720153640,30507289556925569851466007557978197,1388516898835017846056596231019229160323172,19960198849521101286022673055135850,19797771191084109110005988153669743,3026685046709532784,2476167836271181273826503866483,472843420973172,3585131409094391927,4251646566591543416,33945288098829449803898,25152713607262622180586976284260565,2545513033604549315974148700383,227318758992349862235436274845585488104,34388316218966936926446,3288240785269064139414132013303,2080033145460838430441638697632719093610894,283156557694413915456067993645031864767,2080033145379688974116549544618650349844942,36750327935793398856143,461842871249611195028322769,20771653679110978487059193889339866,29222795504164114250212,2079976652540583419867241594028802916694508,9367382077686612368407193196906529798344884791192778947071]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1123238127192324463291188265111703389093906475695094808973857571164052271864113727474452012433007745593179929704031147242690594135596090987457423865712924266729222084388830436512630530679711614344168614287317103113973713678388614421391973045926050061218133054228600525236120241859700077833630311303647989752793585912298280428486937975818542759176390415394390170140199719630209697607866050280127756134248930423094795695925031626193501303548960438983434130215767942148242680093197983499503066313858368347828105413993935777830444497714161200322910871845584265895013883136599395642198816180092431115509116382553139110997893777399151028125323362471095266967465487381944904615992678589953396163117456474520590295482343977908761962370199234602011116611119612141045280226661052874745823674339012518079203279564894242204424836125486007847548153363336876225836060549195709244373248005671110763405360734121683349723086458828805113446037037788065347572371901971565447898521750415275964610572034947519435117926101696529653289492651810437697994505484412718885210724152034353601883881274492774880812012136102336086398423399457390969788139484651348630885406272186435979182310033808659997926654581686976820347058837246205525895746431189919304454949957665638075603777876816059958985826836234191894601565849652357667072145765776284568168400554294929809199602906809435518288060850095282264235288905346805784153629981739309517292736039432370926428560169888909120114750401461658277256334225482000365611211130854548450811299275172283248984636603954123355135033227802328296419616870661578101313038329292357569186298013466059596141735614429397134950878212814233501204032319540261738629596853981098376364274106303608798013516683175841359935687818053988212265392481322097160591012153162268753041634275004157522795846998575117585489341101810327088584294966258574375586437258837825854019748493969938573051560212798064572119080050000248638345268377269128726926040277970707495645387159021465393098260348938973511763312411236104925302477856561737863665089515884605456145521841553189485432628133052422828274192868556760440352546964394671235398755816580875161111338134072161811625000486743841260622056458000345318682596034159781448924596249390336159271935067340895243737617936158560032013669658383028187406986987798461725867934323878193241716384849756152959095824485291246944029741710384272963330100388835490021340509613744783560158562253231892276892268158014920263313225583727048282283313912773054202347392610001913980215440837319349578044979777313855869831498508509508200181448279068625871901825610786416300335227523023143395448272782850882325313159752049827751181837293409169730187717686410444827793339568513091152373107048216056558080114588794770394950599768870813090121476411765122123513247024432478104512946113)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [253903399740544713555465839155848100366,515040330003592661177514517,3837508939079105046,4197726519854119448,34387775600071856077338,56377880148274094488113,461828407110708174748858935,20771415994623435874238796730710584,1393946131070638609532904613076209671060030,3783519564547878195830600448661,37487225108162065414807,2476164209493722601480512617128,2476164210231592364428894681769,2476124309776100538723257760427,17039457298388349410646796552897537464782797507,3783298311050921402735494380228,36749805777753851247301,37044953493794922674904,20771386281644641385746583641701082,446435816225502,69506348189477793555998261466611023788287762072315883424135916,35569520436998696614638,34388730624882800540400,283156556763467287369049840518097255267,283156556763441898893694074219583748997,2864625854102322054,4486097628662348680,37783363915221872982929,1339500952363258743605205739482471744191384,309521760077484953999031202,36307083919985627315107,37782823375490560080818,26613066905766170692729672588114871,34564474630011346151935724309232575,1275223770663996464369504366857293286843916601028033535]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 30427047527179946537846440179964667489165862856040089269420314182777190041812732339069872354465144471597236430991520713901534584761827863719872956117238168773072858277697835390724677512072542707729727814045590550338143767380331362665926066058171809431862644182229336026373939458357923068331958689603633812737557267374029706254955944760396119896064554599368104172300081155586010774673295524230208239204987599164694233733595605112797484819577377326157090258131926901192445253212566189988442909122925405340687621564193163901985873689950512570672701778209622377350985425019711733849214121597170051224403743520551724854952240840146023117194798976875028848135030427536902464092786631461234433647758844291985281192495080540084208634311017801338229186058179150494535694869673280012799031930651216667268550287396586126797415416113556318240390890921766631391605407271632531289259345437705279241411715316987394134930393965282646274860800830341096957699637373725974959105175269542850944714332696467684675056049109557573210077351045585300852527247180881869943817135392733777498967747636140253363313608531394124254265943743711710725377895784204094481946917462534978867313380306648912128875550380023919469443791264315751795892277422377358518289744748283096244494810317882682213228302055534157563971651158761615027306829198411130729035233202564592681487232446631017785498775103343376497836589345294512641020096045491335354978321122713300686786320233388388673509935963703464805895073342085405610671787018304985073088391419128467295595404876072551312613418040141984572551575690643463927062945171876617454632549664848499717350500947390840112627842633747031792436906782764608327510968954776719514639869398257993245583937427338969263172348333140343281267020318026966950702415694111744008277645053586033050900116025079403249575452018278198310989487102939613135936497647245938577681064441807787467955766266020329033473095497501246085447625854120135905692818458222189546005560043443349757580313622536564869647773276320438240257156743867193585569308167091003601127245792369381993027803762545860323306448580970276936084695681816295057437368081604871566244446336058714003359755238916224728965816640326993503940824978653184188495736878754821393163620088573788169734645535596765537146447198657873303430890552025407661355337361101564145521575204844564304790642393540864709413690789310444257151492153638886868531699768656163594129030735677601033741034562651172812375798845896767615876898475307798412424440206854806763549293318294792271579885481567385916261400032187556761076619329981149750125741085099809582017303558140100820280615070814692984672824386892711253595468904040622057117146702178907868316199278979483668259899743596676765950886098699081463126050576570168533023158970542892874754381200030468503153228873158899125913824072895824166)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2319618525987194919900998319037632427801605,4219210384570022714300718398476,2436527157022488088069851003943,34563692213220892140478192747527238,253910620278363603071287074069579545700,33208030845208980307047,461841542940045849732627564,3783563080268979455391948553346,34388730624886827367556,461828554846790351815916678,2079971333762559174334770181809235898088604,253902750703437399210787375704838749352,17039653300367812238175003866906925905266588843,3783519564547878123260685335753,2319618525988125882242464661122293440658706,85578818493309413094124289448614531569949716729466743541775799,3157295688611728651259116440856693807884415625680029887866353641558116266667195896,10446513359584227962945240507097064105179443033254758923775]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 18610408530141533416881492094128597895534058507010442518882324002566355715533308339682649749262086775152850177710703461249250112824315655451378237091312636084065177886606105277803105090393929215308562139955679755569059568820100178136841526755504992673129494837892154905586886186985018542162827162429693952231785503300682633528104724970795208793488447327509717823893528927163593531950654316696271515271197519622135052220769563913173518758497816059372625074305020717926553168954499016969390145716776014934847883774433613169679302589098386119677437500599204079189661923509874128260485922001098321166250862641558462370068367563011631156648255953597216151385786292037751075424414163637045293008358590749011592400192876225010455040288635102440779657970940693975714704978126573371600471854756170438478765710355237669844762983458839846916415152776646072265124471786016720403961297712617880758377645754823134863644666288644471640968365166603428887523289534725952652529521182176782859644385752565604899580261767686203996454722713522590835420231302770214322937695954363463048077746315624521571526502192557615140357664845501585252661752721206575505385126887790323513849705381527616345773600261200075743501763961584326414849878588653952657660676757558995366725574608061805704517229978103971802201598869684878036793781985016589113051195196465216420358655010370254183193097729244918468259311785451979108680466604401401030606947649617249948769673415230920551569662350178395195007029073703369024676245346103326371882728563012601605832053183669920898233681875575123535135452855761551694046333676686747715532824331239286975343648434745065971840610620544844935991832122728074695114171031549448780563115794289912055916321029777177762018269021837434588519723206537374340943780950259775938303199729953600352228658976177492613228973733970558595442716651299297900509889585839915430613303926976858341767072852870304654263988703757115958335356103932076092519178173378911556687535081348049219961804081787980532905849716894847586994834632163966981710197712402196723956899610997273866377761176263136103313561001087391030409824899426322688721197142487490793602151303265325320927984674653163489777592395605844863103382418837370913966032297843681092108282769407774145252839559663412665885035121114706545662095913025029525515212278926721739129112718387607352021524342184358131584221706092132392070718496025538775290502622063286798710974221629122553801871427649059931262541007636345950591079911045845490127906403165245444998714128876753129814157211253202356745498039991937736670932385650605910973133186095274049811447126980110026787532338185988878429728945299103140023546292766540984527299762700715485715142870652368543772763384599509660568695466449136224190031523138081139179527896201684555685561867190534013283569350727219210810952701)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4219361519041059961067118739247,283156558050940644409056164614813564836,2319618523554553642454468841461418326704114,253910620506155463767372322072025874420,11240936859748137589498042858159280516453220351]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 5634086449023909153659722776427818455699506193335285804364350533869927639809797693515244114505592439823797208413123696348684900596731896024680512878312647054443473238428759420305799991139868431751381752644630189027542851712239784298215733452477759067151559141067335924593676625819621267745889039610735147761905108758536632183547798370720211576681164408758320096037211438470445982300423785015134826811315486381839868301267524828373204319936255739954494137637915228557329054279116557234314193062710710877688872289536430279740808989516192141863215794153667126947610435939768295377552022492741350527454558546373485542744480458606577224931677000311780295940923708126862173373332608899064762820960641103569154699278506271639942404169936038632092647364312069189051997274723450722353827648741038580678759664276843611193488117393292785161012366586823913766788829295278019789161705872749012361772065380435630670636849136697540451039220674588884159859575053919887694974482785496607782001382944969417338206775073495274468468705741510592810180921550366609499374272992930620695698570483524457230145703179505435848001425255311813593646216255182699719699061636152478359566247645480050563785131586783578492395765326211356513874707363619440198095190472969665780172364131240726830736557614371990708109733571590553636271458102449295575034542127276003162763452444863743850286637472621192463473550015263753613463841233449975283456241259876409585488556040422207888630675583696141124235725396582127704122689437857752923100816942989912624441880024006014158844400633521868937997778735363524869094500119677806068268694916729640161861025385935027596546093210803820432064415731905576221386799186036711324151174832791047488842481249533208796716652857790675294448284760364879499561158645523614856357324481800878636694824365280389847587333316378259091221720171188280142499150779910666006940626297206005833489575473126106142231447344043214508912073582893218714633142881483486868037494370526101307362079444831708440691388822981382481351649350546525147801515071253791501334010582714929826935493177942588974447965882313611374705223009962318529681523350973127988799652465158474137922683402314001912041415541402004098981925145485254734646134342947557723942171156833748433872072920812735729841990653770548455870795569704499174976990341312549545962772499040847085304153992690335723790048407830621267855268078956464606682491610568875703619633633705442637138307118307417877230364222386881218776888806413787781165915732399814324693878452532622412913223955589703999511231566687135069101557121677999485911429002499607058311805406257212127080417093397792454429878600989493930315999626650983853862497987845960347876203708897318904977140151777981261980904970119756467070555386447174891634787423761467389)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [515058779179816889778716777,283156071510879279745789874386739937708,4219274458524500482538899980776,40642093150940562365730049885889024104426106486589492015889762971469136383]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 19002577355644494305039573142116921821634272716764457289343849529004444015622779175829987611131707060444602509148326273302293485319282382912006381429120639154867194429120446755377068635977243224944543259588082509221037567519659660248048699677703402751429295039656904261214201004338502539865228130021260028408505289859035117269150316834801150595130190363977620764795035873873340566752299399282626249734590098582531378101108810469804627456414264017150093216822439504897714952733192019081156388544915546305888426645826771214699464907629090776267354449996215299692392356800938434123242630292780804651030710683226217463506106721931279250260193488046727348102044979347641313055536266379833242967721356990764568672209394033574921692621900180276737437268326517908868164670218859951472281995939673797006641482549120342028095005651451887207510573836751103423153996208510176121084067298959388631278122443768300155956134110283647500933373553561092430691847370935106929277630579909992778530589883940707729667354603166050267006406999651450524032719456493326402447889900276340629164708876427234547561234742620123456786250960271327007964374829963141334989967990158095177110048930549926194057175980049661012186950434822534512680586450536661274403274630676010567383162998738247836677069330240307261988618787630506278994060294094585797563579699913360294439689354064699996092116015677442950271720737573988013782269442264474407101786334212855106255819107703364615261200896649153626806084846895937994236057935958825214079813969341985780233740987138690726287893001469368141184899606817924183679162572450427059750155085935336205289618463877446605695307891939153527555846354633204046061305123376033521504133364609620356710641958729507447465797062609515354009917205076749102384164127205549881584055887067744895693247180897206424327414693359633559827247921260403980939281253395128930417156402259382986968084102436252587533991702100193087839574172707251172431341543779495784294695976285817471146310182271330249752104232519072439880920270862447942582173120272426747600196661312188236595960708015147699280843607094727731831665839473342831541569559934426836546294423240481935976414677433137728746772606512351643323735624400195884252658257331607164549413763680963794211331587859428742817137100274896179816142429511340773453577287262941358727050114824615685639859657200358164254219128231591398611928011901239133485088728588865318597567505761840599287542107638969309977267551358291804376716264171306279077109535524352372915312423571392486290122357799514116244076689126447339939876321577275756660349250103354094779761087834974225225063298841716697802350942797490528269842269419473026398985021962978543930392283246447627418256673548299598477860242973092427027311296595364589)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [945694360486642,4323739350370927347,34565009563974917801561138654069507,515040330147773822101897989,4219361519039384536234969777029,217632033277264906562978694,3314704307500401543,15255049227381376852635201626612657329116267408,2319618525987492058151423075187675464713215]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 6904041250810048658826260619373402748882763456670641209578197931052836554124618560954419007176341428181309968505064158368191137350037441559296201564345844749796533438121215970193792824109754063771602207310066973147207751377020758913029953159133954133024095035673057157377597563875491285569994066641887181880692258773747023565872989363218930731988133271384725862653215229613258403377333221821224174623620801771695433872423820547034401700904725776722617846025573860947892618857825889226815204630023400935924619194497394687711026522397522288955567959056671088294050411118848058118301605509193972913912577792719328090296547513352352754620807102275156975351250386268450836710703632554536126122214773959718561403384391170551824371849873672805622963761741973625933941922807090546759051818186073058061655942100423860205709547336233567734295992958960566611996797763220863674494782280065004750179654438028159464178565113885780103735022155642589567751935418254561065173780656453646938690246444910863936027110649867530273805461393426624502767841590269093661526588111245311040120605672309809549191417879323583259029616278767387877317095236912056876449386446832551021004592758497221782247210566577591991844850708891996984732700437925824209633444075124760519976545379695284069170423493650318563214267521355835840787758324076645951178728867669753691186241222271983573339624090975039585573828524071223579977063519920712627197676976348063776717033750988183234355437768857690394479014915064298534783846669170741857886430811707901380052881649545720447907857356215182359906446583683025849044291978873213587431426071798494731971156339231314921321764640200051005454894784134075739234126845885630124553338712727239170083327144358852805802787244130243782363951138244160209345132187556266661784955505594071282558127911643369946323616531453449204314727211532816545889638485329009008627434969419418441744562440573404129060641940017930602974737056312479602852883881560366009681172143432135785968661985606466432728029688833192198153343848715362537140693229574482150933847293711273274993429718737569668157379289889168548653453646418165067916999557068865445414126936619683907445269593435156292614827128329617166555407248573882298843899859645600034558716255603606455470632067366646932804632821342085843711321281897559315679785063097638322675223196765261030735222459634791033943504917172718569094797570557370841780238933425278009977308398736189222678411462305496724050252129544325590133770848072072128335503635561963861040778505600451932771368704942932516480504676214529955929148014101334794497291979703830703015981537624199765656899406953934444062524302702377717958609154776194672526300288179515707147538166786074992350234238349750971805108037439120582207903629821)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [515058779179612361554117675,3387305002039558092503947920440,3723995678507258232213685912640,4612213818103219266,418325969430687313656792157,30507131073986462146928475748680802,164843826027970090313006924720485614700,3724031946281846671087584920695,15701510587133651413538789348610259449813976195,308312833789269466331530373,4219354247628577035865478710500,515057892402914905802130807,2319614528486610477673868728651412539196796,78660420990,3791524179417354582149101449527587093489010051,281713808597877097635169668,34563761574135737209184445879076237,4219325233704180361115300840846,515040330255866818013742479,308312391139693612653069713,37635231408494321059222,163514354623473771357318552838634980761,190097048082028889890734426720160925085,2319614531001926415254784120144153046730239]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 28614899424134889452846300881722657809563846076314224574395270450082660591440046161009155596635241733911452330099898422740257642666150086593476657642326439462056352627638262021383158586181176513436936657280485957888558916196780322809547383265257600116508492608903669905209419725949168301986434425377525114376226335006637227612681064282087607649833224669931885237059266234371417271948021423482219468733067880678810673072848934761520328079471324276898165230472681877163908073088348792205712537110052969943587169012970137972435281860829638074609784832675106602666531748246266866742231225062464260345610730466590445446104854186114345084443130416260735022796085111369835060903985246024721491770366178663731465984590457513756933975241551973177513111655531107848785767487554028717414741513527276270629322713372333048424129735318500049817367348249382133519407911309464770874395182838420006400965753594519779437721171679120179014358522684200161864920974390331096495526818343969779628144808511889909761206461771297927486878806798228198425433727641882060909201006319302972028895173738037895923388724597936334924756800077176262299839895124268859858934658483636929799044878693790238620940510283861729712098307737739621745085749470038432911806009171152960794056731019715722780778895327427853348931165361133048378381376849348529903410674656086428762843157795184855733801392041434515114144390784612226523625412610209306141816855113349053892707365582562866860843466056408913765010698764674008315857558542372530444202502563540502142198521682261572955922939810573649824447714589594624230677938966113697646089467540800164913813992476564360153727646477051984927433383830550746850209812514557725467283277435344259203565818012170758600653605047380984662931180574089725232040558578737964267614428033742064544244323076696928928942035891496946445714902908576284306107614229657713736082953605975345834091824176388954941252366583974684176830175349463016119266890962586955602215345003188875584832280204903647245633553753978807628558251144036787458870903909049439331981711766625577549172127873458617868596912683640870159964728224664786055976229358837782542892605035094187805290131912439606582127004366978997756867050239958611696792576640648947414403288954811995173235200420862714925109623722838728515530644242378925045375923034192428876535907535511232932031215263454784299802576896603449685009876271763098964381654089550160119929953833265153192518649091858274832979510218645210490573443905827632692205210107480474274546831525742723330504388676353355519846096860827241598775302254031908895629196939292442319490993024885388735634964101394501421257001752383300982132893858359087670857913342849783990578970511362042947800096943601981408257204530746507856545174859704515155652495394713633366122229821036669021521986460)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [115441223670,308307815698385461329053695]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 5531537226260372999175504402773467800017492026307949242570724191798747759639870058391907658438839423288019975110934965688099578241827458420723953214042060128939021047521155240253133575642140278346689258924492287392712081874165598231404435537791997810465009746892029905520464018314982954123676952138542363637147559099008150083209315071309312677303573047333742074514988830397034791415007998304883641790359401092483980772388368609168295713012395757379736814649554603466853870013106508742464330486451008291274959889685984686057601680072928468691964110013463978031504093287541638835544417563677750833350305349207319072638426557574185047488939526931474491397614086960638246858455709113901221927355190484379175259571815221469129619557015836209718081382814752756838639113020525596790576782639180764847095285819845561757461498382158834335271153559920064200588164000127755224698593120987069250653048389693592463295095304551078405059991544096189622603636921320188102139539011311709600057711548654324309601520951682721213333325629029499326639461713138634359356260338973749043478166545412691023646426098362036156783116231476714771902898413889272484487148713637420384595291880831623459040656498507625881302932118627165990422173954364273700141232628321452532532216083322534534697433978146040511172235842879930997732746607264045701113556778485548851521711950093654415864500860270414993706088205474401764103310382056493079425327150020594345628106813260900812633330131547885877586903237509813871438959039614279865119592796855971274157232737877682450245879532147040716733419287705092319638385325479698036580534617195840515001295698078699168331254248559008510415250324570620531969730840621383484146671640028112475217120880122560898287979710445631853451978424811717011768766609472032326735187515082331483954977411556527299371931207733476250772342900129462562834044606209232004421389839978649030147194896999012712237993315654298816696211524145445356016388355158175686137441379826593398448687024254414792986074403412940088386692287685577076328647867931459110240375544589170119588313205852004563563262145388238707734213207421397040696276793152123476394875462937881552095364694826460589558677335654134277996867482640402480248819044233565970152450084805240552709685399762354365093719528359410751591017095088766189679985861705789891235257337054682488746427856638432203275516701684315472353610505492522460575514796188008861990183409497038886895133857672366369380328201688527512421394461961103697090508485188653540807051280325752646375951752198880738587495309215018950293654971928186906494563763332869108002740090662223104044902857468693554369003133660469754630463718874092221906082702888813682265532063371053282414738842523871885168539435294867566647646090197254238789588796355387261)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [4239017424016285566010233997326,31732201179143505496081,7746752167727057165,4197858474402793742,20771713129250330915469411313043729,63461393780018724981089,63461393762426538936763,310731571484963326875388351,37385811446226,243023164783904076752636384,130942913516890992105861743709866215913,634620921874625490601482742278743548291807007308302847]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2825914218098017341678515138151221453195614499282561148704797536808615305685492809754306870625209179340851379265243344238518850910400839393469835024027626315709042902808577617586026318993528669652127701760155823994721288592070108239273350776830171547956336630446974947392063601232127837064215141260416598558834682987285004628806536342741802287937388859161694396678466332423548200093914915798888913996097885847948680073872538523486552341246184650057546693280062038602463438695340876808888804981429347490562740775887714411034605161569264079285281406148463303516725556863230269930504257064762783841454994656783559141117924305228843342254434486640400180733236102928497282643273718534756521971198366315174974337474650071991043367468755299117534120773102720745543265570128366580558653246769045635579497885992196934410259452845094594786234850521305273543196250769198018401094848400088051220114979882228388844643953776826654530018101728558297676262762753108207559610979120418931147402686653217709036950271476714220234164776162732331026636642895751028337305860765670234934076072403289678372480647341608056749520937929265115981219169106545766810556238690185937974442773782880929456540057552606876430155708680522179847413475419915817874901014008491168729708537839188078324005776155525021118304512538636818565189681065258369362943424394667810639372941677302365089099875628388845809409802200957364194562034508000384751471975211645042995648495406679542627596625788571945073894918152705103508950849799503088653280525554003561871044692829511151059872194580742115944658721670478402040418621115991014036586503631465926640598724366134294051869892315759267516885305788256077784210372425425797830670370157594335485632104798803265542343215674039987924922530089723871717046125732029105735735435969008402650356078936700588940908167409254430287581078643261962418533976540727188502653509350792091218830272697615475493904994265839358278980886924415125633777611707675546854534347990547556616945250003471620358423494278380352005310233048762775991542287165084273989357291094468946920933666985939392502097508672360565517908005970064184999397801043756207409697631723085830550455787389253022038347797118560716012528718998015505472647039382156128786895948440823717986199910493394140393064625067585628472730889085980300112412944784120706862526940819230961122476683591100751481012081249240247223558969793879951936687665584340945590939237595504895818754348121891149752318813864467694212986745558443731449616868080068066637395416908780561676428876529874324635618730903173288885878030937930891334571113730258599466538133640067946783750415503015033920199270051964710310005790199248286839246462617803059999149316345297050141112191947651596413531654338170491553609358599306832156672071934704415140036937111115273964556518782)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2416101967,2228485520983456059800767154784,241807597884210336816581217,2774289946549930594,80392225047819077451093115272946246006564669082221,2882429112554277500,18499667225989298937819221289257610,26565851656865926269749,24352638649611133963062,31879757112942799833912,31879757112933404166971,222463751572548733960440638,1980874541617183668475219069911,634622018759127830842577378687146603716682695085050867,141578765753852126564413963291987201022,4179465811680087039]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 39315415432502249783195194726921513576636020390830844925796889795428281153171477523050723728608710700261026908107496474509617823611878740428937788072605824961410226377974702015973238907312275449937452143560739727075282882655828387655948595314568465511573101450731254877733979297100070614188483089066881256668940655431117245478866088800928733354076961530949645310670923828924073459251592873525567768597965113326237591685619581645920743525652274178540227539609332027984615037756319235012703095613882320954070620229189390888445454847260314279655388005484912949807410910381524712994002964557249551770276185327922486468086899751986160041956840637012412427841642059140779096286824166472029561826482671708282446288178246221178344122708889761091036229542916172955317959752752779504409906884583487396604304222143329931197535185420523246677579876866256225493002844994261326475322035651225919240118657173439847961126915988081323511620055435264560170830459290405206323059168765997096651528811732020667645749640920793183830497014762703860497611852911781625240613594898921179567643076877502409921053177811877715934374661916099417075056205279985132893869143117095501010920102519082347510895252388957012677161975713130523505887819685473516711276876365526126651014787267166166026367768463995123835449312420661064773616725379714517735891522189329028025136007918802529815143756469539493129257756317940037382874036715254974618972029093157225561211494976159930570061818600043724419965469413808631284114535273582541627959172853282261474913125637138719274077468513323441749245880568080579962589635172269097366014335577446330291317945880534781474798115150392559514727323512207629706703364431770551885045661939727241775389827210025918200642049264948616955928664444238950998159686685670757750638983082965453099171065621009825430006494111351409629229138813471826635316687450525068340662782027860584646774566244632705185430512169682878712789060599500154513192708178888142293987993632532405080712717482531197941790432977052316696058876618608553865993747766037679407361709276823622064200870480797976261493835026157850399999781051076146378663823541195290794738822525551304542815858942392621353399846299879061664615370904190072013509039398041440443916685252294198465179500422851723081059058026078919778024099085691028139738332942252802674763048803304575633282196780219246331232692449606772068497087404255178555256137313826812100937397414420642123487763666834373581046997453395808455436525991502031842750604131600546642707191863571391812020262470997826692872904726184108855548745514365976521842913374118259356808350333966081899115328043211978697552250237740297711415514560849664819707059018777704571405031159311742710672883783087720825813668176017479028264387510985801778388119402879230386151468631929897879294)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3314721900223777950,217632180562947532568808724,183800,33207021966330052333050,184987051164495238134943230,80392225047810437469120513319772371260672846843391]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 5037543351743950265874070861724074893028785684880377343568882342712363682362570983973736779691600142140032837559786986435397265297201883466487814638304662826355141439165581544777295040204881610831974009434130752692939720019638283679000552183238013264905830108907886160973567135669350411068777492350141688115383594400756378120108287701746892069183607749265954766718922067137900713238024312141116498213140770067725528761552394352528967833082130103014695572504925092940301023139379979014416534515042437065127503532372243120002299726205262262994026545837126706397421552146538164906642498436349801275752159615888537869984806744787980197286695244308598522689493171829612397867873685123158002772942142265967265762451677073958506619350694907525734459694385741446457432610373304558237882566995959687974776488855680887210159497496420998810432760554231168750103136224026013949403304247777620130888450371939358898841234281513911084936913112306138508835640506844325607413903496728425882866994353482049962993163063969493137780167755511796144845930656346235928298563078435520008172889827685356068520869311265090805863255149436933625973855311087225367739976361516339830847600256640514611492511673152869241569143486706271801103482963806012359649645687729684785611404693390358483180263004192250902113688533067877398841683530133425391841396445905481428657241299365549745154439503210475453544703352471705796568527270091304546299620215918018842751943120706774723519097827400696954955224051569320223671465513409537440390455952607646956401344636232746504332134310547850674679472194648369803552961257391349358819678525604649047503576742504516036263532461663818932937004128968938473277240128124379718838315779860628884599666658314600464428148220468257596627573289269638772496329717034577695076196175684682691592881906563519379363472405443661940929846822555131503231722156715128495567534078688726024415735940480468513069033087265247352313898002697726973890157625295277702030900916039168867776062621710609067652165910110501642565856460118812035947412084147611412803478123128506941884806512505664185288387212861640648687387756432376270877900356947821865761807560038880092531046679387624741252038852452087334695949040684035383771233570137656354301266671138636799667090921753581595932446936883271915668992483532240366578004289771025723123999331705000490563905563370743182606946268828900822017737868513993939159019228750722828919877273099487537055352891792823483453948173790515336469963420024826144442153972156987666775920041592844620021680871196069190761239482282287656304966639072588450068462734315933744030307970010981319072076640190217984893557070718972351766924698354129928220787814029854891469739446307807617719799777528712223586227115872112607843038239315637080053777917)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1176157438844437935558552571107533266243081,84029918731,18904879611168753716322523383844375,301302426062360,333686107496541200421932576,353031872161414282818539045,194083271468488670116734321017782193711,43092530999476744277553,1980907184975712827244861902411,4486097650944331340,281707018899030075929316943,23367316770591699987162459877854817,32470161148251430604387,26288191772172623883443607501459048,2951304670738077462754327088746,31436206599445043007258,2545509406679822821469839740699,2456354750717558624717916917542,78660685608,1396564417399768058384997863217,1589974684463546983075613809438172670742323,22475217565395416805558485795524418,112332179310486794250547872589748162384,141578684634102723981588300235159162781,207960035991976411589300141,184777702209756121565788099476134776754,832175021731206973328149401785880380826971412350947259,832182330666597757094412427909460920515096995004895169,230930217347069022208085955,329859126120388,380468874203077,203120790884612547128119240,1159812584522569514857171427660999653773268,383445351608360672256339591932731023037875506777968424856415555555,18943082082855094995360038651226528804373603589708524160695368579134715976545361678320,513447242677402219850163517299182750344358523958634729084344356863]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 49109207152151158811910065277230183353064318832421640731025803234866776242627179763692950168981444081869338005323429721610118741427392098568881672794061354037993046656525705253061570294117502260119016869939243094584159046898317783102293753663247745285623513120661482934804873880678256235009302837163421735569618636201053551825644438401036812947879576321302088724560669206281031127472511829634119487961183594549445089080007931818898775298795050942972721187376841843989212010844143791076523381376957285671008881244983126952440571031510456372949948274354267316326707782591027595586799641217948992757527427319839721783236963865796815865872760156551396895057821344543614360309767424117492730888594720641586109386055442051301593306310248637047852241018605120283741913149858550434790818509458244312137947433042795326198388695981860139370237898151853443387257136221368943843329955707856805640933123563314413341558661959669475754481917637399572677262594142464242016966893216748957042595628656579082392242242112219116099952811942333612883386159564883758783062729265119339873732402141855527171356231784383864389775276369735106822488221657729567002005574894754741757858824422417105292701625397402999034885013312198526183619678881820697556348023413099608745221839053593378012413115881603957921206232746329320759425525825033286670985667004434309659934604391705830973556104925727271942196093671922749673488958798310774076373535513628427752720648476900003471814788758979588799408912333867560908283420561863429600090378601744023400552352498822441996806043978743556905944456691722767024326783972860257397244817404618552982766033600416612910090334737892818048792994891784190971119776132558728526883885133846044580039663911885664577097114761313234892949483925809649652435558163553660299311321808438622380610874897937419522896546454108054589356511695035633960453936296513172862208417157655096442720796270251268235715652045124183695770880433844806500056184770966145051133950381441839963699578852703166714415242444006288181314080289975669554265212116498857021806589513687911393447434979637516842126841007888975872142406021768997984171558804434254093762850888722356768936358171592153475955663302502424838539349201423405942458233961071818692251777703675991998745635674427744899354207923812030971250495814905713363124554957895206697430814290363871054175771758709267725055783554940625625243910591193797117487678290199722010037825151189294570601966647419605215448240426198545321904971048585090723146535684732301645025012811942129211535102800845063712286618229907348827085357379901250529932704411150575807205711719785178149349652962820510341843342540426440707800215026403467353247539107349593610254188942157713279305150489360496429866603567817289458355307249157732898202309376775841062371788902073397011391459364641)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [17282554270579238575467181671370835,17282554276623867457132217726685287,17282564160800630900921319107514557,78660292799,283144175539680077693647227541200811741377,17282564180144179956713778766467308,17607241170784233730332233906311433,2109634814583802346037776142753,32765309042426001674662,141578684475641562807059317558436057599]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 3574088006945670585776736378843807338167363968242548155337760042428009187319992243105281725654027474211336084228743304275824861611087210978565862217133185216139735564013240725663638190310512099014865646708858843227248358136732559079159361539500288326337350960396255639027846515716753276769838757196877585622079103467338174743312159334756651149224706961286432902449455248670368367887944497629709407263015766435958347707927641118973152151349259134088476577149580732918154650266388806332684370266845146274988330581333428224181397371069506452166087384425292224922208859460161975783888355459126086967980395566412002500777242177946902649796095223978472093202462589190729965208752619254542883356857155401576597745487002925524608604551060450833559860434653690368082048195781434796955406901950534881524243153765109453183929495661340488921913325816609293630761590627259604354044431892560752071838148258688984503753149750329381567880480711908770812229818975734604726293418946983861412014654577429488624041378841109087784377869908919315610251902327576206084322537105474424810066504786322895769920745201028417995005713387043325944992132880676077325957165522635193193917537025421388199670287375995421012957116910460580669211343933160509721726409683291258922606364770313442029760113094394842659568581374463192529817023344725767520226949225251553412835025848281883798471543386799564665669152719709085902902377436473392071815698738715519652026046151810241571452741136963459148124251718956390476973322394912529002688256973557673427342097227819751254874424983245426575352693081829151792700098223569687898834701206143109784714152498471513798907323374995730866631386238370987538553799541033380676581573355858981246963424734284241433195098696010833731356152442501195100669927056288261377192693075662610229716910542205258124503783428985948368042940958379396108700224142127551248116940838219746981659779463103584025274787919639346101994208207028081720840582587564712374930195178424848086997068627883607853962737608847106340403690987864775189316605821590058064092054614192078640109101142072161466139247000821901602055218044177553136050458583972003799751781912502517922909787703630111955896256848703723574700738474889332892853151281885856487465463207655242954850794091638371782357059123635092708938237943107497727367013901878153311927399764253982221823578199622205647659159042996378234039297459345129859500632250856310856005416898996438210224435796715565423768234181375662991110906388430786754057233491708982106320030244826464785840619869867744051695933142209296456315019642084367424528528756786441550356430819942003578677773497427161039586018640448538791573916717305586968469257087954559322753834347569463173061269389396272839982064539827450734778936990384)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [31436494854013671887619,1663975190777249948889183343408,257525404444654788686566278,1832372513851955981515378447253,108725457814,144236248199640322022639580552956662698,17606795511159394106223783258018733,12333141219944545792876404133254075,31436494854012329710567,17282514646826427240248003959739370,2109681963723929106458136073199,1159791315819941748457300579367215581352959]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 4070650638642831708848131984438170920508822652096056699735933152598800243315833327189924310745144225294670722368032242267179914504287222571395562691746313252476851983793359420467711872869819024488431026392487538205455716543889042305106432327185636422206055900131113088485516191380967515270294676992980377438533684798605870552767048447567413628795104710384016016979023430958212345590070292996151093709867868351955823709383949084648130846356158315159544428164526191750965119280065629393712655335858731654560807472794166038234687685507017974184348155117213074572190731982058973856288903698096583520113861180345602711635489996652721821409271702434758531797436969123282355612659561211700183483710157558698772930571064026572101903734128457935275975420372284785864483964878515174018131527337309998673230631708840390853040864736083640756208428645041951290446708213446138977242298353310213518339794433518923716554044145685302872272927651664361918078932053147952632144719810972419632341766901738609639910362439035845023474385963968826266748674415816344100069860606864556148864952356996578883731694199063840752124618288849344577818384439573474399949845188717026838864321270989513687987934223343802105965405496583265344471850675033301338735270559432166245838368271535287143753508948466312370274364741798944196435814738030284889568857212863991740785525684462450555047689829049420049252186077162315868106851365813380255144078527983407304374858146700326426515378568083956875899499215982363642624420704043461745564672340894527521819380317689683609114275478146779558364436410163463673988393801119687822174264479278756837843653280180734185240487561868512422814842651529818146899943615965059444078300463664853913808193419648714109693988972472572979263928675247880721338140732841948627881260520004259174267047538812245127366352922802858695958516433516825093285025301755716707792608483767027124181597297898883044756722025253819165369291523426663731353366099534286392718394611093562283799468181292319292993263668612915790214081321716556271406702810894433482683658945903008045173692014974646030100942238980174869514349516905803945133910325519179501376892371390037674663203307842195185838925428899585306344236227887743530121677361981249084151105383867964041553817276506753452972130374835907899626630494808636201347064482115118237862462076744176150467301340385763331793720263586095903899983880387319979088776390436126212528171199719109848293264084455423957191278888357282249747354354678739373692111653433385766486943523466480762170009137813450649178017869260908395818620770920173938996115976136769687454748495848122803986983005332535188394888318771845288555924506848855089067775073876475686803756874641946826267657673398709912119689574946720269957)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [230930512512997396163417097,21695911168637026948113,3010746345100596948592637793546,5321399271682135308352385406905157353012830803248477132058,468435981489610,1072684346800085409669969783003713842533845,310730538305150220465362390,281713514441062929239430622,18905355018844224799001341363672554,1891797263254838548922554996203,1396564410906460081452497950196,3941663955721245327255025112565,34831632655246777538039,154207081028213501870301339879832475133,2891959720181188175353776068095]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 335685492187150759854940913850095426428192728908994079699970586764692911511001868658896235080857918251078167195772922129624689311729292170893364234799638178652530252462756578772463329195005775420405092669429816563273314186728549545810816910909429191363699349403619552406400435308323441020078634638182592420507477684805718486857668674011806941362541454359578627487792332653800318442851466385960696310457427380667573803250265912778910890416199331124975056666584027548385784628559480032400850380690254959717407635295976237152619321393929366891583727526374645576021677794171990661739515393178491770816899002682987932964501470823957951561289685250442788127160322674506455277459669076768002030448272409715572714306725904372155352375124199122904158236338208525413527194218169516142103574454122671096710726349216544852433928854316391809403877674106446672364745205061187010769318103414081867111134361459331625332262985534356123294774873710452090047447219622213304040292222883061121207964455822933434367894886348897929046431708376518452261583446841121271175400347325064196256087675821251263232750996914788511545683794595002974639963118667366892233672503949963218419565298241595384985522349031061295034741314520338687014229467238784083601273725655988308928660106373383942755170808386971741385860693442959177670084942776513893962653275792220697824894292234350832253788712406653991716848603846534617553060687958522792759712325093170178755112890250958844041653599610423307824352715643322157517010370326893089097032596311214168567436263546152429663148413370305081998237035544361163230554044567787992316311126693156817445422814460300085436955574579807998045575518283534473608918321117354729119121854458467028796930100665517946314992308884744983918875320814434576443771662540444478974516456542884100926591834146415654336674444682299541605889183355634110614604782918745863844566420395651142118180811041125109699553600712138911301286310769384274246861248342400251626120862052457288157418403663284316786259951642875850917586618194984378516316668885542813509136994324578433968803829192705429911780772529228936336656572988803734652799311603090231916564284884870030638082251209881579674547936277449934349629451086479226166015925140384185431078617994737891577773688636087074404296815324114196324918792636629727398232092839294503732026568987280653046337333287204266505367153724414530727923079353005014549428993895511297218073787595352940325191885442788119244721518483483096584652127271003817401052312909915907461313174972653121369927455269413155084851890371960128337500904270390443401758321135029788591582522204497950963633279005517637761615249909885212005581041757663161466328884708868560069508787759045080515873634616593089826668503894820255521838671347115017257134767686198533046324)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [207956494163115057177351858,256318840168560767624074937,170479054065729989337863868,2099734921489790084086098974564,2954678052757723036,2733434475017242676352690313117,198286415825928889567434751]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 28497222005806014648397192705611642402081229881044803494654237198392866148420705761042476026148622038091492761687209477264930971821917850559948601996269765013138848822903387071524142662741953730049738274720194320154367283789949316502066699144262646473181628574959529122205693552762133263051542442649593935996495051241561803067059738501525135395756831687703887854921309266266716164677331363537469869435274345119714471674333078187200580888509564916441291235543356137458532326636474701127496287445239118252228903061943057214175860557362160930476455354443329918159622067062787468318061848130238069958845358797857015432756252708318675329589696342134165534277363784671068392271133003088460828532456328130532796385355516812202589117228319162668987868033433292436953106950175889455289055339628605553742341697811592904243846196343158302590209953718239930185182470664234818027590436176608295181477211519944400283588704268747165723908050126251627825925721822529390925348706138981047417916664566794942737088279158732306724883818380510561769617844968896808039055763311255137061020988740320842789668487091553598835956068216755972695514746393867009320334249611315127392919922849252141051873945515562912352109054309945604619157140940776705442435181750900165259373612003750991985083166240210877755846147018433556629283906456607696912824665578056496886956227989346880590140036654557825072566166228357641124979320939788941171526834507497470962044227595317566796802837602609214061262116120404095349470619698168068196038459109754402901148793851507209049240489077415386800885352932433240044027807042806751943005575447032831813739107866872840730171757855026096428034965066299195720179367994719867610870536839524254092870277864952174995944562485125016784336578883651715388042449640959525940239654699245836168979249155928415001276768677239341037737581203981201421782155557061857688324516270172647417939723097994671792080058777812970056551856464357697166849154777914172847436091205549957612979449047311356459964908746070446011181946415271836079107587518567800333435046447342919170833421383612447106146788938278025222533347703792813910344682462384418088421995328176159020290342480138535952419763982662529622486539117477639662950876396534791547745819566749336283074173690133500885168045157682772487320920167252959972268870377051091029494424292280783549833987435752432309345939411825523484146992313031495402026179087150026438959964558467462046041581786519954295002870585191869560036683714835753629741173426224006084982308839838804686626063233501413895737631019748171773596676437407713544631012624056112761786768719620821112696800560208191284307326739721543036158523097361039969112301218272647072031970136658690933594123864731416947944049894888823039959279878514745920791281650499278838)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [18905355018842453605316711403935752,360678473259117,206749634649197813027919982,154209028416902940481839557701459138672,280501046342057637718972532,23771499086897265742709962481916029,353022426779930197186762878,286549660098980291440990335,204332668399610108194773279,2149262194615336158080952228158,34387775600071856019776,34387775582479133104450,2954671453538408777,140911798956817055043911854643973773790,280495733103279467812641277,20122289738696578573105291175057919]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 332649849457198510680364497161158547437211780092425994118880469650822849040813350904413463281908111857443317591261859593016078921485966229199461322326832106274175349313680613747321565890025608355524285965493944563311343561188441025416052358158076759857721676486228125326748529181100094525512369091785513098192347679080096046450163929113196756705259934341088835756872100381867839374031130703111754314989479417835543333900075754186188385613611214903300775140207024993960199435560387497113439586268237007002021637264116713158166424185087179858855153385374437850486199951048287897763689595957156243929495735157720727733304784369503673585171333678942285831881428494838072582595161802418232321642447983564070830487960331523328015024564330006788811891130552436490729309383387367046747717541069214520939086980010762788332688289397841023545101002741253872869076660239989932315900706979944605183121356948079142949052451514409043733428852972921663799032228625494597825914013934780900993504056094798187913369169426211197356688252424675215430765763738568275466781677324303026806742786095804015546402081446266286132141395045670272849038772045776873208521797184643855084379421297952025686623644435504750001864130212502466653740795597438893997870838819469373617740129586280811454434226231395378078607850897974343852866990259531668716322617948045141833140128348426973082086514602455734071334321556000930556749899781318688233220813656569552382261454018577014182350655340954427181374281806670841473823118323147839229859631234542040415886679718862673460042733214554366596610578055574149789211170299303686154568862572246892082531635877380305929235282256794969953239144153514802143666902282537887684211505246487441051772825558370326821098668918058356204545634033223470445558481998907881707390907977450044067355224582454145669974276214190798091325993900305566462340838602991522685851208166334942479924298163073446158821716283703497596021956276632541329062702785242132025596156165622351697306186442153087044292733853517361092696275033742592143676216605585287638147987827727520077351707512063354340378449826761025559218598813439856736861277328000914714047152397651522368073598634328895337303961036577296970886372553628395075394072078819138862655914282891723249382089050490660425832991834189191820591955240068405129220929407727301355589802787164192688637165648841776019460682279529506867409988711511702107544924808470123801116229093712697526673256369410567535264291441117332296693474805950746290561647393057551457277051189774024452806157040083614370831026671077100803146148863495417843240717455504268719659509362423257235507673351170248263566346260327807363855295704419632244029646730327413201745088813859943133895540584510592626388178152965615625042250171130247930029321704800709962953303810785404)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [697484492024201517645053089033973736006470773055707717,144234949887731516379388259675679677134,44028058349,3099864726645715233323979266799,4612231404382378737,2149258567837787242218329398033,55177976376245344492722273887372197214147750091563,2149268239244344159260048546686,230928151041490396522044287,28189471560480493853569,18905355018842601124970987715353510,144234300929862047024784580731543542729,3909592908510157770,230930512512997396968725451,1698891637229563732826304413725002035649500,262359484355582826513751013,46605617385552888314557876474871090304564374935640697895377919]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 5679644145106853162154031002998013977121843215463069791227331696658350474105210877778169302970216873891035037745814222785375437728564866679322660413104026635682145830586823068979652284987441119633908610877096574570606453117802163103902548555762520346116945795927321019498631695932330884458711768151097572264130445267987778125910803855376876546103783026451791273558148721930416949298060223585995999056503889433735205123788735102041469975083344041308319590349189328762517931995264307849006565484146425463556830320456477752348286405134171686249198678616996791671694955898648198756700292640260274805262595535081381059610608977014898954305573013144794005773146982789436251448981206651314742812469967216893404122158721813798308863615640800060612872455261309168317522118243238261323056313157188533371042134443366515809377784848036854619051591897079797453045413422267243183600123300197779245179766354588025618173233206466072871889807485156349547418262500100951800982950687110481704891378094811175873988067625614094700642051099063123577926627460749579319122184472083213574965729213088080990534207034011382678522335551185150190710715295963221412709467064829433127659723377108500758569879874775524725050292289121947570827424180155382560826933701114133400156090170317686415954279827114989595532473828602403517607268308187270510563567450213018197115547821134184107309533242003261731852012496338518325709342464170971850099905632496452962147771624719501996860124810818784779421498738669099726413127970652361023484763120209771034915993139976641162619735156046723222567042080468437335519268564806182282963053393651332355611703981880770707932805261527809986094038232979564006725634316497072922917515890615102064956780731974556253837892941123755108655405797018685993357546998141134028175839676605041367033905981050001547664668512904540428660579644433181666159930624210198024535327227060550464600430697389202307603341912111055972513752185342844182233257427615419974737751655625311668213936052842958643347082189628198092297663791245823827156541659250094642228500577810312791707131956172426486668700216053740003396678594617625660169487577206241248191284396110950338393767697809241473742226096273562659664036671608960352389303960396943240094615049468430147242238198998375679103789918531330913913881533204298115256553259999543491353476653515406035482470132338164090842623330740444142197020153208424782712447317383613303798887370288199733854338505011151739661395777804612926783864446485986543839771240332236393286741186443961250200454352936537846063268523189575147269748067988337932451925805576094747323363007801260533310094844367265140750303943822161705014966020476235467531799301424184817054062334861440219294461031382709079508294845539253453783629083629091161460)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [3909496152563047685,31879306794773586435405,2139368348069081531141526281727]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 749154733663816553426206768152808845620308097310302310684133301425671996985860370765065992964553968412312524137521165114203289033655104638989290616698289041431740152487787564688331708507206533195819667535327563374053203192323872417295663864687397482462879161239736013066013994180624437391753711720072212231788863370985020338002455346882310888157174020770494600719876595113640775143998674849589364865821839592715869254410228298687141467906772230121748387450107977902470122149537648699517715024773202316377792999280805378045190521154233641253220764359534299481689593658751442004573268376078184144153144994466358598589882096678131201415276743473760294070666278609598557980726656032042624138422465624407385280722418832070792507204301253740514038838558112718319614669108935660756741572926476683965379017091076028826877912944642586554187958405346497080999333560748776465283433043330392684835252479791773757984812341195257910834958435031913434820305948316606362412941628073827058960304532124799204522602053201114773461912207465064301728003889166059468603456790613860941031760755042846495656529476488650494968090823311486963381161865439442054813134238794824582630505676693325826493471352983852605434532907005321221378301602448347870459700342212467106160731693527010242585070952207266010463363505809528140875776762064747158018782555881588037871875935556843207411422054224148718087993516679925986429021885178183209405418645015548658437891904385512546209949692288659902178490030867442532479407005514524805109834053402252201093124114928377499212645392767004811622947501488624354454382817834632868518945940926659990848987423075170089193352721306526713784875431156731458972175102547667161323490776952792623980989629921453369384794990275369872995433148133883807743477266386487591810268853249592801057153515993058198249165280893451633610601965521206265703410418315637287641342239297290891989278539317978634264099924680260214540453282276683396245770032825981683642288971956507149101535750103106750010379433653051216032281003745726113792625578331803153104941028368664562660125850283091355010733392099487404549026111423075124000708154105269162657605478242575989790562351774437455324434154977085326003398165432261756908068339605999208622295194888692886498602126282806767701935428677747972326374792738280494245387321676207718939115334972424175631003302493951943259196124606033761591231422106099364967523434814735815210297365629837334764062195944585347074139979757126294133353766385412253317088594259709145489813975733663756059502400246720015459932563543469050906540686517723423731581378914662738033901756701933341609088659794634557835144990030815151229807101943804602693415147171656845487992419434187082475400357082018488006196866256604332)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [371676005457411,290168910781856546640387588,207960036370417323854749191,3170624308091608613,3026729025025662527,2624553788264548915871349890626,336488411979576,3026735646795620159,32027168942547522608970,336489217449866,477229121724359,154204403472848461747073605345249386447,281706282092257395348266999,383445953621657971018350105896472812648702844018092441753999171583]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 190243562728533573842512551348903440388931287016329799724853794747613432500045267813538375134751862452334184545638297420236356551507970440465521809392101429634561487936601919155756263247672178148603649638608003098839031954156477017256217328197754686845410054770475342989544911958711245101366483585028330730332891375600043547566502776337871044630304530091826692088906173993334664608015090210596742333227083121557674703270195942922027405063334816084953831615761689382664515406402181364700461787449917600749303877753218462901073580832005656892257057285930970878573697541448830974063279916151170335112138789942994310610455489813748937475287003888366105453766651564101485422623273597200688480193979515259863729167609202779578802643752991787329860275426317419711779670901282637045602466692798987083794421745035873854431453867212326607094839733352700620039714557707825885908196139601385746137095410427332944648977017051637746144268387163932974653331887629776202181142860381664880059041390899875912283474498530134637077209043032031272390033004770539915593473368805919524928116067649890307960808628383056600204545102366467638554598618936199554709496704361714645871412418986918991156885599042785134487241027098068999737614065861251057537354377289523040697646632664754384398918854769775962539642512268246672687351328054611279722115277942206994060243823618917304928701465930823946262691732263302071636190822867974634272798062165607426926341135397306499849280647142789899077554103127657972322963022473323600637170227858103654538933023139593246563239098938771158653977612026086540334983212873098128902894990797696330379370070838548767624440057141443196631328139230725829488827375287959610196524911724401574829281317561555908853100405683641193004379735156950264794341533295461445019070408458302220811913785685041297533798776649522147717787879327442355088614172137997327169348085719671019866724415795734307031411929662305254343008432221872400919298916537992970257658112717539276131564078568518956793720846915348943431484196865638015466181617524114333140537245664039410360565274787957013042343251632802360396331411109555633351366441801642700815162571644126959614648859623270815339696754587941717227309109894454913392756031771263537747368060088153236976112746771221325316158989059725643758536100042777576481323422617696526303512960093345784969847186809238808494983327954956840926600251263632021167968506665961786692233210342548961930807615442484383892746731374974926004685700254713218946178521307569939446474678860596931079224089808376350794146868437414107709034761796752228851507745631748270457048669786792523597816104033910242795628006156889288962430681336474324775134068648345333326184489437692257745504851014145070388241984330453634250893478813074232071042997774663581328434265682964)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [14605038523247149596515739094901021,4645201,418130,281713513449980717596729684,37783417958417406124374,48362493453222733026746723,713116332674389498793436701036,4630221632965206381,4708356151793162326152604058192153256583440081877329043948,84776729959800487848839910118047269162681219998207]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2453165822876696032922362829793481791107125448012806742006057231286071672066000896493526686372401869692192058221924598050687719202214238828220045708606033741884768317005602699114657256186653843836558511227738881127971344714642082281430413894593169823629476826726000761974728286604704258658889139531973399706897440177469224681793848608505988172051690147983625066030979508900630272515635070956501319333762764026506679880456202119046460506165150850375972004343700563320482984209328245574495281769286633418673265644121567387937178221114555641989065535817610393914273011024498016573036758718520584892081815735648098856370355349805177749385392145732592933135033360501293441514244268575488128494248816091102036148076774236017813485341221432023386856917598575490469790978719612933676848145262314188544537976766634966667192832530131375953214751449664366871459278406792038385316225568853961487780331970182022653913630273097161948564003298736828781959063402591810804418395073469379759596680049450976286773549064645382121758718298373933817698346357287336084565280214330819151013473380528221942880325604147756840568047561069466499443822265943384385022317015276880742811015451099832912080211005934011847883048491354696806578114596900612282134231683337394447036068448603148722265722572325248397742193077417273164283917773236394840952673377121378850272291461420634790027736380395593779612765918336395242164062461206101997020495757838474174694465153167516681411088184680940834309375660782701814859228296283307005321614786823721548109902427675097776448329634333628086781173062357128871411658965378718734160567211794149068690796700754981991075065860791529184668036349794203226006886858777485139676415705969314799937408295907382813467004977766221209264713532993947013840909954591583445333790595932421327054411663157752034676568036331946554591457007739903006901303363669535986977558877837717013471956814995743308968817565751359372295131344668263869543146222442125763805963600306763893685520037154569297198750455913563345638705858956680969177666067184527840600678950824253029486196887995590931502409295753770076992781107469987119476604224298579623873416635586530028188808026503884036598240750298311485302133892332770591110859335098977613091448407840091984852197319687225636309765217429916173572654261913214343735141216015373034938814186934596890006221098600924310823804661044529327583646068542171645097213670643429782066627327638654351378861561357356396536356362111658137891018530021284294187568204283695037368768357687638933382657567961165225426608311298493253782298123446285809098187804212427276208910064749666048176605015553486147072860822357744390122907151106449272931901831983523730207021698653705640433954215907097220791387574621936265413545751213533357491716061)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [4179848477699531395,4179742907939644036,3170886020317340296,653384684408971393045175466739438182359824,371676001526662,267204633141663604763288456,354083278283666,649584871986838382646546006700380724624840683541390248,46606524661824097836382485023048736243296733447101027631391680,357113059988456629964192826170064824919097571062827953531337729023]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 468855993454237972758955725061143146097635684770067511133688603243141055664554837469559062834529220215522870267247422987003144165863836120183801143389100222771348384742966654900035089920242887756015437736793679227160376454056617149770304443798780884360324598687390222534746587976539666320685812529142743236692203786680424831103618722596014579631358057484637121349217164462320794704497020205926852587306483714668366410624668045289940422166553156890555065695415389523692391646066021828876492448444512070648300091156885677487558144367462100923502598906170333635605105983482616985038326796005376958743322174721210699702519616044735118021431242203710348225726008492393896110573309272704953061282583118662409686790364360793788123438256199992165518524240460267827429933641694067431600490445485078870654462617285310831129339940033858881103413930617957050544798569588775903652353215990925804886745394856180537109641870104118371766357877062907883233303162280014909435987127933553735647659900210251257739248145762331575800374408105298751645870715395432313996841358728001084859292921860224787706430715701634412132992198078307290928821572081382884185540695056836660480128114321224783917939121993513583331707777012851760780017980580129448454106020811445090782795812817214170582236206722900626332986378865711188001035144652773696900039123400520925115644830813548654990227934075527045164139496447038649270663618372478791065298292871733471193840255169375060470331086698105034216170039832317664490321863501748525270193283540992482354463461282923756602427294469931175482566301234897769378156619667355314427255943271127832583491786998959551277815958719712105864132762907628623505926019837533788392469054071406712624412653361048279791313904121858011076695982878156262586350135457124692276729776168703014357622173851320536570669169383082341278074167856287987938376954649532339179084582781904049327291215851553907416944669017195205686967838942978166154170535656956165612265815122672773869699219683799014643910744642768337113173268275350459343098646198215339956883412148679617722465704423669941911240513283710077697446685766739249276142860631298513893885042577500040520362670163346879382868799682564822216288255416348561636069484962200090471682068955508074686214216557458225639229854012078803623807675740679016195779900214368707001851638443617141171364796272988289713392257397570388707210710395534054013034119956071334479858664572162392819273671610590856605095460459398582241601410487367136550433474004144383744260123442651908538343775923579879389924088236292000367025496200979268163388285500075415149187665660440693717650587266618735887217479526260935673336095854328946551706238676716606794752333732001842561485259976289075659424008398861305875008509)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [281711742562707975181329470,262365977663539966734722112,144237546194635256729775991435292370118,310725962089332906142491848,45366306202,143570336048318368264172665173254661552,112332423372933307840870834814512326071,43391839367767133715868190831138680227554085410161872160843256,1980887840834307303679661499900,2188910130665916484309570971135]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 35146053038664541868331702447803972332905786864960502953546189497914456510405617566180408499945865975677247283148972688276995045462937077502529411335778881998072378896999479631554198967169614394981151466631355813196857976690388145246103295828109011111372536747975318449805628570787144839174770300639678876809475601398336520159480670491695048668499481728683531147281034433564603193814636356386350941031426959771130602175556758742559690260303710586557108807332551559492114473441918815895853862772716653629641242427706719104511821750948315035660889272333588421383363707171527997107989049493309448857438186883414246864051372014942647873607865961744108195595045360069539685561163258138963270826078126135816429409756956285233332696547981963038695373254442672895189311405909103742689891901962086814894136942725034684428798438300864636347695140138056777081667998246388878151607868076713612510602605652975957579908219592135304198917613523124231520866607286095327022260577126173278320618744988549356332216144885036545326612492791759722738542738016653252123153556327158188974547988170728267051755406691490694799273463268742639127586306892571683191042326060260585804021759222469318776317133992274164066463873604755555616501541497404362430414541903706537265780757649234410745156444555801780921828643806508576810356995252192553418883917391804051695508067025597125767269223522132294883466114032555674700801767688570277858141948619766718250152470034204559037392488426754506075292034986114789738327520817003059055489669622980868388656988815965323942164620641250652350650252737909311580525021205297449475225817441728886462287373027982388564285114057528147491969793362711568080226020061127547697430143179559268533828329581139654458633208298221151406476700127961692757193839766159676227840114946961001158986566606324515574388102735613827010870513686758020996828729655564649840451686415094864591807470741806508605497933269177939876876084851576043194726993596292089107527814744306960406644942653057954471773906256982403816354509062677010904888766082603818475879679808588514264708265702501646760032960690166176996943083494114783027825186661596471457665565358913679459915863326313572317326849298993655223890940408529222577094877074493604869921698949506405896380351288351573975176585560773081052617515255762979335073811287822315582586527148088288286767403652277233261579375258804210167164007179779184353074928559438915443777330095992378181474944698427363919401535792674701702491769453149389318372195300075417283668718399644049406656207321373937483276763435666508444083043311195435891995337142492861812016178602352249321962544923109950848028532325599622580188091847877324787835733779698518865406689500206216026531582743817073827184444154616815665952180539152)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [57987622831,27304226016517759887309,31642539890087407638037921054353375,207378472222037493187776808222670972900,2297829508800870668039795042302,241807597812152742778660863]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 114003886647136143460614985188041353080134147984459424778311893175990723017908709203809600309156936485012825905183374343893690228223298901666457863254699178210752787323327385584778137372278629167087843415087703399907374011032305489752642169318815502015065471283089161779176986463458308759540792684868988866164142351020511983316525937366485201854785880196487648109096642380159910766142078720872259943860134893710625384917119192540273247621283993202865774701494245888358916461670058998223823449856284005556923292463805240945001165057976305343976389926155745519188868023021616938681928004279714323195111794615112908424871485160424451047305403429236213004943066266047226015637949731626259419466129296951310173632162216960751526808762966841942126321369458531280365265628095949199148186343978531680387514187727159589050574017017496724669031892273094603695328457711044281247576434259679943529066856747610069450186983658738478590638798661373523476254465559664088150803480842276541640128119513248192638770790440820070537221037637052068009618962513093022886766759061634311714651134189882046324592988238892311127746408901329504579418080454547796010397946454013072404247406154827950697566309908743368943048872844071053952536083270054239398611781668962709299354224975743540034928509395474183403209444061804866344880121512714242409022242195785497911183049524820541561461442750967323258534855032462198953857766493247492302642561568756051376332106358611154547833457273798849675068625012451154739695622504441786487653188344099837202217130923376491678264025651793560844095958238916140690040798914505258457041261056145970337305625285832252807471061802100531595203300982509292710556000823377603767262812059534297081440155698901495316835054972291429748384824167801601246580387130757019340712009853169605733081759018881784246488135074857298737371368030440882671387594870884364623367664545064772717331246722607328087950128760327571529798703751379655805444236350815500920306328385520000394583791836251992140279749930503268325763514657720394237161621131409574868692869796012530972130277195484363669227355682889591737004548972232235718004709519454570019108885747690710583871466427634689746320056199616855947342334214357103809368408295465233656921536880786938252647303108701071410080302705501589933030768058912537523752052200048896514313203782960731737424173574982448042811337596842496363246177006291874888135067997710520369935752800585590217829315035612614757718396610752054620540481232965123097294151633123104179563165596207666571036137600302762665972230305084141230786604658203186729088142029872339568785811946322296007357950317221014673426384889449285714307447603794240967413005094726275895106175578533964198478130735126043171837)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [31288920883831541262534,257526141467496881177553112,45370894847]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 790748365414719497482785146951675060665787637083380036701000373953631700648251566004765557677574717738978145286528642878177164097252452336922792120229690471890583467388404557405236338412311864572721896986553025262250973447636809041213100383088571210234158677429228107258114402328893887400802503150725861377532531047145365629651873747397584795998794287859436071838336582208909294075044922325239820356176587051214022262983584470174094956334011268815220049822725211727499432905158192215183489637906727696712976433139544951998748529549172905701590947347400929967266721001714590450653633103926973598712971810151132958447612252146368915502286743939551932155624043865313684077353963217810755671600995351084029676291332132176960957260753777489598840584348527724357817128512196268502762909878828792493893724717102553679213183202551546228302887758868696887415732843394236997998239593732310825896585267053093044910778242689487851993980362228343264586608203755727729611342778887750352618701378301044525382284735070081171743849951141894084434236746169271071310456166430461261573566455586784077224387298826269080402561636570597301902466736030780400649708826206079321645805377098172198180078127635860779089900115405305842719642614230502407314115932366731386497997375556049387790598915435120074616210105129249069198763879579764780829257033764686798146431983160843844328279716729449964501096364890408126432781393245805021900515821469433829393562954690361782597478014233096410904242362043678521295962844802168713685682710396846351105051537685061748111043849693555281217099013749783804487553759786382607626358737692849535528466088184667805572888929476566322839499049441390532489033571464257118796580184133902465477536718218604915235395354927640959220940139580703023875059364003345903117533389555212874161961441923092048155007915310576135790701022607236811158786694546061348512205740895279970826453599419963331761476362153110225660629405449133588701288645809590506232077729669367433827675804147359851107456525951138869322695109255761326898562885285530039765156352714790937018722050422736225551886861482698969364172554471720437102505314406765688230985953578668924379741047212032212336340668369340177857640619462963766064390326695692873889111994931010061657666627322497131169523937857533698402808707851069951186720293050471559001740359740034802858863907534926460082417197653882126001088202065110304786149234912658594445008674494604832307953146802876297364357976557396824839897125801440383755989489110917314359688334681070029805633238308267452900682951686569129111814759689760935867286860016983820048350326402028927928100552068376459454025514350825683295973132235329684484510211078640960478013581595317029340151926338496565269045268975073)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [36750094043318670551576,251486531163104592968182531,5565252,1338181,31879306810159229234121,43980226805133649046483,34979224540866002054102,1981982640404088230442485192206763290422261,745380825065597638489327462571052533475704954675850239]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 979116755188790575969554461490165431563587950318739051948063970432996317448174396652303188942036181410196374415298799814832183364077352497522067820273141866228111038713605460450216604375550591140647601161836724450757836716830517784175515644294214348769793955044116032380377003442476473974215130064615435990144902847215794731047331768422044507485081804234571467135424201588960941798895957629778320378596532965337616165418927744759492547886793201790630249755449846120146968949501178689769499091658112144948443159138869246446915469061859152783585607397178863145204709677861271227930415056948408475940562198589123903434508627840525802853695477637429059672800500843675489571996796183809679326195076059157277985598337235503662185413425275340074859407202639651278692046900001674816411895134118109668483946082822769636107193001924889221860159354603670535800653871622060903829056689822810237458521730671747867869778557936150633509612567965005674470975763960636786899344759100323139885244679444125141432034657524079424680863155227457196844210236899085826666550148272158359312141461927166712821653604812587090777543006390581170929988324878423756809124723267841289802571800399234009523607563314531004705915552620807681337758111322114500384517586616899157159880173663346604582157373251784863987402510889511722216446959186759710496632975197799994298535700358984490250928204540340455507146707569320875949097633317328622005198723102474712750585740659190559440376502468368304712512817559137641458085978881652871720247860297902604116296057940836669965022213020191065495920840754013675969996722681900945775874936579015702325493727507067810125005773933951633334370279601189943783938594354392259552970638928299830146977411259496946934834840155374165554878332682185371456894206311822019894533931124202542207148017283989653410870375408631476892429256747425576235271126142665485200387901752622539574840157126622162798481272499248026045026912451144125949751030741178994416729879682301560555630250292355227081223407852705885031200453500123306064069987060114689201295428808150859008822943243026560986256994873156567460474881864414560505271703170458518982029579618926651752591697716634943033271495849636506031850347508411089218583075242550686758291174003993287293265533149807082575317089682831389977164635754257931252502361157279704815360542258213277504288358338140116611414745759510505183830419697623938061270430970965195960006768019516660506220321635413522783630954693225333636276532216300910287358823505790416226175698033915295526327674834439200272503348118320812900041182743232290206943771637160093160938606121490280020506423503426146438229153225301171042292474790992405156687243673104625066079683368599158435940327354406080072648013622805474)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [18905345162476149983989558071847943,3891516941378317523,261149968150070430375537932,471495827981794439646965011,1622644456392069712996403970310515380612381,349405685466722126675864870,3333066190339403105,1176106254803569178080865163572377955757567]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 18753129022137875847256267762636062629413499779111689277826927364860550963868338285171755273445783337205785708381415568598816960079952721915417441478029838937345244832666642641460302464510077510963239484562602658296867284980388563073616692811105334155731322635799213178068057318329763743410105015164581054021433471583453249887373696071547869211207857309180127899974140641387494947176865244559750223504429020400537141526219474060735038183677041369307936894404479918255267587813753908642568623206935457433955806065716631034687216648353135237063609670678326434420000065455327882134755797410661117191240709543873094048334990640364094253253515579084267680940923412073290563945585639922289646763213110980941446913326785266613821871251686205084309845448023290052775050949991664516046660339122172977472663873893025388727126971100775516483725995263213616493019714165812539560582258103972119974856636499558677259287011390833476662704289039489825601639302350181509690822611224749975065763691712235962275969729591491153244736892501471522842058786914460776832463901108652447219983272767265746377822824624498533685129163784713852051837298581809973479908331918784639162420306394096910722151810774992916661432785864293385282076803508846621038906075390833094612445452418023041731696755070523854166251047162081585191457725701933279082593667029408916494957926330661584807445588969329803984437014812539254814079621132069981877332710181627125383589778557685085459772343420456016107396251812811382624903416998755156151446164331211936041430835185220770002501359292261718917945497386394259959251093786368079770448772989548562157852865725241058218193956232491487296666607912547793901783271835123209301408285107317305232900731917277770379131607415672875934061881965159462513012209276788117351425436288104900225622546494783104313529388345378995629191222661766141387516373553410020831384161746488788408939566319646415713164513403107389340282816109997531930230280418332345006409249780500420903913270664449147017286670458206857273326593749929995439413393525902164062289379682086140885349698532220309498182285759437015862147299563973269897442375878860132842539758019968144861985982915689304239223842504128153750952351530753784010027362182915319656285546225322127225186517574734211689130089803436733111121391757887860754121091747565303760014397613582952910605707050249256489324273556002284516246683120239565457542912672960297858956434682110535729217674717848595357976548021888947228279140208329458787934689125206519720691781119035033993402499231659104643763143542762513222645314539793446777445063448418359286393101589993006637884952711249429744097557408549488886336225980710790280105245071057133750104949755633056034999323890787049553390638448461186030044720531837)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [57987460917,360678473133987,510217423220728,1842265156934897275991297159163,1312195273439739861743742378985627075506175]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 63566054539290835654470651767962673695206894839432939275287831255117718781094452735164329047928541992856206265396476791022632213349377788451240302771521461982461030499038748594822719237094915356538334269461686596494204900870677863072217440287435647408484840752779872786029190242635777592958395980452960120657149067982481514487738883919149255667027241003268633285937056608768629293379816199976856447485655646392996394276693667269612377158004724077198622582230780542407245754144538415957885988920453549184649858932908217466177509238734956006524543613875993248699924777035373544959025078969687664634560107903039609806063644161530497685002047625358900802357674554630914387312386311439977454293945179234805054297919872691111220712440929679514884319533403120799959371841301505779547789382792843029794736868956821480796711188714880325431267751863698660154080077850222839282382726329439545352196394943120809958675693669620027233366108050440631933569492395603209269487639034361237389408191105591474527519236372807674039302786307408648860580637326224613105509787708930563376284474515196751969142638396673953153344262355718603309441259305557716453155834804948187177960395999121370781309486385773995805068594847493297804417380332413419309671988379428611970301421559095177942596072942718001409776348470081043834379626849087793477190247635259788458392309329499901091389027201071698481307699214402007530515728021473220817216176160497946374900770173218490703012780230219811855334623937801542442428948147104317422219227167153527414072595137211421714123860226404781404913433346753463158033268866626338785284575505849870993131411372536547735366528021459109381007136795179140585703937165497024497967442421298506910437008398167344010215938362345678251874989566025886955854515560779420594549292313905032858437369788233313917058642439443788633339947288781221159847289198164289500183576923554192050572053357663028076322551466579471576423782869579107857916553525139534946413792761638497432544595204156333470308000125811655672450250665839580063489002213077910188888509960888734432177117942225639841047036477919625264488475959547554871444265384823443895632870989896276400697524759215656094389860556829927903671022252801232103730726350146166895671901621798012439224821127135140873336858904298290147391697277978972760126343329917800459944786768474945840505365506399879792382407657205623286821689139755205739685066441562335914373647399039581601198787317340748239929880037300131818549373822467185711866997478907203133896645827742104242757810741087534885744104595452792396662604270147822393073146878318989060044081239052583839631449903642150923489417973142921968444177082709275994287298124489390404039762137615695740476193047463350616568964885103466514184)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [5402868,4468081055292518652,280498094502691486799556927,53129955985275685761382,9634929281215466209137858541843898714437087743]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 994782194317846688400693108151160804160184948931194005802723706498569812934120275727285339803796016145268179347361859090247260450986733825179645168296066170134232698811533459828730772585607134276603913461518304570227805673387544178630011374242906915479293698960968525938804792803221044658500578437330774666237612711894344214936136537720805328719816812175712734752424021794782828959317437395700300505421705923117189423237024409866528418170382812492522079910362728230877105906440852200286592216046350283239543639865236427548607826384294943298392613554048445213409493325361606967138376508874642585724631778983501495346485901352905389499704088051793642786393835904197727681968011200581448084196941856739543185153213480799290347902304123027823304139180070630950390972751315629526539685918507099481857277877630653883578824870373017644119896352015348884561894653495350768622752720855414889706771059863608854036274686147405650109042556665114606627631908606877464236640276414519063792948283556268329228064093240264078887816649692619403111620475533331096605064405213975200407657729812258630371199637414841623755484440465845201669677573857493335516480452874463487273245494520535785192736813013789880324450560891383044914961497178586472782977807249958575665820837388525751528385228733763025340509174387132868438593700017771965899652513020125194879683679116852186052702292419871955307038921379696855443085504517521639040934872592780566502170599230623580048204033070110025172717085780643258864941846962894057099959624415501495209984607576778674076771533060587628386576237787188234203165489810800887195671139519145831994909024147692288771391349633836962844659352638775231980064850052226721480820765782698901189138450260050058595001207020278342145462721546598035547957522571396501106118445029617067043450722365227146005503588113846141567868937824647247760000732617187699806734239302341854421852843653399542588102609041765399490749556827438041285916048219244104796395000693832832222531473825115213487080980644176114024390285013559300603873919747092821172252644815190819257659879901336707114929516564464338823111080079003037058785593468975207385212176985689033080131029326827525092574731510277195996269138596243695516160331453283374993772000781662354472367079588156235699860929933948143947089651109008117383348541827235557126234452277187533608851128673058390565143730923029848534404290912161459519589824344970195930794159926361486915839288989938253012170423572459428129562757908630552879735980703456907850394767116190304084506463775760844734349022370840363604027678771746062589886893500980451227789830642036421713313464429767206294449876800694067510857210300449637310871023720908243358634591549654432273772583113610773511743783617714335822604946513748)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2594374666853872150,4630212836873237038,501425626313447,7107510,18824225419115834712830653240767433,154206756232362485193359032386674029567]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 683691111005205340915299540183265331022080075765539971955504777929361225739369826134280310516294589981042889103414279089968369361506826852723327399040867146513714072288421983272183017140858284306783704675541019720606338551558976441336696430704487121511760685588936285211775574298554430759286102005496796895961193955711018927272238607336277877901864256156767896811346182302958715399588346402004772367637325012074816455252367796561323156180146763424561221970385072595905201485895534043717143414124886503102421552078700722396990142578224644526524517006746452557570853366826299747229228135685334553524533319425750543918004995538757869344031003976052720593072460987902463657050773712248787590341767395374210822634542897099142844773935052587522658330687674456884406073753812624687399011171565826043937031904214461359163159772282568756567302837334054095094509860984031737415894870280401419261571663002919941468503625446426558057140247014610740020999799952984373728716018923461099844151374775488022398901443642274128566691873556931728298453470358943009558057032367236507840103322396406723953658462508804520397998511513283189053385536288933070738442895080347867744210790901093318506062297943114712827870822833791611668298503498247909568746444231263024554485268715077658936369725117596942686843016544963427614504783741161873009029462344218763406484512716962910033318390699082141714585042690342282288403979514742325417036813384065044137615337734793433884730706998990587925006398805083257354900571451504298064492415520909940615386612516358134986499029894941698000530672381512419633119560007906787785806026558287920860884207462101469463295529524118966206399117779496107910542845732237545537813933683799896063240125269989815941616000263499924846935296131114500111491885231582916471203632005583475253611001073939717508497060227468009994329155208597569686600659001071681764655501359733587485055107887289947236924388973477095511608066721413489519153177184422625669494776965676182812299111906831840783175284571895536431219974908215673446123092753961672864510919414980446420710316553640710523300854075956628048894951003515512371048813097492696913767164300386966224483187786732507385820770859465136376930029053021365616212534705449916665506358974338703592892285495883500706233927092561766962233597357243116192846426554248493943236161393296836934533809792239001257637581572988415796692651042755270159851418401000648097386241792590805675592092413559920018653307338367209965895725270269654079909433665659645020941441704485024702642035462023570647362483118264493766048478806579673325344113213064689913018646857105239065560276878310640305154040132919817042764897060214033861129533633876853599783121677711885214895207051360696092136874349615635537103353542245284)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [6616264,2389193,7632154,5797196,5698894,1865068,4519423]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 21095166871133672735299721899243600050527979451395825757668148332085435119076989944878782765195631578684274800791533948285124526942187186899190109312354756395898376232408354788988234732989315026085846361853878098584891663728703349907675773938131354471441498779629917422995313473164401416359184310567114475983637003217988150975645650341109005937168294533305825272180420313321602630529337494568895062072846122913898040469820578597922397368939636765999051516839777888109864392653394538780020287601096310177752580007520131462509134715757138096806680649064185222993916238368416610409587949226832111101891932099843757197029669096758685788473484751937081891457277115288426215022228087165952770640524398779038001683415872782336860860677434765197047304698376284876872947654764948135408533506849319317199918134187776554402746036910234055707003994769803475727989057390914306115085172877423997757967181145941371415300457697495440047503674437668851798756517845043429910896172126968448782022136188083539865007242927637357428321370980691015896434739418382341880522339615640068407429635314376657311266580859789548378531970783541767012972543790098923709437959159608117098018642684468564307931552832256408615808653031218533455090211133788278800186900467200225451250202720627745614796179972395243776469755756598138693719684178162863996325504260741797233497014710701043301999798129055170102388719269329560838395397554209104867617124486640136855080974238023276909593061014354648947168916411250981857831780565029393950377423328719510498046662062518811478571386821527245435503636165883367029681651032755096618732142152106039396839725316767649365160511912880154934322333633669109225079733014734284870024808929319166562362339038494354716987376266217809637888214948733891509538702882586903324787536389242001134509718929662443821991804190319377511498218420452662326715133818229095786443806057499999526737271543865276783736896526698533257259088037259135072349539895436497293945970877506421823396021634596612557508470164399013630025015101252516311836449337116982432309362464713021659759254325014152806241091984695332729870104729191002270332201739082972441110002961600403581473585290416257148811047468107369459896537236564219689585899660332930590937030860943874617428524765542730562008875476250467081824761703746207138195060364063643844240595353467318326762513724145099016559246779788789530320435997467607302083026263884738996848137329418874447769240872371487227020658418791976948527946022948028827526190755951871259343381351179624111397737682615110313117812056315460288024341773598882554749039507697996500055717895627254830494404963289776280761265869446711564433230143862030967048572061132164270545559353827184190108536192224558376)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [30321]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 114 s51 30208 (Replay.Compact.unpack 114 30208 1333242226995302406451364386605827500404256258694770298887679776741057889267508561229156274051313568097884694084119228645927527996344665799124539196237529231870320707894151359133771458361261837740445052371505277355082127791369757932368348151262077376712636493066686757757401237127366756429132847670312968785566533434901552461366414261051860533815348523393550756490747200747325451608734669992473212093486804736879226176112328601527151523148000852347057504062032380784387124999894785532019037291407917808785085548374557560675003135056578850966695987352965598685925312630343840247107646531931922485472894630364347517260310318394597078254552262298203991284671841021)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert123556.Roots f) : Sat f 0 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30321
  rw [show get s52 30321 = 0 by decide +kernel] at h
  exact h
end Packed123556
open Q7.Orbit123556
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed123556.last (assign z) (Cert123556.linkRoots (h.model cut))
  simp at hit
