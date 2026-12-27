import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit333555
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
def fstPort (b : Bool) : Nat := if b then 0 else 7
def sndPort (b : Bool) : Nat := if b then 63 else 56
def common (b : Bool) : List Nat := if b then [] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8,16,32] else [3,5,6,15,23,39]
def exclR (b : Bool) : List Nat := if b then [31,47,55,59,61,62] else [24,40,48,57,58,60]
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
    (degree : ∀ p ∈ [0,63,7,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333555
namespace Q7.Orbit333555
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
    (ports : Ports p a b c d e len = [0,63,7,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit333555
namespace Cert333555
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
end Cert333555
namespace Cert333555
def RootsLLLLLLL (f : Nat → Bool) : Prop := (((Valid f 4 ∧ Valid f 1361129467683753853853498429727072845824) ∧ (Valid f 168 ∧ Valid f 2088)) ∧ ((Valid f 34359738408 ∧ Valid f 147573952589676412968) ∧ (Valid f 2184 ∧ Valid f 34359738504))) ∧ (((Valid f 147573952589676413064 ∧ Valid f 526344) ∧ (Valid f 34359740424 ∧ Valid f 147573952589676414984)) ∧ ((Valid f 34360262664 ∧ Valid f 147573952589676937224) ∧ (Valid f 147573952624036151304 ∧ (Valid f 463168356949264781694283940034751631413079938662562256157904123007964536898648 ∧ Valid f 57167437642717661861846934048537059524608))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := (((Valid f 710509582130919511711526180317532025520128 ∧ Valid f 178419572882921822670824281165484162776301568) ∧ (Valid f 11692013112258518022467017200265248454518188802048 ∧ Valid f 50216813883093446124297610062498869867353827852983004561408)) ∧ ((Valid f 743176689355329604204010142630981773819904 ∧ Valid f 178452239990146232763316765127797612524601344) ∧ (Valid f 11692013144925625246877109692749210767967937101824 ∧ Valid f 50216813883093446156964717286908962359837790166432752861184))) ∧ (((Valid f 179105582134634434613166444374066607490596864 ∧ Valid f 11692013798267769735078959542428457036962903097344) ∧ (Valid f 50216813883093446810306861775110812209517036435427718856704 ∧ Valid f 11692191507331070525982118655183442203593653878784)) ∧ ((Valid f 50216813883093624519370162566013971322272021602058469638144 ∧ Valid f 50216813894785459212055797666658317698256104572413882138624) ∧ (Valid f 25108406947392819186041555504221542509420207914052143284224 ∧ (Valid f 10889035741470030830827987437816582766624 ∧ Valid f 137441050664))))
def RootsLLLLLL (f : Nat → Bool) : Prop := RootsLLLLLLL f ∧ RootsLLLLLLR f
def RootsLLLLLRL (f : Nat → Bool) : Prop := (((Valid f 590295810358707748904 ∧ Valid f 590295810496144605224) ∧ (Valid f 713811682219520298560974767508049904244097024 ∧ Valid f 46768052582424759922875946478703839931325894098944)) ∧ ((Valid f 200867255532373784630581128083003357147058157525185157136384 ∧ Valid f 716425050797473105960373484493125884108079104) ∧ (Valid f 46768055195793337875683345877420825007305758081024 ∧ Valid f 200867255532373787243949706035810756545775142601165021118464))) ∧ (((Valid f 46768766032046541039295982328440765673828761206784 ∧ Valid f 200867255532374498080202909199423392996795083267688024244224) ∧ (Valid f 200867255579141836850945449602000778500731415149109674246144 ∧ Valid f 100433627789571276722388150533946108376024856780575407603712)) ∧ ((Valid f 43556142965880123323311949751266331066496 ∧ Valid f 8389256) ∧ (Valid f 549764202632 ∧ (Valid f 2361183241434830995592 ∧ Valid f 2361183241984578420872))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := (((Valid f 2854715888385684530240896205644606058566516736 ∧ Valid f 187072209798858547294839782911950972131745166524416) ∧ (Valid f 803469022129495137991484019935349425585368242507182218674176 ∧ Valid f 2865692036413086321318370816981925173995241472)) ∧ ((Valid f 187072220775006574696630860386562309450860595249152 ∧ Valid f 803469022129495148967632047337140503059979579826297647398912) ∧ (Valid f 187075064120019387351081406190642072116952607752192 ∧ Valid f 803469022129497992312644859991591048864059342492389659901952))) ∧ (((Valid f 803469022316567347395615021601900590879804670018076259909632 ∧ Valid f 401734511158285106628215744340503693564227728614703644016640) ∧ (Valid f 174224571863520493293247799005065324265984 ∧ Valid f 2199056941568)) ∧ ((Valid f 9444732965739324113408 ∧ Valid f 9444732967938313814528) ∧ (Valid f 11462800812759569695365975751890014145729265664 ∧ (Valid f 748288883132693406010933534038733200116892129296384 ∧ Valid f 3213876088517980595903195296572972104732402281618640337895424))))
def RootsLLLLLR (f : Nat → Bool) : Prop := RootsLLLLLRL f ∧ RootsLLLLLRR f
def RootsLLLLL (f : Nat → Bool) : Prop := RootsLLLLLL f ∧ RootsLLLLLR f
def RootsLLLLRLL (f : Nat → Bool) : Prop := (((Valid f 11462768145652345285273483267927700695980965888 ∧ Valid f 748288883100026298786523441546249237803442380996608) ∧ (Valid f 3213876088517980595870528189348562012239918319305190589595648 ∧ Valid f 748300301070678910724101877003176846326716860203008)) ∧ ((Valid f 3213876088517992013841180801286140447696845927828465068802048 ∧ Valid f 3213876089266269434173061447727378615759827237931211468832768) ∧ (Valid f 1606938044633140403890891224458025723211767012394863878471680 ∧ Valid f 696898287454081973172991196020261297063936))) ∧ (((Valid f 8796093032456 ∧ Valid f 8796227241992) ∧ (Valid f 37778931862957295929352 ∧ Valid f 37778931871753254733832)) ∧ ((Valid f 45675413380286921971238723685360805124878893056 ∧ Valid f 2993155356740902872686923910975610601216110479015936) ∧ (Valid f 12855504354071922207822910434935078193750286927223103313412096 ∧ (Valid f 45683776159736370954916799579713048260443635712 ∧ Valid f 2993155365103682322135907589051504953459246043758592))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := (((Valid f 12855504354071922216185689884384061871826181279466238878154752 ∧ Valid f 2993201025879476313586789883434668200979429538660352) ∧ (Valid f 12855504354071967876961483875834944166209344526986422373056512 ∧ Valid f 12855504357065077558289006461599896838461269767397407973179392)) ∧ ((Valid f 6427752178532561622423657414958222316268700135403902656839680 ∧ Valid f 2787593149816327892691964784081045188255744) ∧ (Valid f 537010208 ∧ Valid f 35184372228128))) ∧ (((Valid f 35184909099008 ∧ Valid f 151115727451829183848448) ∧ (Valid f 151115727487013019066368 ∧ Valid f 182735790648197196431609540482060775486488838144)) ∧ ((Valid f 11972621461100738540256242298548183022419428889329664 ∧ Valid f 51422017416287688865428768789248859429646888326447400226914304) ∧ (Valid f 182735104638945483819667198318852193041774542848 ∧ (Valid f 11972621460414729288543630356206019813836984175034368 ∧ Valid f 51422017416287688864742759537536247487304725117864955512619008))))
def RootsLLLLRL (f : Nat → Bool) : Prop := RootsLLLLRLL f ∧ RootsLLLLRLR f
def RootsLLLLRRL (f : Nat → Bool) : Prop := (((Valid f 11972804148108506615666935785979281361776624583835648 ∧ Valid f 51422017416287871552436536864659552917077986665804595921420288) ∧ (Valid f 51422017428260310277746627207719363606085687627448538321911808 ∧ Valid f 25711008714130246462172591823267386340157062292534197684797440)) ∧ ((Valid f 11150372599265311570767859136324180753022976 ∧ Valid f 140739636002816) ∧ (Valid f 604462909807316735000576 ∧ Valid f 604462909948052075872256))) ∧ (((Valid f 730807267426735239741669428645019150993028284416 ∧ Valid f 47890485708507788107478984425459448865726762630250496) ∧ (Valid f 205688069665150755325819909103449452949854270081838647980589056 ∧ Valid f 730806614084590751539819578965772881998062288896)) ∧ ((Valid f 47890485707854445962990782575609769619457767664254976 ∧ Valid f 205688069665150755325166566958961251100004590835569653014593536) ∧ (Valid f 47891216458629555271484004294702815811216329299460096 ∧ (Valid f 205688069665151486075941676267454472819097637027328214649798656 ∧ Valid f 205688069713041240977182037639693715575128440873903984251764736))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := (((Valid f 47891216414071621017388638134954691215670872618565632 ∧ Valid f 102844034856520985847645019861888422400868762376106398793596928) ∧ (Valid f 65536 ∧ Valid f 22300745198530623141535718272648361505980416)) ∧ ((Valid f 172032 ∧ Valid f 164352) ∧ (Valid f 8590098432 ∧ (Valid f 562949953585152 ∧ Valid f 2417851639229258349576192)))) ∧ (((Valid f 139776 ∧ Valid f 8590073856) ∧ (Valid f 562949953560576 ∧ Valid f 2417851639229258349551616)) ∧ ((Valid f 8590066176 ∧ Valid f 562949953552896) ∧ (Valid f 2417851639229258349543936 ∧ (Valid f 562958543486976 ∧ Valid f 2417851639229266939478016))))
def RootsLLLLRR (f : Nat → Bool) : Prop := RootsLLLLRRL f ∧ RootsLLLLRRR f
def RootsLLLLR (f : Nat → Bool) : Prop := RootsLLLLRL f ∧ RootsLLLLRR f
def RootsLLLL (f : Nat → Bool) : Prop := RootsLLLLL f ∧ RootsLLLLR f
def RootsLLLRLLL (f : Nat → Bool) : Prop := (((Valid f 2417851639792208302964736 ∧ Valid f 7588550360256754183279148073529370729071901715047420004891101151362490972529381632) ∧ (Valid f 58539456146142885746531260465701948953198592 ∧ Valid f 55926087568190078347132543480625969089216512)) ∧ ((Valid f 2923059026524802162965223504728247660215630036992 ∧ Valid f 191561942663987970291119936247627943633963294037901312) ∧ (Valid f 822752278660603021133236454275001810345207228498410835439255552 ∧ Valid f 47563308118741094669056649128382833524473856))) ∧ (((Valid f 2923050663745352713981545428833895417080065294336 ∧ Valid f 191561942655625190841670952569552049281720158473158656) ∧ (Valid f 822752278660603021124873674825552826667131334146167699874512896 ∧ Valid f 2923048050376774761174146030116910341100201312256)) ∧ ((Valid f 191561942653011822263718145170153332296644178609176576 ∧ Valid f 822752278660603021122260306247600019267732617161091720010530816) ∧ (Valid f 191564865656112259497691032046525517063678425149997056 ∧ (Valid f 822752278660605944125360743481572906144104801928125966551351296 ∧ Valid f 822752278852164963730322188970529877168228017314429044959215616))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := (((Valid f 411376139426083943396155265747186345388858979072587685550882816 ∧ Valid f 178405961588244985132285746181186892048367616) ∧ (Valid f 11010056 ∧ Valid f 136839176)) ∧ ((Valid f 143130632 ∧ Valid f 9671406556917033406562312) ∧ (Valid f 3746527915612080055285708376801784187150401536 ∧ Valid f 46563958696790876487034287460286638278632800256))) ∧ (((Valid f 766247771324976959379333806744291029712163475476709376 ∧ Valid f 3291009114642412085201970895314861303134608169169953641082126336) ∧ (Valid f 48704830235849816308621716414460880983206920192 ∧ Valid f 766247773465848498438273628331719983886406180050829312)) ∧ ((Valid f 3291009114642412087342842434373801124722037123344196345656246272 ∧ Valid f 766247816283279279617070060080299067371260271533228032) ∧ (Valid f 3291009114642412130160273215552597556470616206829050437138644992 ∧ (Valid f 1645504557704329952169870057912990195158031880723242638544732160 ∧ Valid f 713623846352979940529142984724747568193470464))))
def RootsLLLRLL (f : Nat → Bool) : Prop := RootsLLLRLLL f ∧ RootsLLLRLLR f
def RootsLLLRLRL (f : Nat → Bool) : Prop := (((Valid f 573046784 ∧ Valid f 38685626227668134130089984) ∧ (Valid f 572522528 ∧ Valid f 9007199827263488)) ∧ ((Valid f 38685626227668134163120128 ∧ Valid f 38685626236675332880990208) ∧ (Valid f 38685626236675333384306688 ∧ Valid f 38685626236675332847435808))) ∧ (((Valid f 121416805764108066932466369176469931665150427440758720078238275608686021425240473616 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421795351892408401936) ∧ (Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035772416 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855491767336976)) ∧ ((Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492018995216 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035510288) ∧ (Valid f 194997716015951768749588320576037273008292757504 ∧ (Valid f 3064991094041789066305598028428334853739373795668393984 ∧ Valid f 13164036458569648349549764810047708013989603411570534458090061824))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := (((Valid f 3064991265311512191020783755422651187678790161597988864 ∧ Valid f 13164036458569648520819487934762893740983919745509950824019656704) ∧ (Valid f 13164036461634639419863560985116723019823934023212051611395293184 ∧ Valid f 194819320943399265234486865657843523932827680768)) ∧ ((Valid f 3064991276551087771080217818756653197093564360612118528 ∧ Valid f 13164036458569648532059063514822327804317921754924725023033786368) ∧ (Valid f 3064991093863393993753094513326879935545624720203317248 ∧ Valid f 13164036458569648349371369737495204498888148493376785382624985088))) ∧ (((Valid f 13164036461634639431103136565176157083157936032626825810409422848 ∧ Valid f 3064991265133117118468280240321196269485041086132912128) ∧ (Valid f 13164036458569648520641092862210390225882464827316201748554579968 ∧ Valid f 13164036461634639602372859689891342810152252366566242176339017728)) ∧ ((Valid f 13164036461634639419685165912564219504722479105018302535930216448 ∧ Valid f 1532495638721564234028592107224456377993468318717050880) ∧ (Valid f 6582018229284824266475552105899647100005090656909048649927884800 ∧ (Valid f 6582018230817319807341435519740123392139984426534068863820103680 ∧ Valid f 6582018230817319715997588631076561739425097795760099043615703040))))
def RootsLLLRLR (f : Nat → Bool) : Prop := RootsLLLRLRL f ∧ RootsLLLRLRR f
def RootsLLLRL (f : Nat → Bool) : Prop := RootsLLLRLL f ∧ RootsLLLRLR f
def RootsLLLRRLL (f : Nat → Bool) : Prop := (((Valid f 6582018230817319801632450193434154602922255962729807226580500480 ∧ Valid f 6582018230817319807252237983463871634589256967437194326087565312) ∧ (Valid f 2854495385411919762116571938898990272773881856 ∧ Valid f 2189950976)) ∧ ((Valid f 154742504910672534404857856 ∧ Valid f 2189426816) ∧ (Valid f 36028799208390656 ∧ Valid f 154742504910672536551817216))) ∧ (((Valid f 36028797060907136 ∧ Valid f 154742504910672534404333696) ∧ (Valid f 154742504946701331423297536 ∧ Valid f 36028799175360512)) ∧ ((Valid f 36028799174836352 ∧ Valid f 154742504946701333537226752) ∧ (Valid f 154742504946701331389743232 ∧ (Valid f 485667223056432267729865476705879726660601709763034880312953102434744085700910776384 ∧ Valid f 485667223056432267729865476705879726660601709763034880313030473687181407569582489664))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := (((Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968091971584 ∧ Valid f 485667223056432267729865476705879726660601709763034880313030473687199421967018229824) ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968091709504 ∧ Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968075194432)) ∧ ((Valid f 745201701554099302897557561798817648083841581056 ∧ Valid f 12259964341377993755514620012917618909626051233344126976) ∧ (Valid f 52656145834278593363409896730483059955162693140950693883030798336 ∧ Valid f 745023339148654023792548599364586212458124804096))) ∧ (((Valid f 12259965071950406459377834129627749521586374169262555136 ∧ Valid f 52656145834278594093982309434346274071872823752911016818949226496) ∧ (Valid f 12259964341199631350069340907908656475394615607627350016 ∧ Valid f 52656145834278593363231534325037780850153730706719258257314021376)) ∧ ((Valid f 52656145846538557690158601635761591187232880863719419968451772416 ∧ Valid f 12259965060710830879318400066293747512171599970248425472) ∧ (Valid f 52656145834278594082742733854286840008538821743496242619935096832 ∧ (Valid f 52656145846538557678919026055702157123898878854304645769437642752 ∧ Valid f 12259965060532468473873120961284785077940164344531648512))))
def RootsLLLRRL (f : Nat → Bool) : Prop := RootsLLLRRLL f ∧ RootsLLLRRLR f
def RootsLLLRRRL (f : Nat → Bool) : Prop := (((Valid f 52656145834278594082564371448841560903529859309264806994218319872 ∧ Valid f 52656145846538558409491438759565371240609009466264968705356070912) ∧ (Valid f 52656145846538557678740663650256878018889916420073210143720865792 ∧ Valid f 6129982537491675681260482378499965259308151300203479040)) ∧ ((Valid f 26328072917139297048507627168744702349622502374970472625046814720 ∧ Valid f 26328072923269279211971160824106607518162077453470553480615690240) ∧ (Valid f 26328072923269278846595773269452360907302530930374674199798087680 ∧ Valid f 26328072923269279211881979621383967965657596236354835667757301760))) ∧ (((Valid f 26328072923269279206262191831354250933990595231647448568250236928 ∧ Valid f 11417981541647679048466287755595961091095527424) ∧ (Valid f 8633974784 ∧ Valid f 44040704)) ∧ ((Valid f 144115188119896064 ∧ Valid f 618970019642690137493602304) ∧ (Valid f 144115188117799424 ∧ (Valid f 618970019642690137491505664 ∧ Valid f 618970019786805325567361024))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := (((Valid f 144115196701442048 ∧ Valid f 144115188111507968) ∧ (Valid f 618970019642690137485214208 ∧ Valid f 618970019786805325561069568)) ∧ ((Valid f 618970019786805334148907008 ∧ Valid f 618970019786805325558972928) ∧ (Valid f 1942668892225729070919461906823518906642406839052139521251812409738976342803580190976 ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748725630278267044096 ∧ Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872304971776)))) ∧ (((Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687868010004736 ∧ Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872303923456) ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872300777728 ∧ Valid f 2937989375435218415158481668111785738243883925504)) ∧ ((Valid f 14986274997984442271605295927018703997343105024 ∧ Valid f 49039857322694544240879683619921896555019350841894109184) ∧ (Valid f 210624583337114373410822156140753443388902193480317921440640794624 ∧ (Valid f 49039860244984195056332540086762419002860642585567821824 ∧ Valid f 210624583337114376333111806956206299855742715928159213184314507264))))
def RootsLLLRRR (f : Nat → Bool) : Prop := RootsLLLRRRL f ∧ RootsLLLRRRR f
def RootsLLLRR (f : Nat → Bool) : Prop := RootsLLLRRL f ∧ RootsLLLRRR f
def RootsLLLR (f : Nat → Bool) : Prop := RootsLLLRL f ∧ RootsLLLRR f
def RootsLLL (f : Nat → Bool) : Prop := RootsLLLL f ∧ RootsLLLR f
def RootsLLRLLLL (f : Nat → Bool) : Prop := (((Valid f 49039857321981094619098567199886046818093608339027001344 ∧ Valid f 210624583337114373410108706518972326968866343743392178937773686784) ∧ (Valid f 210624583386154230717816975761867568317182944371392825782324690944 ∧ Valid f 49039860242843323517273600265174990048686399880993701888)) ∧ ((Valid f 210624583337114376330970935417147360034155286973984970479740387328 ∧ Valid f 49039857319840223080039627378298617863919365634452881408) ∧ (Valid f 210624583337114373407967834979913387147278914789217936233199566848 ∧ Valid f 210624583386154230715676104222808628495595515417218583077750571008))) ∧ (((Valid f 210624583386154233637965755038261484962436037865059874821424283648 ∧ Valid f 210624583386154230714962654601027512075559665680292840574883463168) ∧ (Valid f 24519930128557987334452531298125571495490178155072716800 ∧ Valid f 105312291668557188172621793284389411182615719958139463454446059520)) ∧ ((Valid f 105312291693077116826475927905837031856774020272139786876721561600 ∧ Valid f 105312291693077115364974377687220045413335834179756269753451151360) ∧ (Valid f 105312291693077116826119203094946473646756095403676915625288007680 ∧ (Valid f 105312291693077116825048767325417003735962380926589794273000947712 ∧ Valid f 45671926166590716193865151022383844364382109696))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := (((Valid f 2819096576 ∧ Valid f 2818574336) ∧ (Valid f 576460755121995776 ∧ Valid f 2475880078570760552616820736)) ∧ ((Valid f 576460752975036416 ∧ Valid f 576460752974514176) ∧ (Valid f 2475880079147221302772760576 ∧ Valid f 2475880078570760552080474112))) ∧ (((Valid f 576460754585126912 ∧ Valid f 2475880078570760552079951872) ∧ (Valid f 2475880079147221304383373312 ∧ Valid f 2475880079147221302236413952)) ∧ ((Valid f 2475880079147221302235891712 ∧ Valid f 7770675568902916283677847627294075626569627356208558085007249638955905371198462362624) ∧ (Valid f 7770675568902916283677847627294075626569627356208558085008487578994902521097209775104 ∧ (Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751473361485824 ∧ Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751473361224704))))
def RootsLLRLLL (f : Nat → Bool) : Prop := RootsLLRLLLL f ∧ RootsLLRLLLR f
def RootsLLRLLRL (f : Nat → Bool) : Prop := (((Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751472287745024 ∧ Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751473093051392) ∧ (Valid f 959288855459993285056300457216241918541253574656 ∧ Valid f 959111146396692494153141344461256751910502793216)) ∧ ((Valid f 196159430189944223368273459546407746973259339288706809856 ∧ Valid f 842498333348457494542454670967768498622328934674453621683693551616) ∧ (Valid f 196159429459371810664410245429697616361299016352788381696 ∧ Valid f 842498333348457493811882258263905284505618804062493298747775123456))) ∧ (((Valid f 196159429459194101601109454526538503606313849722037600256 ∧ Valid f 842498333348457493811704549200604493602459691307508132117024342016) ∧ (Valid f 842498333544616923042537626172185458995726093819510719495228358656 ∧ Valid f 196159430007434924663498839756079428629905148723763085312)) ∧ ((Valid f 842498333348457494359945372262993878832000616331099431118749827072 ∧ Valid f 196159430007257215600198048852920315874919982093012303872) ∧ (Valid f 842498333348457494359767663199693087928841503576114264487999045632 ∧ (Valid f 842498333544616923590600740171274053322107906088116851866203062272 ∧ Valid f 842498333544616922860028327467410839205397775476156528930284634112))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := (((Valid f 842498333544616922859850618404110048302238662721171362299533852672 ∧ Valid f 98079715117897626197369937403689178366510195403149803520) ∧ (Valid f 421249166674228747294152849997117456941649772217107336600643174400 ∧ Valid f 421249166772308461909569388482907939638282973473108630289745182720)) ∧ ((Valid f 421249166772308461909480533951257544186703417095616046974369792000 ∧ Valid f 421249166772308461544194327599325937128348351789635885506410577920) ∧ (Valid f 421249166772308461818225884598870234291539257923938951691897929728 ∧ Valid f 182687704666362864775460604089535377457528438784))) ∧ (((Valid f 2305843018474717184 ∧ Valid f 9903520314283042208454017024) ∧ (Valid f 673193984 ∧ Valid f 2305843009886879744)) ∧ ((Valid f 9903520314283042199866179584 ∧ Valid f 2305843009884790784) ∧ (Valid f 9903520316588885209077776384 ∧ (Valid f 2305843018342596608 ∧ Valid f 9903520314283042208321896448))))
def RootsLLRLLR (f : Nat → Bool) : Prop := RootsLLRLLRL f ∧ RootsLLRLLRR f
def RootsLLRLL (f : Nat → Bool) : Prop := RootsLLRLLL f ∧ RootsLLRLLR f
def RootsLLRLRLL (f : Nat → Bool) : Prop := (((Valid f 9903520316588885217533493248 ∧ Valid f 2305843009752670208) ∧ (Valid f 9903520314283042199731970048 ∧ Valid f 9903520316588885208945655808)) ∧ ((Valid f 9903520316588885208943566848 ∧ Valid f 31082702275611665134711390509176302506278509424834232340028998555823621484792842817536) ∧ (Valid f 31082702275611665134711390509176302506278509424834232340033950315979610084387832467456 ∧ Valid f 31082702275611665134711390509176302506278509424834232340033950315980763005892439310336))) ∧ (((Valid f 31082702275611665134711390509176302506278509424834232340033950315980763005892438265856 ∧ Valid f 31082702275611665134711390509176302506278509424834232340033950315980763005888144347136) ∧ (Valid f 31082702275611665134711390509176302506278509424834232340033950315980763005892372205568 ∧ Valid f 3152076529341112397317224563529210008701295919104)) ∧ ((Valid f 784637720074698000974233095277653722557279691691108859904 ∧ Valid f 3369993333393829977484739791372213251581338473362056821271055826944) ∧ (Valid f 229076042272456377237747590061428050434619080704 ∧ (Valid f 784637717152408350158780238810813200109438399947435147264 ∧ Valid f 3369993333393829974562450140556760395114497950914215529527382114304))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := (((Valid f 784637717151697513905577075198176749089497733424432021504 ∧ Valid f 3369993333393829974561739304303557231501861499894274863004378988544) ∧ (Valid f 3369993334178467691485071612189881093074927109942285212517195055104 ∧ Valid f 784637720029739698653995359024317714519620594895052341248)) ∧ ((Valid f 3369993333393829977439781489051975515328002465324397724474999308288 ∧ Valid f 3369993334178467694362402960685096213288431624352467407464812249088) ∧ (Valid f 784637717106739211585339338944840741051838636628375502848 ∧ Valid f 3369993333393829974516781001983319495248525491856615766208322469888))) ∧ (((Valid f 3369993334178467691440113309869643356821591101904626115721138536448 ∧ Valid f 3369993334178467691439402473616440193208954650884685449198135410688) ∧ (Valid f 392318860129051058540049378160768080798161948880740024320 ∧ Valid f 1684996666696914988834071953739039456312610456200550513670713507840)) ∧ ((Valid f 1684996667089233847295738107682201387099143261224555688427121541120 ∧ Valid f 1684996667089233847295382689555599805292825035714585355165619978240) ∧ (Valid f 1684996667089233845834237864147873377059404774490664709293783121920 ∧ (Valid f 1684996667089233847272903538395480937166157031695755806767591718912 ∧ Valid f 730750818665451459101842416358141509830113755136))))
def RootsLLRLRL (f : Nat → Bool) : Prop := RootsLLRLRLL f ∧ RootsLLRLRLR f
def RootsLLRLRRL (f : Nat → Bool) : Prop := (((Valid f 10880024576 ∧ Valid f 39614081257132168807517782016) ∧ (Valid f 39614081266355540844364169216 ∧ Valid f 2290122752)) ∧ ((Valid f 9223372039144865792 ∧ Valid f 39614081257132168799062065152) ∧ (Valid f 39614081257132168799053709312 ∧ Valid f 39614081266355540835908452352))) ∧ (((Valid f 9223372039010680832 ∧ Valid f 39614081257132168798927880192) ∧ (Valid f 39614081266355540835782623232 ∧ Valid f 39614081266355540835774267392)) ∧ ((Valid f 124330809102446660538845562036705210025114037699336929360115994223294485939158285041664 ∧ Valid f 124330809102446660538845562036705210025114037699336929360135801263918440337538243641344) ∧ (Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556671012864 ∧ (Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556666834944 ∧ Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556603920384))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := (((Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023552376061952 ∧ Valid f 3702280514879259931465193804751990383776844742656) ∧ (Valid f 3138550871392766401411742723306910440864269115736096505856 ∧ Valid f 13479973333575319901032933563003663348521649444083377634055884374016)) ∧ ((Valid f 3138550871349948970630563926875161861780784261644614107136 ∧ Valid f 13479973333575319900990116132222484552089900864999892779964401975296) ∧ (Valid f 13479973336713870768680602018754967343931617501112171511923653738496 ∧ (Valid f 779288390590053360369394907178560668645732646912 ∧ Valid f 3138550868472617622135348806661657347370602066696996913152)))) ∧ (((Valid f 13479973333575319898112784783727269431876396350589710585016784781312 ∧ Valid f 3138550868469774277122536152211111543290839400604984410112) ∧ (Valid f 13479973333575319898109941438714456777425850546509947918924772278272 ∧ Valid f 13479973336713870765803270670259752223718112986701989316976036544512)) ∧ ((Valid f 3138550868426956846341357355779362964207354546513502011392 ∧ Valid f 13479973333575319898067124007933277980994101967426463064833289879552) ∧ (Valid f 13479973336713870765760453239478573427286364407618504462884554145792 ∧ (Valid f 13479973336713870765757609894465760772835818603538741796792541642752 ∧ Valid f 1569275436063191432917602683741220098510222970008790630400))))
def RootsLLRLRR (f : Nat → Bool) : Prop := RootsLLRLRRL f ∧ RootsLLRLRRR f
def RootsLLRLR (f : Nat → Bool) : Prop := RootsLLRLRL f ∧ RootsLLRLRR f
def RootsLLRL (f : Nat → Bool) : Prop := RootsLLRLL f ∧ RootsLLRLR f
def RootsLLRRLLL (f : Nat → Bool) : Prop := (((Valid f 6739986666787659950883275013713562996348589600119777229168684564480 ∧ Valid f 6739986668356935384729939629486210719494720820215797928194316697600) ∧ (Valid f 6739986668356935384728517956979804392269447918175916595148310446080 ∧ Valid f 6739986668356935384707109241589214994053573628634174168102569246720)) ∧ ((Valid f 6739986668356935383268443567341607433946821371429083070628760649728 ∧ Valid f 2923003274661805836407369665432566039320455020544) ∧ (Valid f 11274420224 ∧ Valid f 10771103744))) ∧ (((Valid f 9160491008 ∧ Valid f 36893488156042723328) ∧ (Valid f 3836486399484017221530955757316788223319834886144 ∧ Valid f 3665216676359302035803961440982848806953905291264)) ∧ ((Valid f 12554203474427160222489233203170827985431963734790912344064 ∧ Valid f 53919893334301279592987828868856915704029783998308397808070063816704) ∧ (Valid f 3117153562360213441477579628714242674582930587648 ∧ (Valid f 12554203473879097108490144608844446173163357602419937640448 ∧ Valid f 53919893334301279592439765754857827109703402186039791675699089113088))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := (((Valid f 12554203473707827385365429423117451856829418186054008045568 ∧ Valid f 53919893334301279592268496031733111923976407869705852259333159518208) ∧ (Valid f 26959946673427741533439127377953956934715065158177130389067519754240 ∧ Valid f 11692013098647223345629478661730264157281820082176)) ∧ ((Valid f 721554505736 ∧ Valid f 8967891714056) ∧ (Valid f 9380208574472 ∧ Valid f 245532275074313949193586559604042544161650812911616))) ∧ (((Valid f 3051615418749647552144661438419305941901041295425536 ∧ Valid f 766306230498440387554837028476170950127015252539211776) ∧ (Valid f 215679573337205118415796186192115421052612056396682897494520329404416 ∧ Valid f 3191919575933414232292215182360069111788010819551232)) ∧ ((Valid f 766446534655624154234984582220111713296902222063337472 ∧ Valid f 215679573337205118556100343375882101200165800337446067381489853530112) ∧ (Valid f 769252617799299487837935657098926976694641612545851392 ∧ (Valid f 215679573337205121362183487051215704151240679152709465120880336044032 ∧ Valid f 107839786668602943927743097532257157323802899247964912466591974686720))))
def RootsLLRRLL (f : Nat → Bool) : Prop := RootsLLRRLLL f ∧ RootsLLRRLLR f
def RootsLLRRLRL (f : Nat → Bool) : Prop := (((Valid f 46768052394588893382517914646921056629127280328704 ∧ Valid f 9042555425521664) ∧ (Valid f 2535301200456458838349577191424 ∧ Valid f 2535301200456467810364459843584)) ∧ ((Valid f 9044720089038848 ∧ Valid f 37520834297888) ∧ (Valid f 2535301200456458840514240708608 ∧ Valid f 9009535716950048))) ∧ (((Valid f 2535301200456467812529123360768 ∧ Valid f 2535301200456458805329868619808) ∧ (Valid f 9042521065783328 ∧ Valid f 2535301200456467845514472194048)) ∧ ((Valid f 2535301200456467810330100105248 ∧ Valid f 7957171782556586274486115970349133441607298412757563479047423630290551956722979952394256) ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124476655599616 ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780181620877028229136 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186106884469555216))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := (((Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186123377143971856 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124459475730448) ∧ (Valid f 12779370316821415116773020177271178723871474155782144 ∧ Valid f 3065797830635584375127542488328277755464328319130927104)) ∧ ((Valid f 862718293348820474236093386591286592404822649180686546245390291697664 ∧ Valid f 3077022163210285709539346787843538809055285881060982784) ∧ (Valid f 862718293348820485460425961292621004209122164441740137202952221753344 ∧ Valid f 862718293348823538478886280055581014978590315448316877659797196898304))) ∧ (((Valid f 3077758760035500484610121444999227815697192471062642688 ∧ Valid f 12767678303733656929168860729440276447152043278204928) ∧ (Valid f 862718293348820486197022786507396074983779320130746779109542223413248 ∧ Valid f 3065786138622496616939938328880446853187608888253349888)) ∧ ((Valid f 862718293348823539215483105270356085753247471137323519566387198558208 ∧ Valid f 862718293348820474224401373503528404800663201349784269525959414120448) ∧ (Valid f 3077010471197197951351742628395707906778566450183405568 ∧ (Valid f 862718293348823550439815679971690497557546986398377110523949128613888 ∧ Valid f 862718293348820485448733948204862816604962716610837860483521344176128))))
def RootsLLRRLR (f : Nat → Bool) : Prop := RootsLLRRLRL f ∧ RootsLLRRLRR f
def RootsLLRRL (f : Nat → Bool) : Prop := RootsLLRRLL f ∧ RootsLLRRLR f
def RootsLLRRRLL (f : Nat → Bool) : Prop := (((Valid f 862718293348823538467194266967822827374430867617414600940366319321088 ∧ Valid f 1538908610050502304881295531211683647502708262473564160) ∧ (Valid f 431359146674411775623282291889174454202990507028882668687011946168320 ∧ Valid f 431359146674410243127741426005760613726698372135113043666798053949440)) ∧ ((Valid f 431359146674411769636971585387240619111432447638401413895220541521920 ∧ Valid f 431359146674411775249137872737907825013582205268928209374001506549760) ∧ (Valid f 431359146674411775617436285345295360400910783113431530327296507379712 ∧ Valid f 187072209578355573530071658587684226516509121314816))) ∧ (((Valid f 143520627163136 ∧ Valid f 36031580157771776) ∧ (Valid f 36172283286388736 ∧ Valid f 143486267424896)) ∧ ((Valid f 10141204801825835355459893067776 ∧ Valid f 36031545798033536) ∧ (Valid f 10141204801825871243519423676416 ∧ (Valid f 36170118622871552 ∧ Valid f 10141204801825871241354760159232))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := (((Valid f 10141204801825871382057888776192 ∧ Valid f 10141204801825835353260869812352) ∧ (Valid f 31828687130226345097944463881396533766429193651030253916189694521162207826888569735086144 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744494556547907584)) ∧ ((Valid f 31828687130226345097944463881396533766429193651030253916194765123563120726480158038425664 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744424187803729984) ∧ (Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744494539368038464 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744493457036279872))) ∧ (((Valid f 48837538713049451914694332370047313384822641856086016 ∧ Valid f 12260911379988101291957772204974073620346650021756665856) ∧ (Valid f 3450873173395281894664430992128937817221542257685344674318306399748096 ∧ Valid f 12308790173627061671558124920093859052070578371864559616)) ∧ ((Valid f 48825846699994360834314583014708895070416660726808576 ∧ Valid f 3450873173395281942543224631089317417574257377470776398246656507641856) ∧ (Valid f 12260899687975046200877392455618735202032244040627388416 ∧ (Valid f 3450873173395294154617065906141157460652129981497083360074036408221696 ∧ Valid f 3450873173395281894652738979073846736841792902346926359912325270470656))))
def RootsLLRRRL (f : Nat → Bool) : Prop := RootsLLRRRLL f ∧ RootsLLRRRLR f
def RootsLLRRRRL (f : Nat → Bool) : Prop := (((Valid f 12308053576801846896487350262938170045428671781862899712 ∧ Valid f 3450873173395281941806627805874542346799600221781769756340066505981952) ∧ (Valid f 3450873173395294153880469080926382389877472825808076718167446406561792 ∧ Valid f 12308041884788791805406970513582831627114265800733622272)) ∧ ((Valid f 3450873173395294201759262719886761990230187945593508442095796514455552 ∧ Valid f 3450873173395281941794935792819451266419850866443351441934085376704512) ∧ (Valid f 3450873173395294153868777067871291309497723470469658403761465277284352 ∧ Valid f 6154494468924891115248983250677215889255501422510735360))) ∧ (((Valid f 1725436586697647101353157890438593540613087858596829919416420401152000 ∧ Valid f 1725436586697640971370994426904938178707919319021751419335564832276480) ∧ (Valid f 1725436586697647077407915064430858200246855621034904900249254782566400 ∧ Valid f 1725436586697647101347311883911048000423213180927620762213429836513280)) ∧ ((Valid f 1725436586697647100979013471303660465035884603083117441260134835683328 ∧ Valid f 748288838313422294120286634350736906066036485259264) ∧ (Valid f 565836171444224 ∧ (Valid f 144118074293878784 ∧ Valid f 2886218023424))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := (((Valid f 40564819207303340850780720594944 ∧ Valid f 144680886808346624) ∧ (Valid f 40564819207303341413593235062784 ∧ Valid f 144117936854925824)) ∧ ((Valid f 40564819207303484965831357497344 ∧ Valid f 40564819207303340850643281641984) ∧ (Valid f 144680474491486208 ∧ (Valid f 40564819207303341413180918202368 ∧ Valid f 144117524538065408)))) ∧ (((Valid f 40564819207303484965419040636928 ∧ Valid f 40564819207303340850230964781568) ∧ (Valid f 40564819207303485528231555104768 ∧ Valid f 127314748520905380391777855525586135065716774604121015664758778084648831307550155771740416)) ∧ ((Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977974103023026176 ∧ Valid f 127314748520905380391777855525586135065716774604121015664779060494252482905916508985098496) ∧ (Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977692628046315776 ∧ (Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977974034303549696 ∧ Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977973828145119488))))
def RootsLLRRRR (f : Nat → Bool) : Prop := RootsLLRRRRL f ∧ RootsLLRRRRR f
def RootsLLRRR (f : Nat → Bool) : Prop := RootsLLRRRL f ∧ RootsLLRRRR f
def RootsLLRR (f : Nat → Bool) : Prop := RootsLLRRL f ∧ RootsLLRRR f
def RootsLLR (f : Nat → Bool) : Prop := RootsLLRL f ∧ RootsLLRR f
def RootsLL (f : Nat → Bool) : Prop := RootsLLL f ∧ RootsLLR f
def RootsLRLLLLL (f : Nat → Bool) : Prop := (((Valid f 192544071708522474055826254601373990141551176941830144 ∧ Valid f 49040839436808729834228137745017479217988860696544149504) ∧ (Valid f 982129100460591332896396700878589988213851993145344 ∧ Valid f 13803492693581127575851640824840417665935094151926115299533835116478464)) ∧ ((Valid f 49232354611364571352629548605496620944884574096975724544 ∧ Valid f 13803492693581127767366815380681936067345954631067842195247235548053504) ∧ (Valid f 49040792668756509469906618747596125544731236772027039744 ∧ Valid f 13803492693581176615662180480889296239657445047173070042556755150372864))) ∧ (((Valid f 13803492693581127575804872772620053344416096730572442041909910599368704 ∧ Valid f 49232214307207387585949401051752680181714687127451598848) ∧ (Valid f 13803492693581127767226511223498169387198400887127079025360266023927808 ∧ Valid f 49040652364599325703226471193852184781561349802502914048)) ∧ ((Valid f 13803492693581176615521876323705529559509891303232306872669785626247168 ∧ Valid f 13803492693581127575664568615436286664268542986631678872022941075243008) ∧ (Valid f 13803492693581176807037050879547047960920751782374033768383186057822208 ∧ (Valid f 13803492693581176615475108271485165237990893881878633615045861109137408 ∧ Valid f 24616574834127726794194457465269455925323135994801684480))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := (((Valid f 6901746346790588404009589989916707360976813994979687978795986363351040 ∧ Valid f 6901746346790563884080936135782085913356139836679373978472564087848960) ∧ (Valid f 6901746346790588308228618685885765999511885044731987902127323889008640 ∧ Valid f 6901746346790588403986205963806525200217315284302851349984024104796160)) ∧ ((Valid f 6901746346790588403916053885214641860143538412332469765040539342733312 ∧ Valid f 2993155353253689176481146537402947624264145941037056) ∧ (Valid f 184752313204736 ∧ Valid f 576645470256889856))) ∧ (((Valid f 162259276829213363576295963754496 ∧ Valid f 576504767128272896) ∧ (Valid f 576504732768536576 ∧ Valid f 162259276829213939896310778822656)) ∧ ((Valid f 576610320244539392 ∧ Valid f 576610285884803072) ∧ (Valid f 162259276829213940001863895089152 ∧ (Valid f 162259276829213939861160766472192 ∧ Valid f 162259276829213939861126406735872))))
def RootsLRLLLL (f : Nat → Bool) : Prop := RootsLRLLLLL f ∧ RootsLRLLLLR f
def RootsLRLLLRL (f : Nat → Bool) : Prop := (((Valid f 509258994083621521567111422102344540262867098416484062659035112338595325229161326900675584 ∧ Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910857115905818624) ∧ (Valid f 509258994083621521567111422102344540262867098416484062659116241977009931622626739754107904 ∧ Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910857098725950464)) ∧ ((Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910786747161641984 ∧ Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910839523719775232) ∧ (Valid f 62867954431426119929449706764123630373519594268655616 ∧ Valid f 196222285493252101342574523552525037403307969986309390336))) ∧ (((Valid f 62856262419024370993558159258634891305382608105373696 ∧ Valid f 55213970774324510362334309316543676325712949062824992550662540598706176) ∧ (Valid f 196174406699613140962974170837405251971584041636201496576 ∧ Valid f 55213970774324510314455515677583296725360233943039560826734190490812416)) ∧ ((Valid f 196174395007600739214038279289899763232515904650038214656 ∧ Valid f 55213970774324706473873054498258519370434079703953333761184582531547136) ∧ (Valid f 55213970774324510314443823665181547789468686437550821758597204327530496 ∧ (Valid f 196210324563852185233091944595854087343075105834377674752 ∧ Valid f 55213970774324510350373379916627566843133992391874932317798388666990592))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := (((Valid f 196210312871839783484156053048348598604006968848214392832 ∧ Valid f 55213970774324706509790918737302789488207838152788705252248780707725312) ∧ (Valid f 55213970774324510350361687904225817907242444886386193249661402503708672 ∧ Valid f 55213970774324706461912125098342409887855123033003273528320430599831552)) ∧ ((Valid f 55213970774324706461900433085940660951963575527514534460183444436549632 ∧ Valid f 98112645170309575288630902205257137536196201422457405440) ∧ (Valid f 27606985387162353262384193758334941296979600159232586818841388704071680 ∧ Valid f 27606985387162255182669578341796455506496903526031330817547699602063360))) ∧ (((Valid f 27606985387162353262378347752134066829033826406488217284772895622430720 ∧ Valid f 27606985387162353238438950932653877028857468846595501422808720568483840) ∧ (Valid f 27606985387162353256397883052176012087744348071013187168340819656572928 ∧ Valid f 11972621413014756705924586149611790497056583764148224)) ∧ ((Valid f 607067857485824 ∧ Valid f 2306449939632226304) ∧ (Valid f 2305887127117758464 ∧ (Valid f 44117904072704 ∧ Valid f 649037107316853453610429945217024))))
def RootsLRLLLR (f : Nat → Bool) : Prop := RootsLRLLLRL f ∧ RootsLRLLLRR f
def RootsLRLLL (f : Nat → Bool) : Prop := RootsLRLLLL f ∧ RootsLRLLLR f
def RootsLRLLRLL (f : Nat → Bool) : Prop := (((Valid f 2305886989678813184 ∧ Valid f 649037107316855759453301719957504) ∧ (Valid f 649037107316853453610292506271744 ∧ Valid f 649037107316853454164583805616128)) ∧ ((Valid f 649037107316855760007455580356608 ∧ Valid f 649037107316855759444643065888768) ∧ (Valid f 649037107316853453601633852203008 ∧ Valid f 649037107316855759444505626943488))) ∧ (((Valid f 2037035976334486086268445688409378161051468393665936250636140449354381300916579336905035776 ∧ Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643362492925607936) ∧ (Valid f 2037035976334486086268445688409378161051468393665936250636464967908039726490440988318765056 ∧ Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643362424206135296)) ∧ ((Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643081017948901376 ∧ Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643358094879100928) ∧ (Valid f 206574487426899142070581628995450307130248129354399744 ∧ (Valid f 784844244642709600032650877012039105398868049697517338624 ∧ Valid f 220855883097298041404439906967369367655634598190255755838819914674601984))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := (((Valid f 784652729468153758514249466151559963671972336297085763584 ∧ Valid f 15012544821450627925604578494353623961986784269697024) ∧ (Valid f 220855883097298041212924732411527849254223737711114028943106514243026944 ∧ Valid f 784652682700104151518505899961538008715699788352432635904)) ∧ ((Valid f 220855883097298825850594887694228739834519120754769120680908082405965824 ∧ Valid f 220855883097298041212877964361920853510657547689159072670558569589899264) ∧ (Valid f 784841298255408740932367778383416349372300423337510699008 ∧ Valid f 220855883097298041401493519666510267372535969567499729271193554667962368))) ∧ (((Valid f 220855883097298826039163674949211157952831352611154821008995122830901248 ∧ Valid f 784649736312803292418222801332915252689132161992425996288) ∧ (Valid f 220855883097298825847648500393369639551420492132013094113281722399326208 ∧ Valid f 220855883097298041209931577061061753227558919066403046102932209583259648)) ∧ ((Valid f 220855883097298825847601732343762643807854302110058137840733777746198528 ∧ Valid f 392428132016088898485700000221998028037602890565969510400) ∧ (Valid f 110427941548649413027088109883937096364309801606408240093450430956175360 ∧ (Valid f 110427941548649020708229648217783153202379015073603216088275674548142080 ∧ Valid f 110427941548649413027064725859133598492526706595430761957176458629611520))))
def RootsLRLLRL (f : Nat → Bool) : Prop := RootsLRLLRLL f ∧ RootsLRLLRLR f
def RootsLRLLRRL (f : Nat → Bool) : Prop := (((Valid f 110427941548649412931307138581212839291821276355859898509319758413824000 ∧ Valid f 110427941548649413025591532208704048350977392284052748673363278626291712) ∧ (Valid f 47890485652059026823698344598447161988226335056592896 ∧ Valid f 713033290612736)) ∧ ((Valid f 9224084520389574656 ∧ Valid f 9224076274052366336) ∧ (Valid f 2596148429267423038340972461162496 ∧ Valid f 9223522120191967232))) ∧ (((Valid f 150083337224192 ∧ Valid f 2596148429267413814415331501801472) ∧ (Valid f 2596148429267423037786818600763392 ∧ Valid f 9223513324098977792)) ∧ ((Valid f 2596148429267423037778572263555072 ∧ Valid f 2596148429267423037778022507773952) ∧ (Valid f 8148143905337944345073782753637512644205873574663745002544561797417525203665459728550477824 ∧ (Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572592352632766464 ∧ Valid f 8148143905337944345073782753637512644205873574663745002545859871632158905960906334205394944))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := (((Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572592077754875904 ∧ Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572587954586271744) ∧ (Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572310877656072192 ∧ Valid f 242632655823127178868502941188226441791199297054703616)) ∧ ((Valid f 3138793313276953930741189684473362846808742405569706459136 ∧ Valid f 883423532389192165034094333985008081208714817967448236625486438335512576) ∧ (Valid f 3138790507193810255407586733398484031545344666179223945216 ∧ (Valid f 883423532389192165031288250841332747605763743088632973227747047852998656 ∧ Valid f 883423532389195303581968871972136309926945275263253340178953320504754176)))) ∧ (((Valid f 3138601938406555272989468421166627645845016579138799009792 ∧ Valid f 51070713226041444172974874365205652975181087534743552) ∧ (Valid f 883423532389192164842719463586350329487451511232247272899660007428063232 ∧ Valid f 3138601751334356845006494156406539826019926387360186499072)) ∧ ((Valid f 883423532389195303393400084717153891808633043406867639850866280079818752 ∧ Valid f 883423532389192164842532391387922346513186751144427447809468228815552512) ∧ (Valid f 3138598945251213169672891205331661010756528647969703985152 ∧ (Valid f 883423532389195303390594001573478558205681968528052376453126889597304832 ∧ Valid f 883423532389192164839726308244247012910235676265612184411728838333038592))))
def RootsLRLLRR (f : Nat → Bool) : Prop := RootsLRLLRRL f ∧ RootsLRLLRRR f
def RootsLRLLR (f : Nat → Bool) : Prop := RootsLRLLRL f ∧ RootsLRLLRR f
def RootsLRLL (f : Nat → Bool) : Prop := RootsLRLLL f ∧ RootsLRLLR f
def RootsLRLRLLL (f : Nat → Bool) : Prop := (((Valid f 883423532389195303390406929375050575231417208440232551362935110984794112 ∧ Valid f 1569420695417413359248093089100595324757046665653696593920) ∧ (Valid f 441711766194597651816519792593513690750327419028845567008905113643253760 ∧ Valid f 441711766194596082541085945928897918102604272897625470988206088011120640)) ∧ ((Valid f 441711766194597651816426256494299699263195038984935654463809224336998400 ∧ Valid f 441711766194597651815023214922462032461719501545528022764939529095741440) ∧ (Valid f 441711766194597651720738821294970823402563385617335172600896008883273728 ∧ Valid f 191561942608236107294793378393788647952905340226371584))) ∧ (((Valid f 738871813996544 ∧ Valid f 705886465163264) ∧ (Valid f 600333348896768 ∧ Valid f 10384593717069655257659126984081408)) ∧ ((Valid f 251425049717911381221477555424919036982746110245208064 ∧ Valid f 240200717143210046809673255909657983391788548315152384) ∧ (Valid f 12554442923201666424296094399384608139451196613638922174464 ∧ (Valid f 3533694129556768659406047429790733656170520763026545162728937113438388224 ∧ Valid f 204282852904165776691899497460822611900724350138974208))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := (((Valid f 12554407005337427380025976625626159304079705549440745996288 ∧ Valid f 3533694129556768659370129565551689386052747004577709791237872915262210048) ∧ (Valid f 12554395781004852678691564821326644043026114591878815940608 ∧ Valid f 3533694129556768659358905232976988051640942705062448737646915353332154368)) ∧ ((Valid f 1766847064778390606906900527983612061823572091627028553124978472811233280 ∧ Valid f 766247770432944429179173513575154591811621360905486336) ∧ (Valid f 41538374868278621075531766721150976 ∧ Valid f 41538374868278621615963722005610496))) ∧ (((Valid f 41538374868278621642985319769833472 ∧ Valid f 16091214871104931659985989414556908158260918030388166656) ∧ (Valid f 14134776518227074652757583185035181139382514960083198092969610393268781056 ∧ Valid f 14134776518227074836657048088941844142384158218120300127218305055301042176)) ∧ ((Valid f 14134776518227074640497630550121168919739084372359386354283854663260307456 ∧ Valid f 14134776518227074640497618858286476234103983728013010370200884307847806976) ∧ (Valid f 14134776518227074845852021334137177292534240381022155228930739788402655232 ∧ (Valid f 14134776518227074649692603795316502069889166535261241455996289396361920512 ∧ Valid f 14134776518227074649692592103481809384254065890914865471913319040949420032))))
def RootsLRLRLL (f : Nat → Bool) : Prop := RootsLRLRLLL f ∧ RootsLRLRLLR f
def RootsLRLRLRL (f : Nat → Bool) : Prop := (((Valid f 14134776518227074833592068699223165072890809793298343490244984058394181632 ∧ Valid f 14134776518227074833592057007388472387255709148951967506162013702981681152) ∧ (Valid f 106508445936275027960310913694251961999725041061514444800 ∧ Valid f 3064991081731777716716694054300618367246485443621945344)) ∧ ((Valid f 2461217196357976064 ∧ Valid f 155374324583235584) ∧ (Valid f 155374187146379264 ∧ Valid f 2317102008284217344))) ∧ (((Valid f 2458965533983244288 ∧ Valid f 2458965396546387968) ∧ (Valid f 166153499473114486571941279079333888 ∧ Valid f 153122524771647488)) ∧ ((Valid f 166153499473114484266098407304593408 ∧ Valid f 166153499473114484266098269867737088) ∧ (Valid f 2314850345909485568 ∧ (Valid f 166153499473114486427826228442431488 ∧ Valid f 166153499473114486427826091005575168))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := (((Valid f 166153499473114484121983219230834688 ∧ Valid f 521481209941628438084722096232800809229175908778479680162851955034721612740649309049476612096) ∧ (Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982705796990743085056 ∧ Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982705796922024656896)) ∧ ((Valid f 521481209941628438084722096232800809229175908778479680162935031784458169981552875486137286656 ∧ Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982633739396706205696) ∧ (Valid f 837508813083208261092836650337643968847640930273338589184 ∧ Valid f 52871142927925560202256354954600313755903128705175650304))) ∧ (((Valid f 52871096160586789459715952377214809819571247283525648384 ∧ Valid f 788469002543552212214262927986748721892897907353304694784) ∧ (Valid f 788468955776213441471722525409363217956566025931654692864 ∧ Valid f 3831285620930740581142230026319562864828224363491753984)) ∧ ((Valid f 836742612080827711252550859341983461176888189702088163328 ∧ Valid f 836742565313488940510010456764597957240556308280438161408) ∧ (Valid f 56539106072908299383408085336548709170136961524088620915722959153610620928 ∧ (Valid f 52104895158206239619430161381554302148818506712275222528 ∧ Valid f 56539106072908298598770415181266008279556666141044965823985157585447682048))))
def RootsLRLRLR (f : Nat → Bool) : Prop := RootsLRLRLRL f ∧ RootsLRLRLRR f
def RootsLRLRL (f : Nat → Bool) : Prop := RootsLRLRLL f ∧ RootsLRLRLR f
def RootsLRLRRLL (f : Nat → Bool) : Prop := (((Valid f 56539106072908298598770368413927237537016263563659461887653276163797680128 ∧ Valid f 787702754773832891631436734413702710285813285360404267008) ∧ (Valid f 56539106072908299334368274796892660291563239173193373960979936233576726528 ∧ Valid f 56539106072908299334368228029553889549022836595807870024648054811926724608)) ∧ ((Valid f 56539106072908298549730557874271188658442541212764214932910253243763785728 ∧ Valid f 420286925466853028622399853425194188560329892537869271040) ∧ (Valid f 28269553036454149693619685478382912952463105804939520397913217974455500800 ∧ Valid f 28269553036454149693619662094713527581192904516246768429747277263630499840))) ∧ (((Valid f 28269553036454149301300827017072177135902756824724940883878376479549030400 ∧ Valid f 28269553036454149669099756824885503141906043340799144952375765803613552640) ∧ (Valid f 28269553036454149693236561593523252661050009018416514594370906978005286912 ∧ Valid f 12259964326927110866866776217202473468985941774487781376)) ∧ ((Valid f 9405767821763280896 ∧ Valid f 182395784916893696) ∧ (Valid f 9403516571705409536 ∧ (Valid f 9403516021957984256 ∧ Valid f 180144534859022336))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := (((Valid f 664613997892457936632047515243380736 ∧ Valid f 9261652633695813632) ∧ (Valid f 38281146596851712 ∧ Valid f 9259401383637942272)) ∧ ((Valid f 664613997892457945711304364022300672 ∧ Valid f 664613997892457936487932876923338752) ∧ (Valid f 2085924839766513752338888384931203236916703635113918720651407820138886450962377685716072136704 ∧ Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930603637481138028544))) ∧ (((Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930603637206264315904 ∧ Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679925991951462714834944) ∧ (Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930602511581235380224 ∧ Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930531579887104294912)) ∧ ((Valid f 3200616937098408880681407766203420729987736656680453144576 ∧ Valid f 62066256477278077119086584671246109620785450407801389056) ∧ (Valid f 62066069407922994148924974361704093875457924721201381376 ∧ (Valid f 3199850876400185514607802122761504163080153803078726844416 ∧ Valid f 3199850689330830431637640512451962147334826277392126836736))))
def RootsLRLRRL (f : Nat → Bool) : Prop := RootsLRLRRLL f ∧ RootsLRLRRLR f
def RootsLRLRRRL (f : Nat → Bool) : Prop := (((Valid f 226156424291633197386512769423069506278146531489924802035492880884816674816 ∧ Valid f 61300008709699628075319330919787526967875071119475081216) ∧ (Valid f 226156424291633194247962088801938702715825349957750181668541674612164919296 ∧ Valid f 226156424291633194247961901732583619745663739648208165923214148925564911616)) ∧ ((Valid f 3151577266862910015569514191406269423796163520729943375872 ∧ Valid f 3151577079793554932599352581096727408050835995043343368192) ∧ (Valid f 13026399172424129037031399564552787683884788770691612672 ∧ Valid f 3150811019095331566525746937654810841143253141441617068032))) ∧ (((Valid f 226156424291633197337473099187570641166252956692773495843919744934306906112 ∧ Valid f 226156424291633197337472912118215558196091346383231480098592219247706898432) ∧ (Valid f 226156424291633194198922231497084754633770164851056859731641012975055142912 ∧ Valid f 1606438544250200032644629996127199181539906037945026478080)) ∧ ((Valid f 113078212145816598699769584296319569964883005646180508890239339691371397120 ∧ Valid f 113078212145816598699769490761642028479802200491409501017575576848071393280) ∧ (Valid f 113078212145816597130494150451076626698641609725322190834099973711745515520 ∧ (Valid f 113078212145816598699386460412530345442999378770451217563784150047208243200 ∧ Valid f 113078212145816598675249655643892595923855413092833847921789008872816508928))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := (((Valid f 49039857307708443467467104868809893875943767097951125504 ∧ Valid f 189153383372816384) ∧ (Valid f 189151184383115264 ∧ Valid f 2658455991569831745996765304910249984)) ∧ ((Valid f 37073632132547477504 ∧ Valid f 180146184151629824) ∧ (Valid f 37046610534783254528 ∧ (Valid f 153124586387406848 ∧ Valid f 2658455991569831745960738706914541568)))) ∧ (((Valid f 2658455991569831745960736507924840448 ∧ Valid f 37037605534551769088) ∧ (Valid f 2658455991569831745951731507693355008 ∧ Valid f 8343699359066055009355553539724812947666814540455674882605631280555545803849240526886646317056)) ∧ ((Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722144333946909884416 ∧ Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722144332847415033856) ∧ (Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722139830347299291136 ∧ (Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722126319548417179648 ∧ Valid f 12618568283489728859722629421555645817916697932059780317184))))
def RootsLRLRRR (f : Nat → Bool) : Prop := RootsLRLRRRL f ∧ RootsLRLRRRR f
def RootsLRLRR (f : Nat → Bool) : Prop := RootsLRLRRL f ∧ RootsLRLRRR f
def RootsLRLR (f : Nat → Bool) : Prop := RootsLRLRL f ∧ RootsLRLRR f
def RootsLRL (f : Nat → Bool) : Prop := RootsLRLL f ∧ RootsLRLR f
def RootsLRRLLLL (f : Nat → Bool) : Prop := (((Valid f 64365561005205645473344695426947336448893106969173295104 ∧ Valid f 64364812727785313592698254188779273467583004222773264384) ∧ (Valid f 904625697166532776811013133096741612154722330340629892270249418193532616704 ∧ Valid f 12615504040696835395428206847787979550286366517652875116544)) ∧ ((Valid f 12615503292419415063547560406549811487305056414906475085824 ∧ Valid f 61300569934891849298275680421113005837251589815868063744) ∧ (Valid f 904625697166532776807948890303848147860299756572963624639918003786627416064 ∧ Valid f 904625697166532776807948142026427815979653315334795561658607901040227385344))) ∧ (((Valid f 12606309067451640062278056765625077695184654082919773503488 ∧ Valid f 12606308319174219730397410324386909632203343980173373472768) ∧ (Valid f 52105596689696516148125598258211150735539155082766450688 ∧ Valid f 904625697166532776798753917058652814710149674410061769538205569053525803008)) ∧ ((Valid f 904625697166532776798753168781232482829503233171893706556895466307125772288 ∧ Valid f 12603244076381326266102987750619243364573012565766468272128) ∧ (Valid f 904625697166532776795688925988339018535080659404227438926564051900220571648 ∧ (Valid f 6333804444548846799077019162879778175142499804449089781760 ∧ Valid f 452312848583266394707128604733324948358031200955703484543833011434469457920))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := (((Valid f 452312848583266394707128230594614782417707980336619453053177960061269442560 ∧ Valid f 452312848583266388430026869352353175293065617272270212319275547515965931520) ∧ (Valid f 452312848583266394705596109198168050270496693452786319238012252857816842240 ∧ Valid f 452312848583266394700998622575570383695421652371335391687156035491266035712)) ∧ ((Valid f 196159429230833773869868419475239575503775068391804502016 ∧ Valid f 12107927598185578496) ∧ (Valid f 12105684594464915456 ∧ Valid f 12105675798506110976))) ∧ (((Valid f 10633823966279326995336132280614649856 ∧ Valid f 2884564357423824896) ∧ (Valid f 2884555561465020416 ∧ Valid f 2882312557744357376)) ∧ ((Valid f 10633823966279326986112769039852896256 ∧ Valid f 10633823966279326986112760243894091776) ∧ (Valid f 9802093385064906752 ∧ (Valid f 9802084589106102272 ∧ Valid f 9799841585385439232))))
def RootsLRRLLL (f : Nat → Bool) : Prop := RootsLRRLLLL f ∧ RootsLRRLLLR f
def RootsLRRLLRL (f : Nat → Bool) : Prop := (((Valid f 578721348344348672 ∧ Valid f 10633823966279326983806926030773420032) ∧ (Valid f 33374797436264220037422214158899251790667258161822699530422525122222183215328850792682140729344 ∧ Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878820466020923194998784)) ∧ ((Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878820466016525215596544 ∧ Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878820464895023355265024) ∧ (Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878815854334904834719744 ∧ Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878819313099418655260672))) ∧ (((Valid f 4120114261617942195696415982493606240158980129990614450176 ∧ Valid f 4119351007002862504956413290126568488514795015779370663936) ∧ (Valid f 4119348013893181177433827525173896236589554604793770541056 ∧ Valid f 3618502788666131111105941295369006371681923829781298711800220260676807950336)) ∧ ((Valid f 981566387079955067467697752036310435055426663108445208576 ∧ Valid f 981563393970273739945111987083638183130186252122845085696) ∧ (Valid f 980800139355194049205109294716600431486001137911601299456 ∧ (Valid f 3618502788666131107967393420831019243453205599324002906696666793794638708736 ∧ Valid f 3618502788666131107967390427721337915930619834371330654771426382809038585856))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := (((Valid f 3335479537849960353906118785739185341093809954782458150912 ∧ Valid f 3335476544740279026383533020786513089168569543796858028032) ∧ (Valid f 3334713290125199335643530328419475337524384429585614241792 ∧ Valid f 3618502788666131110321306571601024529891626633026877812735050085468651651072)) ∧ ((Valid f 3618502788666131110321303578491343202369040868074205560809809674483051528192 ∧ Valid f 196928670202291898154814790329217284065016076914688786432) ∧ (Valid f 3618502788666131107182755703953356074140322637616909755706256207600882286592 ∧ Valid f 2158138342024900574711025799654624184816093418672105717760))) ∧ (((Valid f 1809251394333065555651434982762813171835073951958325422421426246613624422400 ∧ Valid f 1809251394333065555651433486207972508073781069481989296458806041120824360960) ∧ (Valid f 1809251394333065555651051858900432662703779723298470420636713484015202467840 ∧ Valid f 1809251394333065554082159548938978943959421954253341393907029307679739740160)) ∧ ((Valid f 1809251394333065555259116124323981587178632471104778846926220953516746211328 ∧ Valid f 784637716923335095479473677900958302015100273567218008064) ∧ (Valid f 39784799108190961664 ∧ (Valid f 39775827093308309504 ∧ Valid f 2891346145143947264))))
def RootsLRRLLR (f : Nat → Bool) : Prop := RootsLRRLLRL f ∧ RootsLRRLLRR f
def RootsLRRLL (f : Nat → Bool) : Prop := RootsLRRLLL f ∧ RootsLRRLLR f
def RootsLRRLRLL (f : Nat → Bool) : Prop := (((Valid f 2891310961308729344 ∧ Valid f 2882338946426077184) ∧ (Valid f 42535295865117307935804129691025014784 ∧ Valid f 39208373540259627008)) ∧ ((Valid f 39199366341541756928 ∧ Valid f 2314885393377394688) ∧ (Valid f 42535295865117307935236711321811550208 ∧ Valid f 133499189745056880149688856635597007162669032647290798121690100488888732861311079715086287241216))) ∧ (((Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277540628050504318976 ∧ Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277540610458586710016) ∧ (Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277536124451145383936 ∧ Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515259093883977063202816)) ∧ ((Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277252397674621042688 ∧ Valid f 13538065608009262174737637637845831328087941405369941622784) ∧ (Valid f 13535012589548943411777626868377680321511200948524966477824 ∧ (Valid f 13535000617110218101687283808566991313810239304582565986304 ∧ Valid f 983874109857313661822764716016648107673727537841264656384))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := (((Valid f 983862137418588351732421656205959099972765893898864164864 ∧ Valid f 14474011154664524428930235263321889128724806874635569000815428517431013801984) ∧ (Valid f 980809118958269588772410886737808093396025437053889019904 ∧ Valid f 14474011154664524428927182244861570365764796105167417994238688060586038657024)) ∧ ((Valid f 14474011154664524428927170272422845055674453045356728986537726416643638165504 ∧ Valid f 13341918151399841415624475142956741364375239819129832603648) ∧ (Valid f 13341906178961116105534132083146052356674278175187432112128 ∧ Valid f 13338853160500797342574121313677901350097537718342456967168))) ∧ (((Valid f 787714680809167592619259161316869136260064307658755145728 ∧ Valid f 14474011154664524428734087806712468369611644379746479037102726931190904782848) ∧ (Valid f 14474011154664524428734075834273743059521301319935790029401765287248504291328 ∧ Valid f 14474011154664524428731022815813424296561290550467639022825024830403529146368)) ∧ ((Valid f 7161357648868348994820090052554199922990384117392164782080 ∧ Valid f 7237005577332262221134544211819999383316282661769004873411715429158239600640) ∧ (Valid f 7237005577332262221134538225600636728271111131863660369561234607187039354880 ∧ (Valid f 7237005577332262221133011716370477346791105747129584866272864378764551782400 ∧ Valid f 7237005577332262214857442476524662471813674670949068759354127673422700871680))))
def RootsLRRLRL (f : Nat → Bool) : Prop := RootsLRRLRLL f ∧ RootsLRRLRLR f
def RootsLRRLRRL (f : Nat → Bool) : Prop := (((Valid f 7237005577332262221036464497295926348714529884419115387704883814066984845312 ∧ Valid f 3138550867693340381917894711603833208060401094268872032256) ∧ (Valid f 46693320938724786176 ∧ Valid f 46117000923909718016)) ∧ ((Valid f 9836002323665518592 ∧ Valid f 9835861588324646912) ∧ (Valid f 170141183460469231741523165302061268992 ∧ Valid f 9799973528794038272))) ∧ (((Valid f 170141183460469231741487136507189788672 ∧ Valid f 9259541573509578752) ∧ (Valid f 170141183460469231740946845287246200832 ∧ Valid f 170141183460469231740910816492374720512)) ∧ ((Valid f 533996758980227520598755426542388028650676130589163192486760401955554931445188113936995565174784 ∧ Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061053957588852433485824) ∧ (Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061053957518484763049984 ∧ (Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061053939574454997745664 ∧ Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061053669358477355515904))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := (((Valid f 15901173732024462794326208753711608089228037131777056178176 ∧ Valid f 15888961658183187742486165675839004062921075304397155598336) ∧ (Valid f 15888913768428286502124793436596248032117228728627553632256 ∧ Valid f 15705062193279281079483164032580966960886826609735123337216)) ∧ ((Valid f 15705014303524379839121791793338210930082980033965521371136 ∧ Valid f 15692802229683104787281748715465606903776018206585620791296) ∧ (Valid f 3347018151736753325681453605640873704185314328446555389952 ∧ (Valid f 3346970261981852085320081366398117673381467752676953423872 ∧ Valid f 57896044618658097715132462765595055193289622240116557276752118246805551972352)))) ∧ (((Valid f 3334758188140577033480038288525513647074505925297052844032 ∧ Valid f 57896044618658097715120250691753780141449579162243953250445156419425651392512) ∧ (Valid f 57896044618658097715120202801998878901088206923001197219641309843656049426432 ∧ Valid f 3150858723236670370477036645267476545040257230635020582912)) ∧ ((Valid f 57896044618658097714936351226849873478446577518985916148410907724763619131392 ∧ Valid f 57896044618658097714936303337094972238085205279743160117607061148994017165312) ∧ (Valid f 57896044618658097714924091263253697186245162201870556091300099321614116585472 ∧ (Valid f 9519886245467103026968189311380941080399672224717303971840 ∧ Valid f 28948022309329048865412632497273704580952959748240160882084997471781603246080))))
def RootsLRRLRR (f : Nat → Bool) : Prop := RootsLRRLRRL f ∧ RootsLRRLRRR f
def RootsLRRLR (f : Nat → Bool) : Prop := RootsLRRLRL f ∧ RootsLRRLRR f
def RootsLRRL (f : Nat → Bool) : Prop := RootsLRRLL f ∧ RootsLRRLR f
def RootsLRRRLLL (f : Nat → Bool) : Prop := (((Valid f 28948022309329048865412608552396253960772273628618782866683074183896802263040 ∧ Valid f 28948022309329048865406502515475616434852252089682480853529593270206851973120) ∧ (Valid f 28948022309329048865314552783023663103350751268053462302512468922875835842560 ∧ Valid f 28948022309329048859135530762252399226449896054583415674161712782231551868928)) ∧ ((Valid f 12554203470773361527671578846415332832241604377075488129024 ∧ Valid f 680564733841876926975171918057023995904) ∧ (Valid f 680564733841876926973010190235886157824 ∧ Valid f 680564733841876926966092661208245075968))) ∧ (((Valid f 231584178474632390863619362072765852711608916567201252421183851057544349876224 ∧ Valid f 231584178474632390862883764213150226059596909994169104013046856278896220831744) ∧ (Valid f 231584178474632390862834915917785125852236737682678687907819008969376618512384 ∧ Valid f 231584178474632390862834724358765520890791248725707663784603622666298210648064)) ∧ ((Valid f 231584178474632390860529851062380220773158488960466229107008472987222207889408 ∧ Valid f 231584178474632390860481002767015120565798316648975813001780625677702605570048) ∧ (Valid f 231584178474632390860480811207995515604352827692004788878565239374624197705728 ∧ (Valid f 231584178474632390859745404907399493913786310075943664593643630899054476525568 ∧ Valid f 231584178474632390859745213348379888952340821118972640470428244595976068661248))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := (((Valid f 14540413474168359243488546908495015261214855982129086464000 ∧ Valid f 50216813883093446110686315385661331328966417508301952516096) ∧ (Valid f 3099053004383204671496 ∧ Valid f 38516801625905543774216)) ∧ ((Valid f 633825300851984463696733667336 ∧ Valid f 40287689056981660729352) ∧ (Valid f 1054553091544962368327134882034255465612902711529411943858176 ∧ Valid f 13106588423487389434891850574592974984529425164900358208618496))) ∧ (((Valid f 3291260198711827551540494518950564684129823532481797742223425536 ∧ Valid f 215679573588289187772803351252310881252771319732125794486844408201216) ∧ (Valid f 13709190190084510788220086359220910960475251287568905521856512 ∧ Valid f 3291862800478424672893822754735192620105769358604466289536663552)) ∧ ((Valid f 215679574190890954369924704580546665880707295677951917155391721439232 ∧ Valid f 3303914835810367099960387470427751339624685881057837235801423872) ∧ (Valid f 215679586242926286312351771145262358439426814594474370526337986199552 ∧ (Valid f 107841439153297010134699224702658918651978615131847177748284167946240 ∧ Valid f 200867255532373784442745261542645325315865670033207810064384))))
def RootsLRRRLL (f : Nat → Bool) : Prop := RootsLRRRLLL f ∧ RootsLRRRLLR f
def RootsLRRRLRL (f : Nat → Bool) : Prop := (((Valid f 161298330180516319330304 ∧ Valid f 2535301210639061531681078902784) ∧ (Valid f 2535339886820556234075379073024 ∧ Valid f 38846776983896060233515008)) ∧ ((Valid f 2535301361607215030920049328128 ∧ Valid f 161150756227926642917408) ∧ (Valid f 2535339896117715247224993087488 ∧ Valid f 2535301210491487579091402489888))) ∧ (((Valid f 2535340037788709733314349498368 ∧ Valid f 2535339886672982281485702660128) ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282514234456598394401980416 ∧ Valid f 34175792574734561318320347298712833833643272357706444319152665725155515631914006227196897698775056)) ∧ ((Valid f 34175792574734561318320347298712833833643272357706444319152665725156783263171421342764327606681616 ∧ Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282438676592872480078561296) ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282509512090115524756766736 ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282514160669622099563773968 ∧ Valid f 54886977574221136598980142716527835142398996006393517780762624))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := (((Valid f 13167501418727581785021390816220414671723575425273983053839990784 ∧ Valid f 862718296813780631362792264421983943167020483209798524739462579093504) ∧ (Valid f 13215709560055351493287649678990649549799241515087466838899032064 ∧ Valid f 862718345021921959132500530680846713401898558875888338223247638134784)) ∧ ((Valid f 862731457636363112493148953091520217288735140052317605812783697362944 ∧ Valid f 13218873219329986380392622916859946213672957102231476712293531648) ∧ (Valid f 862718348185581233767387635654084582698562432591475482233121032634368 ∧ (Valid f 54836760760338043152880345436883643841901005150275622087426048 ∧ Valid f 862731460800022387128036058064758086585399013767904749822657091862528)))) ∧ (((Valid f 13167451201913698691575291018940770480423077434417865158146654208 ∧ Valid f 862718296763563817479698818322186663522829182711807668621566885756928) ∧ (Valid f 862731509008163714897744324323620856820277089433994563306442150903808 ∧ Valid f 13215659343241468399841549881711005358498743524231348943205695488)) ∧ ((Valid f 862718344971705145249407084581049433757707258377897482105351944798208 ∧ Valid f 862731457586146298610055506991722937644543839554326749694888004026368) ∧ (Valid f 431365756236561936415596052980488309215454475561247384325294601011200 ∧ (Valid f 6609562151699700923811593618736307995180216012218346545128407040 ∧ Valid f 431359174218332651591427433109202597684169560033198843724749497958400))))
def RootsLRRRLR (f : Nat → Bool) : Prop := RootsLRRRLRL f ∧ RootsLRRRLRR f
def RootsLRRRL (f : Nat → Bool) : Prop := RootsLRRRLL f ∧ RootsLRRRLR f
def RootsLRRRRLL (f : Nat → Bool) : Prop := (((Valid f 431365730525553228271751644314539349627587850621413477519517527572480 ∧ Valid f 431365754629623892156605777443970734745026888454458384261410057093120) ∧ (Valid f 431365756211453529474049329930589669393358825312251956266346754342912 ∧ Valid f 803469022129495137770981046170581301263462680132831240257536)) ∧ ((Valid f 616416399967078376800256 ∧ Valid f 155358773736687023062777856) ∧ (Valid f 10141205418094661226462326030336 ∧ Valid f 616268826014488700387456))) ∧ (((Valid f 10141359556136662091682101067776 ∧ Valid f 10141205408797502213312712015872) ∧ (Valid f 10141359546839503078532487053312 ∧ Valid f 10141360151154838933257397993472)) ∧ ((Valid f 10141205408649928260723035603072 ∧ Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130042549366016084157661184) ∧ (Valid f 136703170298938245273281389194851335334573089430825777276610662900622062527641636448410097344839744 ∧ (Valid f 136703170298938245273281389194851335334573089430825777276610662900627133052671296910679816976465984 ∧ Valid f 136703170298938245273281389194851335334573089430825777276610662900627133129740317911112426863984704))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := (((Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130042475579039789319454784 ∧ Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130037826999533214512447552) ∧ (Valid f 209755631589681324404336739365907380960476309532210177282932736 ∧ Valid f 52660213396203123918093979433381454727285182026602568321519845376)) ∧ ((Valid f 3450873177462843818247947066104104272464122323719519605593956476256256 ∧ Valid f 52865851249054391579917239894885737879076695190963210092162318336) ∧ (Valid f 3450873383100696669515608889364565776747274115232683966235727118729216 ∧ Valid f 209705414775798230958269609193487599752470802638405731337895936))) ∧ (((Valid f 3450925833558461282958202579007259792294620439938401036593871355641856 ∧ Valid f 52660163179389240824647912303209034946077176519708763875574808576) ∧ (Valid f 3450873177412627004364853620036974100044341115714012711789510531219456 ∧ Valid f 52862687589779756692812266657016441215202979603819200218767818752)) ∧ ((Valid f 3450873379937037394880721784391327907450610241517096822225853724229632 ∧ Valid f 3450925830394802008323315474034021922997956566222813892583997961142272) ∧ (Valid f 3450926036032654859590977297294483427281108357735978253225768603615232 ∧ (Valid f 52862637372965873599366199526844021433994974096925395772822781952 ∧ Valid f 3450873379886820580997628338324197735030829033511589928421407779192832))))
def RootsLRRRRL (f : Nat → Bool) : Prop := RootsLRRRRLL f ∧ RootsLRRRRLR f
def RootsLRRRRRL (f : Nat → Bool) : Prop := (((Valid f 3450925830344585194440222027966891750578175358217306998779552016105472 ∧ Valid f 1725463020050108392060773216130037486759838097685152290619231483985920) ∧ (Valid f 26433352467445202084250582559195130000916304211626704233593569280 ∧ Valid f 1725436691977191252764098736644894640634698435572958128217051071774720)) ∧ ((Valid f 1725462917206073559485395581466241648408371597925816663396123190231040 ∧ Valid f 1725463020024999985119226493096472400549947493682398843717008511467520) ∧ (Valid f 1725463018443170347801782940609853465901615556824605271712071814217728 ∧ Valid f 3213876088517980551083924184682325205053850720531324961030144))) ∧ (((Valid f 618982415854707670268248064 ∧ Valid f 40564819219699552865427321257984) ∧ (Valid f 12396212017532818686464 ∧ Valid f 621399677198126569912008704)) ∧ ((Valid f 40565438189128899745206065168384 ∧ Valid f 40565438187358012314129948213248) ∧ (Valid f 40565440604619355733029591973888 ∧ (Valid f 546812681195752981093125556779405341338292357723303109106442651602488250110548836919329628209807616 ∧ Valid f 546812681195752981093125556779405341338292357723303109106442651602508532518943562770138946286387456))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := (((Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520152193441848396108267776 ∧ Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520151307998132858049790208) ∧ (Valid f 826970491026782870550782241771070804322988715675469762866970624 ∧ Valid f 210628801549480553245309353017833260189621811583956902339814621184)) ∧ ((Valid f 13803492697799339941049361197851701397297769775961555969004879640264704 ∧ Valid f 4218212366179849473471875064259072324914030657684896516931584) ∧ (Valid f 211451352960885623892602394863850392796787864241399469422384513024 ∧ (Valid f 13803493520350751346120008490893547414430376942014213411571962210156544 ∧ Valid f 13803703322181809799890383249464323476619762240837081693004539157807104)))) ∧ (((Valid f 210628600682225020871525084497143581064789789556381684556034473984 ∧ Valid f 13803492697598472685516987413583180707618644943939528393787095860117504) ∧ (Valid f 211450750359119026771249066628065764860811918415276800875071275008 ∧ Valid f 13803493519748149579522887137565311629802440966068387288903414896918528)) ∧ ((Valid f 13803703321579208033293261896136087691991826264891255570335991844569088 ∧ Valid f 210627998080458423750171756261358953128813843730259016008721235968) ∧ (Valid f 13803492696995870918919866060254944922990708967993702271118548546879488 ∧ (Valid f 13803704144130619438363909189177933709124433430943913012903074414460928 ∧ Valid f 13803703321378340777760888111867567002312701432869227995118208064421888))))
def RootsLRRRRR (f : Nat → Bool) : Prop := RootsLRRRRRL f ∧ RootsLRRRRRR f
def RootsLRRRR (f : Nat → Bool) : Prop := RootsLRRRRL f ∧ RootsLRRRRR f
def RootsLRRR (f : Nat → Bool) : Prop := RootsLRRRL f ∧ RootsLRRRR f
def RootsLRR (f : Nat → Bool) : Prop := RootsLRRL f ∧ RootsLRRR f
def RootsLR (f : Nat → Bool) : Prop := RootsLRL f ∧ RootsLRR f
def RootsL (f : Nat → Bool) : Prop := RootsLL f ∧ RootsLR f
def RootsRLLLLLL (f : Nat → Bool) : Prop := (((Valid f 6901852074174415902271879331237792100759992631282347935791452803563520 ∧ Valid f 105727383852114837123469047878934240643905758585280131461241896960) ∧ (Valid f 6901746761882747345085181413297220716259433982833571286182731154718720 ∧ Valid f 6901851662798276571970368792582608747354126632245005426899019628544000)) ∧ ((Valid f 6901852074073982274505692439103531755920430215271334148182560913489920 ∧ Valid f 6901852073772681391207131762439413863606462227298421086848287256870912) ∧ (Valid f 12855504354071922204335696738729300820215402882125299844120576 ∧ Valid f 793505143074690072313856))) ∧ (((Valid f 2476673436139882650194149376 ∧ Valid f 162259277622570932513678406189056) ∧ (Valid f 793357569122100395902976 ∧ Valid f 2476069120804027925283209216)) ∧ ((Valid f 162261752898186593466913617084416 ∧ Valid f 162259277471602779014439435763712) ∧ (Valid f 162261753351533775822399557599232 ∧ (Valid f 162259277471455205061849759352832 ∧ Valid f 162261752747218439967674646659072))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := (((Valid f 162261752747070866015084970248192 ∧ Valid f 2187250724783011924372502227117621365353169430893212436425770606409953000437731604546362275539190784) ∧ (Valid f 2187250724783011924372502227117621365353169430893212436425770606410034128838206171942677789645210624 ∧ Valid f 2187250724783011924372502227117621365353169430893212436425770606410034130076146137441081769706128384)) ∧ ((Valid f 2187250724783011924372502227117621365353169430893212436425770606410034130075843979773154407250658304 ∧ Valid f 2187250724783011924372502227117621365353169430893212436425770606410034130076070653364332150220915712) ∧ (Valid f 270015808249393459737160317828700978555058921799064908606734336 ∧ Valid f 842768298939893003949635271100876773868384493307348399230818451456))) ∧ (((Valid f 55213971044290101734988413189265835132924189001093195396809390121025536 ∧ Valid f 269965591435510366291746529800769399196903094151529457627693056) ∧ (Valid f 842562661087041736287812010639372490716592980142987757460175978496 ∧ Valid f 55213970838652248883720751366005373628641037209580031036167619478552576)) ∧ ((Valid f 55214813336935380527331241264116156676713927039014416585501941690269696 ∧ Valid f 842562610870227853194366596851344559137234824315340222009196937216) ∧ (Valid f 55213970838602032069837657920591585600709457851424203388632168499511296 ∧ (Valid f 842716927139290599354264039000237242326435111630390905572364910592 ∧ Valid f 55213970992918301132583817818033734493392647051711518439315731667484672))))
def RootsRLLLLL (f : Nat → Bool) : Prop := RootsRLLLLLL f ∧ RootsRLLLLLR f
def RootsRLLLLRL (f : Nat → Bool) : Prop := (((Valid f 55214813491201432776194307716144517541465536881145903988650053879201792 ∧ Valid f 842716876922476716260818625212209310747076955802743370121385869312) ∧ (Valid f 55213970992868084318700724372619946465461067693555690791780280688443392 ∧ Valid f 55214813285563579924926645892884056037182385089632739628008283236728832)) ∧ ((Valid f 55214813285513363111043552447470268009250805731476911980472832257687552 ∧ Valid f 27607406777764585680218506091966843775248851156681421291758739783680000) ∧ (Valid f 421390602330530479482643207191109171456254586370669118773537013760 ∧ Valid f 27606985528597911451471714420204558237246616562886314693323853188300800))) ∧ (((Valid f 27607406777739477273276959369259949761283061477603507467991014294159360 ∧ Valid f 27607406674920550847643128457629719009141485581846925287670128972922880) ∧ (Valid f 27607406752053576972074661683643899441517290502912668989244185067388928 ∧ Valid f 51422017416287688817342786954917203280861611528501199376482304)) ∧ ((Valid f 2607336594354402863611904 ∧ Valid f 9906127060581586243350953984) ∧ (Valid f 649037109923599752110356199112704 ∧ (Valid f 9903709799238167343707193344 ∧ Valid f 649037107506338408691456555352064))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := (((Valid f 189484955125144514207744 ∧ Valid f 649047011026062395923297042694144) ∧ (Valid f 9903709208942356985001549824 ∧ Valid f 649047013406135103289598230396928)) ∧ ((Valid f 649047010988873759870698586636288 ∧ Valid f 649037107468559476828499393650688) ∧ (Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520304301502923260079464513536 ∧ Valid f 8749002899132047697490008908470485461412677723572849745703082425639812001750643076196476923443941376))) ∧ (((Valid f 8749002899132047697490008908470485461412677723572849745703082425640136515352541345781738979868020736 ∧ Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520304301207775354900111691776) ∧ (Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520303092577103645450289811456 ∧ Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520304282613457328600883662848)) ∧ ((Valid f 887230667686495005883605820233864401917571327942324494190772224 ∧ Valid f 3370880363194260936965476048952426155961235308870139661783037640704) ∧ (Valid f 220855883984327841628874819692027889450757243701708422333302420247937024 ∧ (Valid f 3370057811782855866318183007106409023354069256212697094700467748864 ∧ Valid f 220855883161776430223804172398986043433624636535655764890735337678045184))))
def RootsRLLLLR (f : Nat → Bool) : Prop := RootsRLLLLRL f ∧ RootsRLLLLRR f
def RootsRLLLL (f : Nat → Bool) : Prop := RootsRLLLLL f ∧ RootsRLLLLR f
def RootsRLLLRLL (f : Nat → Bool) : Prop := (((Valid f 64478389025891984808908822105005477318895359909615607704715264 ∧ Valid f 220859253154908956798246131991429175625916195853393307088072626524913664) ∧ (Valid f 3370057610915600333944401351954297297036636632902106952896551583744 ∧ Valid f 220855883161575562968271798617330891321898319103032454300593533761880064)) ∧ ((Valid f 3370867708557162397417056156000948969305740446521563622289459642368 ∧ Valid f 220855883971673204530335271272134937973570588206846073757262926669938688) ∧ (Valid f 220859253964805731104777230864578070165862147524583615954600215516807168 ∧ Valid f 220859253142254319699706583571536224148729540358530958512033132946915328))) ∧ (((Valid f 3370044956278501794395981459002820110381141770553530913402973585408 ∧ Valid f 220855883148920925869732250197437939844711663608170105724554040183881728) ∧ (Valid f 220859253142053452444174209789881072037003222925907647921891329030750208 ∧ Valid f 110429627014642060065334607835349649560525648475393505540067389016637440)) ∧ ((Valid f 1685465993039466378514040311038896216068867013303049507524029972480 ∧ Valid f 110427942017975363150347441148300507408516710100213079146327842635120640) ∧ (Valid f 110429627014541626437568420944522073504662489759081850244996487058554880 ∧ (Valid f 110429626603265920735033097298001150496096186176055521523712945773608960 ∧ Valid f 110429627008214307888298646734575597766069162011650675956976740269555712))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := (((Valid f 205688069665150755269371147819668813123446446114004797505929216 ∧ Valid f 3062454664140964921081856) ∧ (Valid f 2596188046370985495470617873350656 ∧ Valid f 39614725860157080503343644672)) ∧ ((Valid f 2596148429912016839176954736279552 ∧ Valid f 2596188043990912788104316685647872) ∧ (Valid f 39614723498973839068521070592 ∧ Valid f 2596188043955495039482794346545152))) ∧ (((Valid f 2596188043953133856241359523971072 ∧ Valid f 34996011596528190789960035633881941845650710894291398982812329702560546081213522565836401994591371264) ∧ (Valid f 34996011596528190789960035633881941845650710894291398982812329702559248006998888858929269370509082624 ∧ Valid f 34996011596528190789960035633881941845650710894291398982812329702560546061406481937270317596205400064)) ∧ ((Valid f 34996011596528190789960035633881941845650710894291398982812329702560546081213521385244781277180084224 ∧ Valid f 34996011596528190789960035633881941845650710894291398982812329702560546081213503676370470516010532864) ∧ (Valid f 34996011596528190789960035633881941845650710894291398982812329702560546081212313640016787365416681472 ∧ (Valid f 1042099321701955193688962416883243947735648641468141153692942336 ∧ Valid f 13481014629427999723032058734945652410185006598810257490309080416256))))
def RootsRLLLRL (f : Nat → Bool) : Prop := RootsRLLLRLL f ∧ RootsRLLLRLR f
def RootsRLLLRRL (f : Nat → Bool) : Prop := (((Valid f 883423533430488017471474448922650693750815314872197019032052857921601536 ∧ Valid f 13481002577392667780604992170229959851465487682287804119362815655936) ∧ (Valid f 883423533418435982139532021856085978058256595353280496578681911656841216 ∧ Valid f 883437013390966088437299860225858506827422832624230665368031067044315136)) ∧ ((Valid f 13480192680618361249506119021335419905513816491978937591773823762432 ∧ Valid f 883423532608539207833000922982937083518310643682090187712154322664947712) ∧ (Valid f 219347043041352172622628198203834006815048567787675402771628032 ∧ Valid f 883437012581069314130768761352709612287476880953040356501503478052421632))) ∧ (((Valid f 13480191877149339120010992400726973000244085998736577024558159101952 ∧ Valid f 883423532607735738810871427856316475071405373951596945351587107000287232) ∧ (Valid f 883437012569017278798826334286144896594918161434123834048132531787661312 ∧ Valid f 13480179825114007177583925836011280441524567082214123653611894341632)) ∧ ((Valid f 883423532595683703478929000789751759378846654432680422898216160735526912 ∧ Valid f 883437012568213809776696839159524288148012891703630591687565316123000832) ∧ (Valid f 441718506805156565739326016418668166215995763934255687009691144531476480 ∧ (Valid f 6740610560483343501641238513723558757445500734877047451684584816640 ∧ Valid f 441711766818489778079377349670471597607960010433533981434732959005409280))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := (((Valid f 441718506804754831228261268855357861992543129069009065829407536699146240 ∧ Valid f 441718506798728813562290055322075504146263769309550804602722063566766080) ∧ (Valid f 441718506393780426409024505885501056876290793473955650169458269070819328 ∧ Valid f 822752278660603021077484591278675252493785784456019190023716864)) ∧ ((Valid f 3173430276488401583734784 ∧ Valid f 3031759282002312227323904) ∧ (Valid f 2578412099646826286809088 ∧ (Valid f 1079862365742041465208800016450322515177991848367333508334485504 ∧ Valid f 1031654224414271756942541153680087637102325758553849723275444224)))) ∧ (((Valid f 53920921774649605343110421631268756752586186126433711246344825339904 ∧ Valid f 3533694130585209007492348777877294261150373105648519268809496540190081024) ∧ (Valid f 877388172165408690490512792815336027260194271150701611086512128 ∧ Valid f 53920767508597356480043969602907892000976343994946308098232636407808)) ∧ ((Valid f 3533694130430942955243485711425265900285621495806387781406348428001148928 ∧ Valid f 53920719300456028710335703344045121766098268328856494614447577366528) ∧ (Valid f 3533694130382734813915716003159007037515386617730721691592864642942107648 ∧ (Valid f 1766874025677965740468673401154389056216466957315707874007283456236584960 ∧ Valid f 3291009114642412084309938365114701009975143137824076760094867456))))
def RootsRLLLRR (f : Nat → Bool) : Prop := RootsRLLLRRL f ∧ RootsRLLLRRR f
def RootsRLLLR (f : Nat → Bool) : Prop := RootsRLLLRL f ∧ RootsRLLLRR f
def RootsRLLL (f : Nat → Bool) : Prop := RootsRLLLL f ∧ RootsRLLLR f
def RootsRLLRLLL (f : Nat → Bool) : Prop := (((Valid f 41538375071378158723501671984398336 ∧ Valid f 41538377392515732383589687420256256) ∧ (Valid f 41538377508572611066594088192049152 ∧ Valid f 14134776587338266044157033776452053794028592384279858021583203870982537216)) ∧ ((Valid f 14134777377180453558335934010837261421556834775993073525701538278314868736 ∧ Valid f 14134776534682170426692323520939150638508761886163639140152203956103151616) ∧ (Valid f 14134777416672562934044879022556521802933246895578734300907454998681485312 ∧ Valid f 14134776574174279802401268532658411019885174005749299915358120676469768192))) ∧ (((Valid f 14134776574174229585587385439390706295158033329550256842695751856241508352 ∧ Valid f 14134777364016467316580168767043618647413416397462515419476455083802099712) ∧ (Valid f 14134777364016417099766285673775913922686275721263472346814086263573839872 ∧ Valid f 457450292043702221265893691074895255708432377928647573313075281920)) ∧ ((Valid f 13164036458569648337239753460458804039900572551296307040379469824 ∧ Valid f 667327052427275304439906304) ∧ (Valid f 9951877937363437724886892544 ∧ (Valid f 48357623080395525695995904 ∧ Valid f 10561176550449210828938805248))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := (((Valid f 166153510034290444266376352768196608 ∧ Valid f 10561175960153400470235250688) ∧ (Valid f 657656236166168629747908608 ∧ Valid f 166153500130770129983334153577299968)) ∧ ((Valid f 166153509415321014919496574024286208 ∧ Valid f 9942206530806520691491340288) ∧ (Valid f 166153509415320424623686215320731648 ∧ Valid f 166153499511800700636454374833389568))) ∧ (((Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935202269414550879210838163456 ∧ Valid f 2239744742177804210557442280568444278121645497234649534899989100963791871185465712172494391269571690496) ∧ (Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935202269119402974031486386176 ∧ Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947930250509257409358111242715136)) ∧ ((Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947934892784404729534142114430976 ∧ Valid f 3597072962304156408150762633070368203892260602275005581280059326464) ∧ (Valid f 227079829777581966191170189938175912332942864732808243991212457984 ∧ (Valid f 227079628910326433818099371039267349628146692442158768710299418624 ∧ Valid f 3386448579834297567128711020448288881899795726749281581620541784064))))
def RootsRLLRLL (f : Nat → Bool) : Prop := RootsRLLRLLL f ∧ RootsRLLRLLR f
def RootsRLLRLRL (f : Nat → Bool) : Prop := (((Valid f 3386448378967042034755640201549380319194999554458632106339628744704 ∧ Valid f 16455246440467592796047758417188027635681816916434769050781876224) ∧ (Valid f 3593782154056769528440237137450515045527620445819112644402466521088 ∧ Valid f 56539109666690251736179516090226087211732987582314937203629819994725941248)) ∧ ((Valid f 3593781953189513996067166318551606482822824273528463169121553481728 ∧ Valid f 56539106296697119209605074130633644079540696022997199661432482705879072768) ∧ (Valid f 223788820662939554107573875419414191263506535986265831832706613248 ∧ Valid f 56539106296696918342349541757562825180632133318201027370783007424966033408))) ∧ (((Valid f 56539109456065869266320675068174474589653665589850061677905820335208398848 ∧ Valid f 3383157570719655155045114705929527160830359398002739169462035939328) ∧ (Valid f 56539109456065668399065142695103655690745102885053889387256345054295359488 ∧ Valid f 56539106086072535872490700735511212558552811325736151845059007765448491008)) ∧ ((Valid f 28269554841572749088323554442780110891284017638733805567669920738658222080 ∧ Valid f 1805118599814990794431250226561220765258988473730086595302071992320) ∧ (Valid f 28269554841572648654695788256244701441829736286335719422345183098201702400 ∧ (Valid f 28269553156576082391408567276448479875733590506676850651246514453778268160 ∧ Valid f 28269554736260457419766367745218895130790075290103281659483183268442931200))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := (((Valid f 28269554839927244531002348400981953631903157104015641194398714659405299712 ∧ Valid f 52656145834278593348959013841835216159602290205185228161517879296) ∧ (Valid f 40397465188242448501981577216 ∧ Valid f 783386292293521140032208896)) ∧ ((Valid f 40387796142868772903406534656 ∧ Valid f 664614038280251718137434998724100096) ∧ (Valid f 40387793781685531468592316416 ∧ Valid f 664613998666172822188507636774731776))) ∧ (((Valid f 773714885736604106642948096 ∧ Valid f 39778497529782999799354621952) ∧ (Valid f 164416272650831002591035392 ∧ Valid f 664614037661284059677986296097144832)) ∧ ((Valid f 39768826123226082765965361152 ∧ Valid f 664614037661281698494744861282926592) ∧ (Valid f 664613998047202802545817499333558272 ∧ (Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866115518904106087081836544 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855167484740919886550678154322015944704))))
def RootsRLLRLR (f : Nat → Bool) : Prop := RootsRLLRLRL f ∧ RootsRLLRLRR f
def RootsRLLRL (f : Nat → Bool) : Prop := RootsRLLRLL f ∧ RootsRLLRLR f
def RootsRLLRRLL (f : Nat → Bool) : Prop := (((Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866114338312485369674727424 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791720059074890338021688700043264) ∧ (Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739861279815625647570387206144 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739556630509082761018361249792)) ∧ ((Valid f 13746545071861355276162612551084106118625775421502926178414279786496 ∧ Valid f 266572541755057508324242778555336952388504471334136829258892312576) ∧ (Valid f 266571738286035378831959502959702701569319782171538928135240155136 ∧ Valid f 13743254866215734993573440383700037588197111210873155910084000219136))) ∧ (((Valid f 226156438034887256933374944173396182744909356415889176411224612453037899776 ∧ Valid f 13743254062746712864081157108104403337377926521710558008960348061696) ∧ (Valid f 226156424554914726827077176335026410216140190178618226242435263297650425856 ∧ Valid f 263281532640415096242787335575634171140655571541768659804960587776)) ∧ ((Valid f 226156424554913923358055046842743134620505939359433537079837362173998268416 ∧ Valid f 13535921291993263032261914266697811424569286491803324847302075482112) ∧ (Valid f 13535920488524240902769630991102177173750101802640726946178423324672 ∧ (Valid f 55947958417943134931261218573408007512830852471937597023035850752 ∧ Valid f 226156437824263477065282700272697898358614662359400246711623281340833595392))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := (((Valid f 13532630282878620620180458823718108643321437592010956677848143757312 ∧ Valid f 226156437824262673596260570780414622762980411540215557549025380217181437952) ∧ (Valid f 226156424344290143489962802942044850234211245302944607380236031061793964032 ∧ Valid f 113078219045417607675659039550901452966452722083301728472131609601654128640)) ∧ ((Valid f 6899601010582327999504781915646199712564320401121798307855309209600 ∧ Valid f 113078219045417205941147974804759815168635596673709383890832659039828049920) ∧ (Valid f 113078212305430940887999090885574928904251013555073908806437984462134312960 ∧ Valid f 113078219043772103118337833510173731476601331459377278575947524874688266240))) ∧ (((Valid f 113078218940105316007101852854410672975488249645464919041031993483725897728 ∧ Valid f 210624583337114373395836055367340864638409160820740912646071517184) ∧ (Valid f 159268723179309705992490450944 ∧ Valid f 812407595513996544692977664)) ∧ ((Valid f 2658455992382229896588644925963239424 ∧ Valid f 812398150781030805436104704) ∧ (Valid f 2658455992343553715093942531663069184 ∧ (Valid f 773721969286328411135934464 ∧ Valid f 159113990119131999197418487808))))
def RootsRLLRRL (f : Nat → Bool) : Prop := RootsRLLRRLL f ∧ RootsRLLRRLR f
def RootsRLLRRRL (f : Nat → Bool) : Prop := (((Valid f 2658455992227496836410938130891276288 ∧ Valid f 657665090603324010364141568) ∧ (Valid f 2658455992227487391677972391634403328 ∧ Valid f 159075304492904331063861444608)) ∧ ((Valid f 2658455992188811210183269997334233088 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958303893288786380340609417216) ∧ (Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958303888566419897470980980736 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166879075730774522042747082244096))) ∧ (((Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958284550475672546273830895616 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958226522036331044073444999168) ∧ (Valid f 54196338099931242204416064996708896232111388470507586379249786814464 ∧ Valid f 276447979506051133062585906593819567162304669832428982628236918784)) ∧ ((Valid f 904625697442977542376610935462409102773306640037416531984703792104387641344 ∧ Valid f 276444765629962615093452804211282563885565913182037378133628289024) ∧ (Valid f 54183177277348761074059376327172622110396731627988505305928668545024 ∧ (Valid f 54183174063472672556090243224790085107119992871338113701434059915264 ∧ Valid f 904625697429816719794129805105720433237032518322759689465622718783269371904))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := (((Valid f 263283943047481484736764134675008442170909070662956304812510019584 ∧ Valid f 904625697429813505918041287136587330854495515046020932815231114288660742144) ∧ (Valid f 54143685167973052129047657066791245698277145967213299389208301928448 ∧ Valid f 54143681954096963611078523964408708695000407210562907784713693298688)) ∧ ((Valid f 904625697390324610418420860094001172855656106203174028690416802062902755328 ∧ Valid f 223791833671772539725044874293632030051323409887750388092143403008) ∧ (Valid f 904625697390321396542332342124868070473119102926435272040025197568294125568 ∧ (Valid f 54130521131514482480721835294872434573285750368043826711392575029248 ∧ Valid f 904625697377160573959851211768179400936844981211778429520944124247175856128)))) ∧ (((Valid f 452312875786749336945546708086413208052046767137350306136467271202950348800 ∧ Valid f 27203482948572222547901935058771034729061424996735134064217570672640) ∧ (Valid f 452312875786747730007502449101846656860778265498980927811271468955646033920 ∧ Valid f 452312848826802669794906913425107111803239933024439027473692770644871086080)) ∧ ((Valid f 452312875780167318716261883923502322092641204641652506551730932295086899200 ∧ Valid f 452312875760421264028407411417642691901952998581859676164127973934903590912) ∧ (Valid f 842498333348457493583344221469363458553636643282963650584286068736 ∧ (Valid f 52003153056542888579160866816 ∧ Valid f 51993519428917834502924926976))))
def RootsRLLRRR (f : Nat → Bool) : Prop := RootsRLLRRRL f ∧ RootsRLLRRRR f
def RootsRLLRR (f : Nat → Bool) : Prop := RootsRLLRRL f ∧ RootsRLLRRR f
def RootsRLLR (f : Nat → Bool) : Prop := RootsRLLRL f ∧ RootsRLLRR f
def RootsRLL (f : Nat → Bool) : Prop := RootsRLLL f ∧ RootsRLLR f
def RootsRLRLLLL (f : Nat → Bool) : Prop := (((Valid f 10633824018272808633216428028005974016 ∧ Valid f 51993481649985971545897435136) ∧ (Valid f 12389071799410719782523109376 ∧ Valid f 12379438171785665706287169536)) ∧ ((Valid f 10633823978658727376084259231368216576 ∧ Valid f 42099670521191709337129582592) ∧ (Valid f 42099632742259846380102090752 ∧ Valid f 10633824008369326097865248785974689792))) ∧ (((Valid f 42089999114634792303866150912 ∧ Valid f 10633824008369288318933385828947197952) ∧ (Valid f 2485589264059540540491825152 ∧ Valid f 10633823968755244840733079989336932352)) ∧ ((Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540679703324797553667037200384 ∧ Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540679684435331622188523454464) ∧ (Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540674867621519095150405484544 ∧ (Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667520872662696231469268718321664 ∧ Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667535727943167656032567507812352))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := (((Valid f 17695756009432249777334538589221747330584341499023517850450941444096 ∧ Valid f 17692477855821961437172432986553371358875196204916200953066926637056) ∧ (Valid f 3618502806358596107304200646771725771271319650375643653525300190971529527296 ∧ Valid f 17692465000317607365295900577023223345768241178314634535088492118016)) ∧ ((Valid f 4215795531361283951923235381408670723066589465377181872241818730496 ∧ Valid f 4215782675856929880046702971878522709959634438775615454263384211456) ∧ (Valid f 3618502792878635629233234821360422563458243042857891619878964212762406813696 ∧ Valid f 4212504522246641539884597369210146738250489144668298556879369404416))) ∧ (((Valid f 3618502792878622773728880749483890153928095029750936593277397794783972294656 ∧ Valid f 14325775531542773874923366039041032225680518623829896552655672573952) ∧ (Valid f 14325762676038419803046833629510884212573563597228330134677238054912 ∧ Valid f 3618502802988615629414724744360553221090604545471820778331678893176260657152)) ∧ ((Valid f 14322484522428131462884728026842508240864418303121013237293223247872 ∧ Valid f 3618502802988602773910370672484020811560456532364865751730112475197826138112) ∧ (Valid f 845802197967453977635530421697807605055811563581994156468115341312 ∧ (Valid f 3618502789508642295839404847072717603747379924847113718083776496988703424512 ∧ Valid f 1809251403602199152635827312180792133401268269618795033042455251537698488320))))
def RootsRLRLLL (f : Nat → Bool) : Prop := RootsRLRLLLL f ∧ RootsRLRLLLR f
def RootsRLRLLRL (f : Nat → Bool) : Prop := (((Valid f 9269133599142530671442879536277220117315093795437122423596179783680 ∧ Valid f 1809251403602192724883650276242525928636194263065317519741672042548481228800) ∧ (Valid f 1809251403600553648078506106161473127302006277210744872688013593856473825280 ∧ Valid f 1809251396862212485848167363536874324729655959306441502918504053443919872000)) ∧ ((Valid f 1809251401917202485938912325036939653545836710613406082144861393650846793728 ∧ Valid f 3369993333393829974333376885877453834214546573131854602337144274944) ∧ (Valid f 170835725421382477936616013824 ∧ Valid f 12418237134808922711228678144))) ∧ (((Valid f 12418086019081470883118710784 ∧ Valid f 12379551508581254578174951424) ∧ (Valid f 42535295877496708325775628678499139584 ∧ Valid f 168398530969039385520408363008)) ∧ ((Valid f 168359996458539169215464603648 ∧ Valid f 9942357056238162161967300608) ∧ (Valid f 42535295875020979362932319957347729408 ∧ (Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670144149712709909510544661938176 ∧ Valid f 573374653997517877902705223825521735199141247292070280934397209846730719022211591058743448597580444860416))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := (((Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670144149637152045784630606954496 ∧ Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670144130369896795676478135074816) ∧ (Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670064921550195645172951386423296 ∧ Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670142911772670624130270031249408)) ∧ ((Valid f 58145549037502136705587991034846537444069954548028178051286448472064 ∧ Valid f 58132436423060983344939568624173033557233373371598910461750389243904) ∧ (Valid f 58132385001043567057433438986052441504805553265192644789836651167744 ∧ Valid f 4225707125218273403942778203594231013998946413442834138449957617664))) ∧ (((Valid f 14474011158890180131147230242339949342466024180000736207879231090068369178624 ∧ Valid f 4225655703200857116436648565473638961571126307036568466536219541504) ∧ (Valid f 14474011158877067516706076881691526931792520293164155031449963500532309950464 ∧ Valid f 4212543088759703755788226154800135074734545130607300877000160313344)) ∧ ((Valid f 14474011158877016094688660594185397293671928240736334925043697828618571874304 ∧ Valid f 57303102126171095499693464156164128902722074495319586210622690295808) ∧ (Valid f 57303050704153679212187334518043536850294254388913320538708952219648 ∧ (Valid f 57289938089712525851538912107370032963457673212484052949172892991488 ∧ Valid f 14474011158047733219816189036445422463783615638652856155170639249404611002368))))
def RootsRLRLLR (f : Nat → Bool) : Prop := RootsRLRLLRL f ∧ RootsRLRLLRR f
def RootsRLRLL (f : Nat → Bool) : Prop := RootsRLRLLL f ∧ RootsRLRLLR f
def RootsRLRLRLL (f : Nat → Bool) : Prop := (((Valid f 3383208791869815910542121686791230420223246254327976625872461365248 ∧ Valid f 14474011158047681797798772748939292825663023586225036048764373577490872926208) ∧ (Valid f 14474011158034569183357619388290870414989519699388454872335105987954813698048 ∧ Valid f 7237005608090059110429878046848086872584847139341474408136874330892135301120)) ∧ ((Valid f 30757796896456691483896436484088654530126669457715543019126060482560 ∧ Valid f 7237005608090033399421169903095022053524551113127564354933741494935266263040) ∧ (Valid f 7237005608083477092200593222770810848187799169709273766719107700167236648960 ∧ Valid f 7237005581130112443279238252272415637898397898092060287641069538517020835840))) ∧ (((Valid f 7237005607668809943755649300147758614183346842453624328579445574603387174912 ∧ Valid f 13479973333575319897333507543509815336858186292527418409348577099776) ∧ (Valid f 200701028869142277068020514816 ∧ Valid f 200546890827141411848245477376)) ∧ ((Valid f 200546286364231604535805607936 ∧ Valid f 42245308303523409195519967232) ∧ (Valid f 170141183502713935572300905596816719872 ∧ (Valid f 42244703840613601883080097792 ∧ Valid f 170141183502559797530300040377041682432))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := (((Valid f 42090565798612736663305060352 ∧ Valid f 170141183502559193067390233064601812992) ∧ (Valid f 39769428224952648647869202432 ∧ Valid f 170141183500238055493730145049165955072)) ∧ ((Valid f 170141183500083917451729279829390917632 ∧ Valid f 2293498615990071511610820895302086940796564989168281123737588839387007946680335200543178988888573318529024) ∧ (Valid f 2293498615990071511610820895302086940796564989168281123737588839386922876088604965927313145236716450217984 ∧ Valid f 2293498615990071511610820895302086940796564989168281123737588839387007946680335200240947533984917098594304))) ∧ (((Valid f 2293498615990071511610820895302086940796564989168281123737588839387007946680335123171926533552307211075584 ∧ Valid f 2293498615990071511610820895302086940796564989168281123737588839387007946680333962603139703508299493146624) ∧ (Valid f 2293498615990071511610820895302086940796564989168281123737588839387007946680255972380664724550980848320512 ∧ Valid f 68295021147059335573599840952860275358803469367256098648420668932096)) ∧ ((Valid f 68242570689294722131006151310166259811457144661539028290276432019456 ∧ Valid f 68242365001225056980981632757683891601745864235913965602621479714816) ∧ (Valid f 67452728501780543230771766102538731569065431446034909955869099687936 ∧ (Valid f 67452522813710878080747247550056363359354151020409847268214147383296 ∧ Valid f 67400072355946264638153557907362347812007826314692776910069910470656))))
def RootsRLRLRL (f : Nat → Bool) : Prop := RootsRLRLRLL f ∧ RootsRLRLRLR f
def RootsRLRLRRL (f : Nat → Bool) : Prop := (((Valid f 14375333500827721135021080149968833680342303364158157883696367009792 ∧ Valid f 57896044633033225524543548488609764705456006344349462541903745690170013253632) ∧ (Valid f 14375127812758055984996561597486465470631022938533095196041414705152 ∧ Valid f 57896044632980775066778935046016075062761990797003137836186675332025776340992)) ∧ ((Valid f 14322677354993442542402871954792449923284698232816024837897177792512 ∧ Valid f 57896044632980569378709269895991556510279622587291857410561612644370824036352) ∧ (Valid f 57896044632190932879264756145781689855134462554611424620682556997618444009472 ∧ Valid f 13532835167479263642168486747164921680892985017311906503489845460992))) ∧ (((Valid f 57896044632190727191195090995757171302652094344900144195057494309963491704832 ∧ Valid f 57896044632138276733430477553163481659958078797553819489340423951819254792192) ∧ (Valid f 28948022350216648940244906563016285897076451348627723220119190545205978726400 ∧ Valid f 40887600084352160311209684343091680911768503418433865298141679452160)) ∧ ((Valid f 28948022350216546096210073988004026620835267243772083007306659201378502574080 ∧ Valid f 28948022350190320867327767266707181799488259470098920654448124022306384117760) ∧ (Valid f 28948022349795399773570677816589989195674495348903064046696064855102717952000 ∧ (Valid f 28948022323256702273094266768714646219389546404541500005757688819016351612928 ∧ Valid f 53919893334301279589334030174039261347432745170109673637394308399104))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := (((Valid f 680564734049850853526693101046589292544 ∧ Valid f 680564734040566303232052748984845860864) ∧ (Valid f 680564734010855742289203622387266879488 ∧ Valid f 680564734010239190121200161508166729728)) ∧ ((Valid f 231584178545402250848412399478376730309966499849578632188084170778723236184064 ∧ Valid f 231584178542242882098355683877439189479456386880011779326067697441093906857984) ∧ (Valid f 231584178542033080267297230107064430908680324690626480503199416008516959207424 ∧ (Valid f 231584178542032257515018569506966356698750851851781358800699165257897149988864 ∧ Valid f 231584178532132902098174193954439058821824025377397850167614982760680053014528)))) ∧ (((Valid f 231584178531923100267115740184064300251047963188012551344746701328103105363968 ∧ Valid f 231584178531922277514837079583966226041118490349167429642246450577483296145408) ∧ (Valid f 231584178528763731517059024583126759420537850218445698482730227990473776037888 ∧ Valid f 231584178528762908764780363983028685210608377379600576780229977239853966819328)) ∧ ((Valid f 62450600335593742014837430796043108620934722089208314388428179374080 ∧ Valid f 215679573337205118357336120696157045389730980680438694549577233596416) ∧ (Valid f 41551685199581017436959686017417216 ∧ (Valid f 41703803271608404965139290402062336 ∧ Valid f 41711409175209774341548270621294592))))
def RootsRLRLRR (f : Nat → Bool) : Prop := RootsRLRLRRL f ∧ RootsRLRLRRR f
def RootsRLRLR (f : Nat → Bool) : Prop := RootsRLRLRL f ∧ RootsRLRLRR f
def RootsRLRL (f : Nat → Bool) : Prop := RootsRLRLL f ∧ RootsRLRLR f
def RootsRLRRLLL (f : Nat → Bool) : Prop := (((Valid f 36695977855841144185773134324833391052745039826692497979801421430190766017503858645836232580142343875723264 ∧ Valid f 14139305789267155944151884064477967424573042215267938481149675016862826496) ∧ (Valid f 14191068886868085172557644733445045115466425532559216380313393948541321216 ∧ Valid f 14135854916093810879072049779992939598162202322113182106715649467027030016)) ∧ ((Valid f 14135854916093760662258178378559927559070162290260515018136251002211270656 ∧ Valid f 14193657041748131633977932766893399000011094698423780275271579895125245952) ∧ (Valid f 14138443070973857340492337813441293482706871487977746001673835413610954752 ∧ Valid f 14138443070973807123678466412008281443614831456125078913094436948795195392))) ∧ (((Valid f 14190206168574786568898098482408371173600254805269023900837554345289449472 ∧ Valid f 14190206168574736352084227080975359134508214773416356812258155880473690112) ∧ (Valid f 29979460693896619858617113506370496078450150002860391152843694465351680 ∧ Valid f 862718293348820473429344482784628181558923922721754778198308934385664)) ∧ ((Valid f 692771053024727367917948301737984 ∧ Valid f 43733945708464210161994966237184) ∧ (Valid f 652206233817424027070191238119424 ∧ (Valid f 3169126501160869314237902618624 ∧ Valid f 166845636700839097366193082485178368))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := (((Valid f 692137227725203549027558655787008 ∧ Valid f 692137227724613253217337389088768) ∧ (Valid f 166196599593522834208437129149677568 ∧ Valid f 166196599593522243912626907882979328)) ∧ ((Valid f 43100120408350095461384053587968 ∧ Valid f 166805071881632384321155546688258048) ∧ (Valid f 651572408517900208179801592168448 ∧ Valid f 166156034774315530867589372086059008))) ∧ (((Valid f 146783911423364576743092537299333564210980159306769991919205685720763064153087430630151316516801635413917696 ∧ Valid f 146783911423364576743092537299333564210980159306769991919205685720763064153087430630151021368896524780568576) ∧ (Valid f 146783911423364576743092537299333564210980159306769991919205685720763064070010680893594074460313762865872896 ∧ Valid f 146783911423364576743092537299333564210980159306769991919205685720763064152762912076492889790018548112818176)) ∧ ((Valid f 146783911423364576743092537299333564210980159306769991919205685720763064153067148220547664846377756882108416 ∧ Valid f 146783911423364576743092537299333564210980159306769991919205685720763064153087113717501259459451329957593088) ∧ (Valid f 235737773657565194364568379920899650610283190830694765774769968019144704 ∧ (Valid f 14881890560468020422188566112477581393390349046557671383792041961979904 ∧ Valid f 14881890560267153166702960380429425025230221635889317066198182698942464))))
def RootsRLRRLL (f : Nat → Bool) : Prop := RootsRLRRLLL f ∧ RootsRLRRLLR f
def RootsRLRRLRL (f : Nat → Bool) : Prop := (((Valid f 221934280964184934045231241980788344966923618211669268038667768675958784 ∧ Valid f 221934280963984066789745636248740188598763490801000913721073909412921344) ∧ (Valid f 1078397866886892847365822440318119381870649016863819330095983355756544 ∧ Valid f 56774628166992526535911731067573596000044378793695121101086319580500983808)) ∧ ((Valid f 235522094084428856501743417584646238826436739000629716569143988241563648 ∧ Valid f 235522094084227989246257811852598082458276611589961362251550128978526208) ∧ (Valid f 56553772283895429361969351253765173930827485951910984006695341654443819008 ∧ Valid f 56553772283895228494713865648033125774459325824500315652377747795180781568))) ∧ (((Valid f 14666210987130815303877998044176013241383769805824267860572202921361408 ∧ Valid f 56760824674299146275592393929633484694401019221076095603350217381157797888) ∧ (Valid f 56760824674298945408336908323901436538032859093665427249032623521894760448 ∧ Valid f 221718601390847728926920673912486776814917038970935864515447929635340288)) ∧ ((Valid f 56539968791201848234394528510093014468815966251881290154641645595837595648 ∧ Valid f 28387853282429706714379525060980759765266433462398668999679893287007682560) ∧ (Valid f 28387853282429606280751782258114735687082353398693334822521096357376163840 ∧ (Valid f 118300245975557441046788433120260806473382371346089130262508561246453760 ∧ Valid f 28277425340881057693780592351210524652473906977801266275325607394347581440))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := (((Valid f 28380951536082916150592113689144680034260673612383822073653045257704570880 ∧ Valid f 28387745442643038111820369776946608981190430172778302297918283367487373312) ∧ (Valid f 3450873173395281893717377931138512726235695690887019112793235737542656 ∧ Valid f 2647488278576657105025864644427776)) ∧ ((Valid f 51339849309243290761166235631616 ∧ Valid f 2646854453278904173566551115431936) ∧ (Valid f 2646854453276542990325666048638976 ∧ (Valid f 50706024011490359301852706635776 ∧ Valid f 2606923459371714947419404964462592)))) ∧ (((Valid f 2606923459369353764178519897669632 ∧ Valid f 10775030104301133154706555666432) ∧ (Valid f 667220287526527176101381301686239232 ∧ Valid f 2606289634071600832719206368673792)) ∧ ((Valid f 664624139097262123470357488344236032 ∧ Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287924553844139883883577374408704) ∧ (Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287924553842959292263134841012224 ∧ (Valid f 587135645693458306972370149197334256843920637227079967676822742883052256279980925607615171657932087182229504 ∧ Valid f 587135645693458306972370149197334256843920637227079967676822742883052256610989850339210432976751228170010624))))
def RootsRLRRLR (f : Nat → Bool) : Prop := RootsRLRRLRL f ∧ RootsRLRRLRR f
def RootsRLRRL (f : Nat → Bool) : Prop := RootsRLRRLL f ∧ RootsRLRRLR f
def RootsRLRRRLL (f : Nat → Bool) : Prop := (((Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287607641194082826533478076514304 ∧ Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612267642144240488213459905001029632) ∧ (Valid f 900893577829505779378592976147847978590258818023615770028558240087801856 ∧ Valid f 17470045441117083609073720914159701722687450887067392464646535859142656)) ∧ ((Valid f 17470045440313614587131297985967076250046941244393975194271098806992896 ∧ Valid f 227057102189889362760922315735120721847462808520947462085014303176661139456) ∧ (Valid f 900677898256972043282365135164922802591040302169496546945600807623458816 ∧ Valid f 900677898256168574260422712236730177118399792526823129675225370571309056))) ∧ (((Valid f 226173678657500974065152796479887033570595237153810913707450391472432480256 ∧ Valid f 226173678657500170596130854056958840945122596644168240290180016035380330496) ∧ (Valid f 17254365867779878490903457003041900250828425390274752111313666342649856 ∧ Valid f 887090085136728120825852959561064908731527181380536098415124588057853952)) ∧ ((Valid f 887090085135924651803910536632872283258886671737862681144749151005704192 ∧ Valid f 3666552747535956034391281399184006391315304601314303580837446777044992) ∧ (Valid f 227043298697196585102369575718533938777604076884304382413400869524631191552 ∧ (Valid f 227043298697195781633347633295605746152131436374661708996130494087579041792 ∧ Valid f 886874405563390915707682695649947107259668155883743458061791718541361152))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := (((Valid f 226159875164807392937578114040372057875263865007525160618566582383350382592 ∧ Valid f 113530384371318449358478259972155163749140296876945094352184312332036341760) ∧ (Valid f 113530384371318047623967288760691067436403976622123757643549124613510266880 ∧ Valid f 452172225501852265147313460713167913968092512734774874514773428991426560)) ∧ ((Valid f 113088672605123853276082529133074223297970190938555483454767168761395937280 ∧ Valid f 113530276531531780755919174840199604848404367364196698032007645897278095360) ∧ (Valid f 113523482624971658794690918752397675901474610803802217807742407787495292928 ∧ Valid f 13803492693581127574869511724554050904942782763548076451172942950170624))) ∧ (((Valid f 53241325219030367828600825053184 ∧ Valid f 53241325209585634865060557881344) ∧ (Valid f 10435299741088229166086600077082624 ∧ Valid f 2658506697593840874983676187712159744)) ∧ ((Valid f 50706024018573909027806441897984 ∧ Valid f 10427693837486859789677619857850368) ∧ (Valid f 10427693837477415056714079590678528 ∧ (Valid f 2658499091690239505607267207492927488 ∧ Valid f 43100120417204532618826222665728))))
def RootsRLRRRL (f : Nat → Bool) : Prop := RootsRLRRRLL f ∧ RootsRLRRRLR f
def RootsRLRRRRL (f : Nat → Bool) : Prop := (((Valid f 10425158536286403330876825474695168 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449075639179362865771444507305312256) ∧ (Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449075639179358143404962737171726336 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209025119847643394446992867638546536595456)) ∧ ((Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026443883342320828038142915110487719936 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449074371528762637542044110113734656) ∧ (Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449070568576961952853839620004118528 ∧ Valid f 3551811213717093889108611235624314223467651954803185180950514028672712704))) ∧ (((Valid f 904643814250693101976590336614512757295484439361368853822969676687908798464 ∧ Valid f 18117084163539106030534214689561115997366486256991670694867211758075904) ∧ (Valid f 18117084160325229942764522976790614106804447686298001613365463549476864 ∧ Valid f 3550948495426958944723699871692613519470777891386708288618684298815340544)) ∧ ((Valid f 3550948495423745068635930179979843017580215852816014619537182550606741504 ∧ Valid f 904642951532402967032205425250581056591487565297952376930637846958051426304) ∧ (Valid f 904642951532399753156117655558868286089597003259381683261556345209842827264 ∧ (Valid f 17254365870190285557853159045089910109930384269821109281535733692104704 ∧ Valid f 3548360340546912483303411838244259634926108725522144393660498352231415808))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := (((Valid f 3548360340543698607215642146531489133035546686951450724578996604022816768 ∧ Valid f 904640363377522920570785137217132702706942896132087813035679661011467501568) ∧ (Valid f 904640363377519706694697367525419932205052334093517119366598159263258902528 ∧ Valid f 14666210990143824137565125596736025565261218405257214323349787108179968)) ∧ ((Valid f 3547497622253563662830730782599788429038672623534973832247166874165444608 ∧ Valid f 904639500659229571750312456161488231501055460030100642474266329533401530368) ∧ (Valid f 454095655936473332819710159554137116151114495849134738459155389862306119680 ∧ (Valid f 454095655936471725881666274708280730900169214829849391624614638988201820160 ∧ Valid f 1782807353206944446386373508369132810425678392293460548477234250126458880)))) ∧ (((Valid f 452328808871694948490127236197813354346434072095576294869486815579744501760 ∧ Valid f 454095224577326658409473819026314880548170777798141153178448724123273134080) ∧ (Valid f 454093930499886635178763675009590703605898443215208871230969631149981171712 ∧ Valid f 55213970774324510299478046898216203619771131054192305804691771800682496)) ∧ ((Valid f 3408078638713594745923886567653376 ∧ Valid f 10637231411092740463861679620458807296) ∧ (Valid f 3407444813451259563086095377760256 ∧ (Valid f 3407444813413480631231934309072896 ∧ Valid f 811930209483959863521595564752896))))
def RootsRLRRRR (f : Nat → Bool) : Prop := RootsRLRRRRL f ∧ RootsRLRRRRR f
def RootsRLRRR (f : Nat → Bool) : Prop := RootsRLRRRL f ∧ RootsRLRRRR f
def RootsRLRR (f : Nat → Bool) : Prop := RootsRLRRL f ∧ RootsRLRRR f
def RootsRLR (f : Nat → Bool) : Prop := RootsRLRL f ∧ RootsRLRR f
def RootsRL (f : Nat → Bool) : Prop := RootsRLL f ∧ RootsRLR f
def RootsRRLLLLL (f : Nat → Bool) : Prop := (((Valid f 811930209446180931667434496065536 ∧ Valid f 10634635262663510828979277329455906816) ∧ (Valid f 10634635262663473050047423168387219456 ∧ Valid f 811296384183845748829643306172416)) ∧ ((Valid f 2759041531434520224220531688210432 ∧ Valid f 2759041531396741292366370619523072) ∧ (Valid f 10636582373985461389339976265579364352 ∧ Valid f 10636582373985423610408122104510676992))) ∧ (((Valid f 2758407706134406109528579429629952 ∧ Valid f 162893102167106409964079616622592) ∧ (Valid f 10633986225556193975525719813507776512 ∧ Valid f 9394170331095332911557922387157348109502730195633279482829163886128836105777130925952249778674892264118943744)) ∧ ((Valid f 9394170331095332911557922387157348109502730195633279482829163886128836105777130925952230889208965183584600064 ∧ Valid f 9394170331095332911557922387157348109502730195633279482829163886128836100460218942812586287059668421044076544) ∧ (Valid f 9394170331095332911557922387157348109502730195633279482829163886128836105777130609039599721617546287989653504 ∧ (Valid f 9394170331095332911557922387157348109502730195633279482829163886128836105775832851737616071767764038083149824 ∧ Valid f 9394170331095332911557922387157348109502730195633279482829163886128836105776806407398591351948113506144878592))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := (((Valid f 1159709065834151921407396320983236433057175404480005265847152898480275456 ∧ Valid f 3619662282052391921702882320506359660690698807108592251174316804316883582976) ∧ (Valid f 1159493386273670220643110907066875972750515608144802565217566412280692736 ∧ Valid f 1159493386260814716292032140215793965188267453862027888891559419446296576)) ∧ ((Valid f 276285533457815260969819492816112871882162756862373410736612140516376576 ∧ Valid f 276285533444959756618740725965030864319914602579598734410605147681980416) ∧ (Valid f 3618778858520015585042444743678192537129523794460974619319206263558919684096 ∧ Valid f 3618778858520002729538093664911341455121961546306691844642880256566085287936))) ∧ (((Valid f 276069853884478055854455312048670404013254806244396033781018661482397696 ∧ Valid f 938853182749709384563556055594707315317469218190730520032214466001108992) ∧ (Valid f 938853182736853880212477288743625307755221063907955843706207473166712832 ∧ Valid f 3619441426169307479166038480240971131572959100922302976428501865884404416512)) ∧ ((Valid f 3619441426169294623661687401474120049565396852768020201752175858891570020352 ∧ Valid f 938637503176372179448191874827264847448561267572753143076620986967130112) ∧ (Valid f 55429650360517219774900460576501746580208416290323988595666715202813952 ∧ (Valid f 3618558002636918287001249824645952926004221840120402569897065318133606121472 ∧ Valid f 1809858855851376219461327113905791454374051267189172586107644107841119191040))))
def RootsRRLLLL (f : Nat → Bool) : Prop := RootsRRLLLLL f ∧ RootsRRLLLLR f
def RootsRRLLLRL (f : Nat → Bool) : Prop := (((Valid f 1809858855851369791709151574522365913370270143112031198769481104344701992960 ∧ Valid f 607461518310665968031969722719521011295997361807474464931485392400547840) ∧ (Valid f 1809858748011589550858769431815407733140116813213863597419166311101602201600 ∧ Valid f 1809417144085181623378932786108282351589682636788222382841925833965720043520)) ∧ ((Valid f 1809748427909827570440729654389671648811400290018886561396573635128462409728 ∧ Valid f 220855883097298041197912187592864814479084524216769223218767087202729984) ∧ (Valid f 11198425402416178532821876116291584 ∧ Valid f 11195890101366837801470711356719104))) ∧ (((Valid f 11195890101215722074054067081969664 ∧ Valid f 42536109696802654456197586812428877824) ∧ (Valid f 813831685497639003212712104689664 ∧ Valid f 813831685346523275796067829940224)) ∧ ((Valid f 42536107161501605115466235647669305344 ∧ Valid f 42536107161501453999738819003394555904) ∧ (Valid f 811296384297182544444903070367744 ∧ (Valid f 11036166125738080896882126752841728 ∧ Valid f 11036166125586965169465482478092288))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := (((Valid f 11033630824537624438114317718519808 ∧ Valid f 651572408668425639856318466490368) ∧ (Valid f 42535944902224775902102879254031106048 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107306759232780014474132221398614016)) ∧ ((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107306759232704456610423899261239296 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344401839658826674126048013236849099145216) ∧ (Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107305491582179786244748316881453056 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423102114462374245186845619317255438336))) ∧ (((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107225629594365407792454024579514368 ∧ Valid f 3810626701721740031137414580459702677934568541259574676769108687065186304) ∧ (Valid f 3809763983479813228080272924794260836707929355918763874250762742266855424 ∧ Valid f 3809763983428391210675957857389932806458936738787665168946734770929270784)) ∧ ((Valid f 14474288087236689399318343945664962347305027683952578841692723897273621151744 ∧ Valid f 276932572216393389387107267791208433234517950789047256326945655209590784) ∧ (Valid f 276932572164971371982792200386880402985525333657948551022917683872006144 ∧ (Valid f 14474287224518447472515286804009296905463801044767238030890205551328822820864 ∧ Valid f 14474287224518396050497882488941892577433552052150106932184901523357485236224))))
def RootsRRLLLR (f : Nat → Bool) : Prop := RootsRRLLLRL f ∧ RootsRRLLLRR f
def RootsRRLLL (f : Nat → Bool) : Prop := RootsRRLLLL f ∧ RootsRRLLLR f
def RootsRRLLRLL (f : Nat → Bool) : Prop := (((Valid f 276069853923044568925650544721438561758886148317137748504571739073675264 ∧ Valid f 3755412730998837538254224222378829261269876872762922080128857864004435968) ∧ (Valid f 3755412730947415520849909154974501231020884255631823374824829892666851328 ∧ Valid f 3754550012705488717792767499309059389794245070291012572306483947868520448)) ∧ ((Valid f 14474232873265966496825460755306881473888362992284082189096083646450560401408 ∧ Valid f 14474232873265915074808056440239477145858113999666951090390779618479222816768) ∧ (Valid f 221718601442068879099601842306006986320833665161295954382666860811255808 ∧ Valid f 14474232010547673148004999298583811704016887360481610279588261272534424485888))) ∧ (((Valid f 7239021318624697444018062370271429195969058002218360121237266679911048806400 ∧ Valid f 7239021318624671733009360212737727031953933505909794571884614665925380014080) ∧ (Valid f 2015741292435230044881793539141462518036922908899674666416190116174233600 ∧ Valid f 7239020887265550769607831641909894311033320186317124166483355492952980848640)) ∧ ((Valid f 7237254471559919059688485059081392784831583480614559308174393584409452216320 ∧ Valid f 7238993711639310281762918617558686595245601160075546245586294540513849638912) ∧ (Valid f 883423532389192164791648750371459257916338096867076892875068348810919936 ∧ (Valid f 13153142627968108269929792458981376 ∧ Valid f 13143001423770745344525133420691456))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := (((Valid f 12980742146941531981274292898758656 ∧ Valid f 2768548911502915922676114387894272) ∧ (Valid f 2768548910898453013009537288896512 ∧ Valid f 170143941868175932821774767856646356992)) ∧ ((Valid f 2758407706701090087604878250606592 ∧ Valid f 2606289634673702559425273865961472) ∧ (Valid f 170143779608899103608411517016124424192 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413406757440271754965850029591363584))) ∧ (((Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413406757439969523511016741041864704 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377607342815027205655889122268540393488384) ∧ (Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413401686837870842048314411522719744 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413325627801857148284224609330397184)) ∧ ((Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692408214460581736927337389902006321152 ∧ Valid f 4475782505893680616151439176686651005914544168452495681022896959133843456) ∧ (Valid f 4472331632925973403922872554024883641007987427089252470949513179940519936 ∧ (Valid f 4472331632720285334305612284407571520012016958564857649733401294590181376 ∧ Valid f 4420568535325044175517111885057805950114604109797974571785794248262025216))))
def RootsRRLLRL (f : Nat → Bool) : Prop := RootsRRLLRLL f ∧ RootsRRLLRLR f
def RootsRRLLRRL (f : Nat → Bool) : Prop := (((Valid f 4420568535119356105899851615440493829118633641273579750569682362911686656 ∧ Valid f 4417117662151648893671284992778726464212076899910336540496298583718363136) ∧ (Valid f 57896986707034434623742477348519154740609251909194983277493571688513113423872 ∧ Valid f 942088376542600026649994930470185122079245187824099747983882039467180032)) ∧ ((Valid f 942088376336911957032734660852873001083274719299704926767770154116841472 ∧ Valid f 57896983256161466916530248781896492973244345352453620034283498304733920100352) ∧ (Valid f 57896983256161261228460631521626875661123349381985095639462282192848569761792 ∧ Valid f 938637503369204744804168038191105636176717977936461716694386374923517952))) ∧ (((Valid f 57896931493063865987301843021227525895553451969136328756384334585802241605632 ∧ Valid f 57896931493063660299232225760957908583432455998667804361563118473916891267072) ∧ (Valid f 886874405768275516398407369224027945283334660645183817530667443245023232 ∧ Valid f 57896928042190692592019997194335246816067549441926441118353045090137697943552)) ∧ ((Valid f 28950701912348293136318050371513140704023320143875147583436039950749631774720 ∧ Valid f 28950701912348190292283241741378332047962822158640885386025431894806956605440) ∧ (Valid f 2679603019244280425328064583989770219235826637305797152637991570133483520 ∧ (Valid f 28950700186911706438677127458067001164280368880270203764420395202917359943680 ∧ Valid f 28950674305362905974062924577732517625434922188611558125470813343451520696320))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := (((Valid f 28948935065283514751988491019255223815020904509150571188058912387347123273728 ∧ Valid f 3533694129556768659166595001485837031665352387468307571500273395243679744) ∧ (Valid f 680578363621130580849274107416400625664 ∧ Valid f 680577755148842471299161388998862045184)) ∧ ((Valid f 680577714584023263995821104054312894464 ∧ Valid f 680575808037520520738800690062738587648) ∧ (Valid f 680575767472703731287099071426585427968 ∧ (Valid f 231588816448177434106007126173315265867644016476510426578680237232104652406784 ∧ Valid f 231588609395787030389093503130639397556880442943241261467083582356377938427904)))) ∧ (((Valid f 231588595592295159560244588864148750487420816716275808494243288821261165133824 ∧ Valid f 231588595592294336807966119823070281238936832834401710914958424373719763779584) ∧ (Valid f 231587946828137738494969909394076618962437007636779933109974286754052453695488 ∧ Valid f 231587933024645867666120995127585971892977381409814480137133993218935680401408)) ∧ ((Valid f 231587933024645044913842526086507502644493397527940382557849128771394279047168 ∧ Valid f 231587725972255463949207372084910103582213807876545315025537338343208966422528) ∧ (Valid f 231587725972254641196928903043831634333729823994671217446252473895667565068288 ∧ (Valid f 4092735584058180465374892708173136442590241935939617517595943025686609920 ∧ Valid f 20769187434139310514121985316880384))))
def RootsRRLLRR (f : Nat → Bool) : Prop := RootsRRLLRRL f ∧ RootsRRLLRRR f
def RootsRRLLR (f : Nat → Bool) : Prop := RootsRRLLRL f ∧ RootsRRLLRR f
def RootsRRLL (f : Nat → Bool) : Prop := RootsRRLLL f ∧ RootsRRLLR f
def RootsRRLRLLL (f : Nat → Bool) : Prop := (((Valid f 7067388259113537318333190002971674063309935587502475832486424805170479104 ∧ Valid f 872305872233851041593123383308976128) ∧ (Valid f 10841515840620720088371676335411560448 ∧ Valid f 207692508166693219255920601520406528)) ∧ ((Valid f 207691874351064511698136886566453248 ∧ Valid f 11339976339040063540710603983016689664) ∧ (Valid f 706153006586036671594848249125535744 ∧ Valid f 706152372770407964037064534171582464))) ∧ (((Valid f 706152372760736557482399300587618304 ∧ Valid f 10675362974972905718373401201228120064) ∧ (Valid f 10675362341157277010815617486274166784 ∧ Valid f 10675362341147605604260952252690202624)) ∧ ((Valid f 41539008703250141699861752383012864 ∧ Valid f 41539008693578735145196518799048704) ∧ (Valid f 41538374877950027587412803845095424 ∧ (Valid f 2404907604760405225358828131112281116032698930082119547604265954848982041723132880530435988429265998613575630848 ∧ Valid f 296830306882768567369993980124810310659017294675103984964429841817160122368))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := (((Valid f 3689176671257266480169925181551213861047786376676292384557913748298990092288 ∧ Valid f 70674098270708710388450257365837436790144744972180138649444096880586784768) ∧ (Valid f 70673882594426382297974312114026678998214056884990230056131407778402009088 ∧ Valid f 70673882591135373184098147800149685062278529388599912916673617612796592128)) ∧ ((Valid f 3858793989475991375809921741622534038567224830776351804537587943623081590784 ∧ Valid f 240291416489433606028446817437157614309583199072239558629118292204678283264) ∧ (Valid f 240291200813151277937970872185346856517652510985049650035805603102493507584 ∧ Valid f 240291200809860268824094707871469862581716983488659332896347812936888090624))) ∧ (((Valid f 3632637780863931518828378018863561164698352281073427958222602198686508253184 ∧ Valid f 3632637565187649190737902073611750406906421592986238049629289509584323477504) ∧ (Valid f 3632637565184358181624025909297873412970486065489847732489831719418718060544 ∧ Valid f 14134992201091420956427149426373982648779961282125803720819858165920169984)) ∧ ((Valid f 14134992197800411842550985112496988712844433785735486581362068000314753024 ∧ Valid f 14134776521518083752075039860686230920913745698545577988049378898129977344) ∧ (Valid f 1964734043874995547656890329421557179075831725136036284755054284895728697344 ∧ (Valid f 56539106072908298546665520023773392506645638199492921144004374323898875904 ∧ Valid f 2866147865911224850957841172984233984))))
def RootsRRLRLL (f : Nat → Bool) : Prop := RootsRRLRLLL f ∧ RootsRRLRLLR f
def RootsRRLRLRL (f : Nat → Bool) : Prop := (((Valid f 207694409681279187827690980165812224 ∧ Valid f 207694409642593561609030045829955584) ∧ (Valid f 207691874380078731377895186014142464 ∧ Valid f 975300442475961498750453649754573805364952667463963186181446018429054091264)) ∧ ((Valid f 975299579770832186388549868747330774197229915115203551808195262020314988544 ∧ Valid f 975299579757668149933045211491822798453487805129642283250364101357893320704) ∧ (Valid f 14544685899973953149950178455460188006920028995468716784555381644356373970944 ∧ Valid f 14544685037268823837588274674452944975752306243119957150182130887947634868224))) ∧ (((Valid f 14544685037255659801132770017197437000008564133134395881624299727285213200384 ∧ Valid f 70674745322592758462374977711439278721739716303508166548252282274021638144) ∧ (Valid f 70674745309428722006870320455931302977997606317946897990421121611599970304 ∧ Valid f 70673882604299409644966539448688271810274853969187263617170365202860867584)) ∧ ((Valid f 7745857963354165593534230277638681931290367931144105525700434342700187123712 ∧ Valid f 226156424291633194186662080095093570026582552797971684576017497295595503616) ∧ (Valid f 706162514120280888226032008761966592 ∧ (Valid f 706162513965538383351388271418540032 ∧ Valid f 706152372915479062426848832155287552))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := (((Valid f 1144920348849566440851870497859342336768935790729887170056078399699729514496 ∧ Valid f 1144916898029049191404255373830370212098044781334848632563075374064773103616) ∧ (Valid f 1144916897976393045582236744808338309123076341392603558331750731415086432256 ∧ Valid f 58136339270341131375890714681822921983300256368349852283226608028594473009152)) ∧ ((Valid f 58136335819520614126443099557793949858629365358954813745733605002959516598272 ∧ Valid f 58136335819467957980621080928771917955654396919012568671502280360309829926912) ∧ (Valid f 240294651735689809939500770827927070507099251689017811198090580265063677952 ∧ Valid f 240294651683033664117482141805895167532130811746772736966765937615377006592))) ∧ (((Valid f 240291200862516414669867017776923042861239802351734199473762911980420595712 ∧ Valid f 29626493307666863209016948629984166305005964091775946742964343808208016506880) ∧ (Valid f 904625697166532776746648320380374280106330211191886738304069989182382014464 ∧ Valid f 683389343332919873156813920054708011008)) ∧ ((Valid f 683223230398884935995540367016049246208 ∧ Valid f 683223230398265965976041792066675539968) ∧ (Valid f 683223189834065728692343634309622530048 ∧ (Valid f 232714974399583250399202855287363008110720463927499468552886106309701983535104 ∧ Valid f 232714960596301181401412394791247119612036899889919314402914094207162157891584))))
def RootsRRLRLR (f : Nat → Bool) : Prop := RootsRRLRLRL f ∧ RootsRRLRLRR f
def RootsRRLRL (f : Nat → Bool) : Prop := RootsRRLRLL f ∧ RootsRRLRLR f
def RootsRRLRRLL (f : Nat → Bool) : Prop := (((Valid f 232714960596090556818124320275158992000137026130150334105988795636563411206144 ∧ Valid f 232545357081364525503562858727291687933201025473399409132906432114377892036608) ∧ (Valid f 232545343278082456505772398231175799434517461435819254982934420011838066393088 ∧ Valid f 232545343277871831922484323715087671822617587676050274686009121441239319707648)) ∧ ((Valid f 232488817975502241788353307580663750596061886853337179517047638938445150158848 ∧ Valid f 232488817975291617205065233064575622984162013093568199220122340367846403473408) ∧ (Valid f 232488804172009548207274772568459734485478449055988045070150328265306577829888 ∧ Valid f 1045980364200462605370176670547442287812726902812638635932994970898703319040))) ∧ (((Valid f 3618502788666131106986593281521497120425320844767546953216279956729528057856 ∧ Valid f 10675524602900314896192852580685053952) ∧ (Valid f 10675524600424434818198552783190228992 ∧ Valid f 10675362343623485683405921754978189312)) ∧ ((Valid f 18106703933819656934079932265660327166403674584053120445922661651040557858816 ∧ Valid f 18106648720691380942918090281196773171669418433732503846034613240881255284736) ∧ (Valid f 18106648719848882609765792216844262724069923394656582658333418958486268542976 ∧ (Valid f 61528737397813230217919051643918292611379918833668331960719255654007981473792 ∧ Valid f 61528682184684954226757209659454738616645662683347715360831207243848678899712))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := (((Valid f 61528682183842455893604911595102228169046167644271794173130012961453692157952 ∧ Valid f 3632692779997630839482016633157682906214289959399210704194856540085904474112) ∧ (Valid f 3632692779155132506329718568805172458614794920323289516493662257690917732352 ∧ Valid f 3632637566026856515167876584341618463880538770002672916605613847531615158272)) ∧ ((Valid f 39803558282734078505879984297167006430332982972263032739463560901654027960320 ∧ Valid f 14474011154664524427946373126085988481701283379070187812865119826918112231424) ∧ (Valid f 723100678754005072027407649303741595648 ∧ Valid f 723100678744101551715430450113762295808))) ∧ (((Valid f 723100029716897755176259926000914137088 ∧ Valid f 249676913273846143680116134337170894173427882870774575662450180717837847363584) ∧ (Valid f 249676692421333039715468766399316678194490858269492109262897987077200637067264 ∧ Valid f 249676692417963046382859574141906636404092878113188424512093209947620690100224)) ∧ ((Valid f 246114949591252920871676206575673170445519675334673327842877022616031925895168 ∧ Valid f 246114728738739816907028838637818954466582650733390861443324828975394715598848) ∧ (Valid f 246114728735369823574419646380408912676184670577087176692520051845814768631808 ∧ (Valid f 246058410488550005906523371029982773938890649684177951089034702777728513343488 ∧ Valid f 246058410485180012573914178772572732148492669527874266338229925648148566376448))))
def RootsRRLRRL (f : Nat → Bool) : Prop := RootsRRLRRLL f ∧ RootsRRLRRLR f
def RootsRRLRRRL (f : Nat → Bool) : Prop := (((Valid f 246058189632666908609266810834718516169555644926591799938677732007511356080128 ∧ Valid f 16311642531660589446822835328580776161205034309752069624978734046069024358400) ∧ (Valid f 57896044618658097711785492504343953926805133516280751251460479307672448925696 ∧ Valid f 851370531300238616604111794146415476736)) ∧ ((Valid f 850708513490389507329382952624357113856 ∧ Valid f 850708513450775426081474155864439914496) ∧ (Valid f 850705917341960239924792059413047279616 ∧ Valid f 293099609305489008858078847451991638212847562426851115534356070323130755710976))) ∧ (((Valid f 293098725895436592999489375700574774297099464021721249936147295760581914525696 ∧ Valid f 293098725881956619669052606670934607135507543396506510932928187242262126657536) ∧ (Valid f 289707262941114510945278916250565234662458793344849927134762586416648925741056 ∧ Valid f 289706379531062095086689444499148370746710694939720061536553811854100084555776)) ∧ ((Valid f 289706379517582121756252675469508203585118774314505322533334703335780296687616 ∧ Valid f 289481106530302851084667574067803648635942690742868420119393307063435275534336) ∧ (Valid f 289481106516822877754230805038163481474350770117653681116174198545115487666176 ∧ (Valid f 289480223106770461895641333286746617558602671712523815517965423982566646480896 ∧ Valid f 58123084466482120101275497100882759337836718725172632263898596123054683717632))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := (((Valid f 59818815943643161126811451392040858964198106707806377060565361933905169481728 ∧ Valid f 340282366920938463463374607431768211456) ∧ (Valid f 115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧ Valid f 893241213167463466591358344508391555072)) ∧ ((Valid f 853364373293915990404244132699981217792 ∧ Valid f 850716301896063228313693579572078968832) ∧ (Valid f 850705917460802483686965193766508429312 ∧ (Valid f 850705917302346158695330006726839631872 ∧ Valid f 725758485698564066605478654913068138496)))) ∧ (((Valid f 723110414300711304514928101785165889536 ∧ Valid f 723100029706994234896564528939926552576) ∧ (Valid f 683233574427163828327813889976755552256 ∧ Valid f 683223189991903083701085504171185012736)) ∧ ((Valid f 683223189833446758709450317131516215296 ∧ Valid f 680575118594050321610534951043282763776) ∧ (Valid f 680575118435593996618899764003613966336 ∧ (Valid f 680564734000333251992171378198043426816 ∧ Valid f 39402006196394479212279040100143613805079739270465446667948293404245721771497998848808142796694907938005537817362432))))
def RootsRRLRRR (f : Nat → Bool) : Prop := RootsRRLRRRL f ∧ RootsRRLRRRR f
def RootsRRLRR (f : Nat → Bool) : Prop := RootsRRLRRL f ∧ RootsRRLRRR f
def RootsRRLR (f : Nat → Bool) : Prop := RootsRRLRL f ∧ RootsRRLRR f
def RootsRRL (f : Nat → Bool) : Prop := RootsRRLL f ∧ RootsRRLR f
def RootsRRRLLLL (f : Nat → Bool) : Prop := (((Valid f 303954234247955012986873835647805758114833709747306480603576158020771965304832 ∧ Valid f 290384848790457021335674110842100143913278633419301727005202222394844645425152) ∧ (Valid f 289483756787420045327586629116721255470206616631895161336560203232185409339392 ∧ Valid f 289480223147210381893228742111053799807214223011375698943725104981990044598272)) ∧ ((Valid f 289480223093290488571481665992493131160846540510516742930848670908710893125632 ∧ Valid f 246962815326463448051834991463842178468302389169686515490405628391877221810176) ∧ (Valid f 246061723323426472043747509738463290025230372382279949821763609229217985724416 ∧ Valid f 246058189683216808609389622732795834362237978761760487428928510979022620983296))) ∧ (((Valid f 246058189629296915287642546614235165715870296260901531416052076905743469510656 ∧ Valid f 232492337865928480392547784932757675823675296054275196223389673603290665844736) ∧ (Valid f 232488804225718816958189897927090220160682902433755733830554575353095301103616 ∧ Valid f 232488804171798923636442821808529551514315219932896777817678141279816149630976)) ∧ ((Valid f 231587712222681840950102416201711331717610885646349168161912556190436065017856 ∧ Valid f 231587712168761947628355340083150663071243203145490212149036122117156913545216) ∧ (Valid f 231584178528552284193997453077483207408250809524970749756201023866961548804096 ∧ (Valid f 268223286083901693363138551820335412820109922997635649252125843737598960336896 ∧ Valid f 157608024785577916849116160400574455221245293795760316235181741497052390348815002322982189531855323235289816998346752))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := (((Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640 ∧ Valid f 2521728396569246669585858566409191283526029650023687116312079345751795696638647639007838164824950261683687496416755712) ∧ (Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ Valid f 40347654345107946713373737062547060536402579349670515917542441013827688597275969825965533769514469276858050367111299072)) ∧ ((Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840 ∧ Valid f 645562469521727147413979793000752968582427374544019776737228227703041975007473124817288663444546773519647856298223992832) ∧ (Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440 ∧ Valid f 10328999512347634358623676688012047497318824097653607949852200814730470557570627604678458738245063641404284751196027092992))) ∧ (((Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040 ∧ Valid f 1652639921975621497379788270081927599571011707410703048211621988186014478090778364562973026099288212118978030062558395760640) ∧ (Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440)) ∧ ((Valid f 108307409926594330452281804068089207165485823256867834967596858617758644836157250899999000238442952269429344178179827024569303040 ∧ Valid f 1732918558825509287236508865089427314647773172109885359481549737884138317378516014399984003815087236310869506850877232393108848640) ∧ (Valid f 27726696941208148595784141841430837034364370753758165751704795806146213078056256230399744061041395780973912109614035718289741578240 ∧ (Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240 ∧ Valid f 10576895500643977583230644928524336637254490104529220022062747282686639718522439677006457461875454337345910477590101898559488))))
def RootsRRRLLL (f : Nat → Bool) : Prop := RootsRRRLLLL f ∧ RootsRRRLLLR f
def RootsRRRLLRL (f : Nat → Bool) : Prop := (((Valid f 169230328010303641331690318856389386196071614015956712650378458148544029615237162675051867967407122700767801363595707891580928 ∧ Valid f 2707685248164858261307045101702230179137145596598796594703429832002262267962672730643778436055913816515518055539685403779923968) ∧ (Valid f 10830740992659433045228180406808920716548582340863884217273194228334160630674466548143703453939135236722718868903172430622621696 ∧ Valid f 173291855882550928723650886508942731464777317226165636668668482154972127884910342898142203811603563640866735136172912967476576256)) ∧ ((Valid f 2772669694120814859578414184143083703436437075390993675890993088981179603952684364498118209534234418107170995412488761557139849216 ∧ Valid f 630432099142311667396464641602298063714887356543581011619911047407794878644810251300068416554709867615941698495971328) ∧ (Valid f 2521728396569246669585858566409191526358714841525922451681429130811589523676676360647953196789185818374659842030698496 ∧ Valid f 40347654345107946713373737062547060779235264541172751252911790798887482424313998547605648801478704833549022712725241856))) ∧ (((Valid f 2582249878086908589655919172003011874572539404357439646695592094893587485347142049511162793436614382653266207623398555648 ∧ Valid f 157608024785577916849116160400575426554765069946397246402746585376436208289408368515417690925744532015369114565476352) ∧ (Valid f 10086913586276986678343434265636766105434859366103689806725716523246358094706705442591812787156743273498639368122793984 ∧ Valid f 40347654345107946713373737062547061507736099125821152847710005857707072415216563192157969270908358485638129664678428672)) ∧ ((Valid f 2582249878086908589655919172003011875301040238942088048290390309952407075338044614155715113906044036305355314575351742464 ∧ Valid f 10576895500643977583230644928524336637258360265212950966696219648204139697594266346881131646077948182380937200970784149864448) ∧ (Valid f 169230328010303641331690318856389386196075484176640443595011930514061529594308989344926542151609616545802828086976390142885888 ∧ (Valid f 676921312041214565326761275425557544784290280693208420005622205284805177263796102938671855769310955308752878922194329320554496 ∧ Valid f 43322963970637732180912721627235682866194333188084918438496885286027271581500713644813278199656223411396557149080501220244717568))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := (((Valid f 2772669694120814859578414184143083703436437079261154359621937722453545121452663436324788084208418620601016030439212142239391154176 ∧ Valid f 157608024785577916849116160400589996571456762914429142367047761768236026340701259561827079518817573797508153629212672) ∧ (Valid f 2521728396569246669585858566409206824876241119142355942443945366022979332630533896246683054811912512245905833047621632 ∧ Valid f 161390617380431786853494948250188257686957749857659036907611464371941729515307287081469004594507892375978229889964703744)) ∧ ((Valid f 2582249878086908589655919172003011889871056930635056080186354611128798875156095907046761523294637109347137453614415478784 ∧ Valid f 10328999512347634358623676688012047512860174309122726618678332680750741741206619490935697583135050603654846969532657958912) ∧ (Valid f 165263992197562149737978827008192759972642521878876137388517894073189599062217091168714418779943320489809037287897507561472 ∧ Valid f 10576895500643977583230644928524336637316640331979722838823803505408845264793538552052695831715502554673104329526940404809728))) ∧ (((Valid f 42307582002575910332922579714097346549080065114265221364486945678580323244136483151661777932821836227357482506728061603414016 ∧ Valid f 2707685248164858261307045101702230179137207746826247097520190888224984473508943829518824674425753864732845249391622242286174208) ∧ (Valid f 43322963970637732180912721627235682866194391468151685210369012869884476287067912917018449763841860965768849316209057376499662848 ∧ Valid f 2644223875160994395807661232131084159562280350062018198216286305171033584995473458699430700479093127836944596606360120983552)) ∧ ((Valid f 169230328010303641331690318856389386196320260457060885457947782714321292976545932606647111731287344909429930026912246413656064 ∧ Valid f 2707685248164858261307045101702230179137394243039900767510999156568039531323981500575373679819794038724180184203001942301999104) ∧ (Valid f 43322963970637732180912721627235682866194577964365338880359821138227531344882950588074998769235901139760184251020437076515487744 ∧ (Valid f 630432099142311667396464641618212164446389000876419378627870961351146145169470496740723107338739754157307115861966848 ∧ Valid f 2521728396569246669585858566425105627090216485858760818689389044754940790201336606088607887573215704916025259396694016))))
def RootsRRRLLR (f : Nat → Bool) : Prop := RootsRRRLLRL f ∧ RootsRRRLLRR f
def RootsRRRLL (f : Nat → Bool) : Prop := RootsRRRLLL f ∧ RootsRRRLLR f
def RootsRRRLRLL (f : Nat → Bool) : Prop := (((Valid f 645562469521727147413979793000768882925991561379854850439605537402045120101035813784369433167295038962880194061203931136 ∧ Valid f 41315998049390537434494706752048205903618857798440125177522490402917245166866284629201283747329465884078355152631976951808) ∧ (Valid f 165263992197562149737978827008192775871444735854242853793394139516868331023674661971424260704776081793001707407323856633856 ∧ Valid f 157608024785577916849116160464231829480771647277750714434586241149841274388049350278036454061864078180830784029458432)) ∧ ((Valid f 10086913586276986678343434265700422508360865943435043274757556179019763160805346424354431550292862819664101037586776064 ∧ Valid f 40347654345107946713373737062610717910662105703152506315741845513480477481315204173920588034044478031803591334142410752) ∧ (Valid f 645562469521727147413979793000816625956686900897501767135427632202694763891512359165243717709076782274593397265255104512 ∧ Valid f 41315998049390537434494706752048253646649553137957772094218312497717894810656761174582158031871247627390068355836028125184))) ∧ (((Valid f 165263992197562149737978827008192823614475431193760500710089961611668980667465138516805134989317863536313420610527907807232 ∧ Valid f 10576895500643977583230644928524336891883971969239260292110091775562762791214530741445058696553000726859121862817462005792768) ∧ (Valid f 169230328010303641331690318856389386450701095880666752920425802641420152687929253739490469202084669090281012748823067998814208 ∧ Valid f 676921312041214565326761275425557545038915892397234729331036077412163800357416367333235782819786007853231063584041007176482816)) ∧ ((Valid f 10830740992659433045228180406808920716803211822728594257543241572827036753747158639208142055173812783112232080288399790729854976 ∧ Valid f 693167423530203714894603546035770925859363898340995954553403450864706499221537839309201843557364412080517100402821310045516464128) ∧ (Valid f 157608024785577916849116161419092443387562000216084630876482254142717083918956967763727289696730312444894865052925952 ∧ (Valid f 2521728396569246669585858567427709271692346356444011430953379858397460390208789604448583264989825250893292544471334912 ∧ Valid f 161390617380431786853494948251206760133773855094960692396120898864316210572885542789670904804685805114625616601388417024))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := (((Valid f 645562469521727147413979793001771486570593691250440101051869528215687639701043266782729408544711648508857461346278572032 ∧ Valid f 41315998049390537434494706752049208507263459928310710428134754393730887686466292082199643722706882493624332419917051592704) ∧ (Valid f 10576895500643977583230644928524340711326427596400672045445757543146814762717768865075528639316343266324058919073786099662848 ∧ Valid f 42307582002575910332922579714097350623089852378686170571108899716318292742060713464684610740422676939008437096274907298267136)) ∧ ((Valid f 2707685248164858261307045101702230183211217534090668046726812842262722443006868059831847507233354705444496203981169087981027328 ∧ Valid f 10830740992659433045228180406808920720622654278355755669296577238594620805718661877331772525116576125651697017344656114823725056) ∧ (Valid f 693167423530203714894603546035770925863183340796623115965156786530474083273509342547325474027307175423056565339877566369610334208 ∧ Valid f 2772669694120814859578414184143083703440511147328485547343016471991440064127728559827306278605411858996099973560930245241340952576))) ∧ (((Valid f 2644223875160994395807661232131100455601429407745815024704102456122911576692394710790761930882455974440762954793742900396032 ∧ Valid f 169230328010303641331690318856389402492359409514744682284435598865273170968242853858738442961690707756033748385099629193068544) ∧ (Valid f 2707685248164858261307045101702230195433433392097584564337486972718991409315678421827465011050197401570784002561189325081411584 ∧ Valid f 10830740992659433045228180406808920732844870136362672186907251369050889772027472239327390028933418821777984815924676351924109312)) ∧ ((Valid f 693167423530203714894603546035770925875405556654630032482767460660930352239818152909321091531124018119182853138457586606710718464 ∧ Valid f 10576895500643977583230644928525379599674358184304668952746846326008951011598538492563353070945514000786938220793939632324608) ∧ (Valid f 42307582002575910332922579714098389511437782966590167478409988499180428990941483092172435172051847673471316397995060830928896 ∧ (Valid f 676921312041214565326761275425558587746706278612300137991672831962609988577800375084354077194178521127158879942017484803014656 ∧ Valid f 43322963970637732180912721627235683909156749186004010156482935912705076392814717916958960421081090977214963150100324375727177728))))
def RootsRRRLRL (f : Nat → Bool) : Prop := RootsRRRLRLL f ∧ RootsRRRLRLR f
def RootsRRRLRRL (f : Nat → Bool) : Prop := (((Valid f 693167423530203714894603546035770926902071688727211019962064087619256945409758223316952961851738804593791028219179286523142995968 ∧ Valid f 2772669694120814859578414184143083704479399495259073451339923773080222926263977440596933766429843488166834436440231965394873614336) ∧ (Valid f 2644223875160994395807661232135256008993151759361802653908457587571456572215473220742059657399138912292280161674357031043072 ∧ Valid f 169230328010303641331690318856393558045751131866360669913639953996721715963765932368689740688207390693885265591980243323715584)) ∧ ((Valid f 676921312041214565326761275425561716633965928382928646324250228767465363633253045962435054305908729456835316427198182501384192 ∧ Valid f 43322963970637732180912721627235687038044008835774638664815513309509931767870170587837041398192821185544639586585505073425547264) ∧ (Valid f 693167423530203714894603546035770930030958948376981648470396665016061800784813675987831042828850534802120704655664467220841365504 ∧ Valid f 2772669694120814859578414184143083707608286754908844079848256350477027781639032893267811847406955218375164112876717146092571983872))) ∧ (((Valid f 630432099142311667396481329001015952991294539434526596313068028097012459693720581045189371169766311507203102236213248 ∧ Valid f 10086913586276986678343450953035483266210431964346233796620658445115985684853051127784613272342146065300793819909849088) ∧ (Valid f 40347654345107946713373753749945778668511671724063696837604947779576700005362908877350769756093761277440284116465483776 ∧ Valid f 41315998049390537434494706768735588707407402703978683284740175599983991033180808879285588213593296910635705048618351198208)) ∧ ((Valid f 2644223875160994395807661232197833754186147171931969305456393684678957681268890782361601892003305505821009865288310998433792 ∧ Valid f 42307582002575910332922579714164096143890428149788842462535321401143305155447571531872954518386222596676482586789712496689152) ∧ (Valid f 2707685248164858261307045101702296928732018109861770718618239263947547455420254917899035851011318251102164249471683893179449344 ∧ (Valid f 43322963970637732180912721627235749615789201831187208831467061245607039268979224005398660940427425352138168316289119027392937984 ∧ Valid f 693167423530203714894603546035770992608704141372394218637048212952158908285922729405392662371085138968714233385368081174808756224))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := (((Valid f 630432099142311667396731639981787934641575206040718340701498032533226129940198749983606037543881230321658918105776128 ∧ Valid f 2521728396569246669586125564788681397285402691023059780763016115937020774972064859331490817778357181080377061640503296) ∧ (Valid f 2582249878086908589655919439001391364443466092206936784024673681878712916598437438009846331057603554015971924843008360448 ∧ Valid f 41315998049390537434494707019046569479389052984645289476484564029988427246851055357454526630259671025554519504434220761088)) ∧ ((Valid f 157608024785577916850184153918534910261516467934946562729094525878161213470962363249568174882429982838237993004695552 ∧ Valid f 10086913586276986678344502259154725589141610764092239123052064463748083099888259437325963271113428724321508246562013184) ∧ (Valid f 161390617380431786853496016243706202600647809562679554327973511136051654702437548185156745689871504785018959729340186624 ∧ (Valid f 2582249878086908589655920239996529834784746990340076597606716657892908800343226168150449264390000721756178183453790961664 ∧ Valid f 41315998049390537434494707820041707949730333882778429290066607006002623130595844087595129563592068193294725763045003362304)))) ∧ (((Valid f 165263992197562149737978828076186277917556211938581157905938256119953708987404221429818106521038684102218078017736883044352 ∧ Valid f 1652639921975621497379788270081927599571011707410703048211621988186014478090778364562973026099288212118978030062558395760640) ∧ (Valid f 27726696941208148595784141841430837034364370753758165751704795806146213078056256230399744061041395780973912109614035718289741578240 ∧ Valid f 630432099142311667464816226751766943517916522924872814354459239183344436982260701232939291303139147853640834626879488)) ∧ ((Valid f 2521728396569246669654210151558660406161744007907214254415977322587139082014126810580824071537615098612358978161606656 ∧ Valid f 40347654345107946713442088647696529659038293707554043055646338990663031982651448997538519676227134113786721848856150016) ∧ (Valid f 645562469521727147414048144585902437705063088901903303875332125679877318392848603988861649351259438356576527779968843776 ∧ (Valid f 10328999512347634358623745039597196966441459812011491476990304712707305900956003083850031724151776306241213422677771943936 ∧ Valid f 157608024785577917122522500998450945766881735471564457340939352478634441639210168246901189919461652966165659089108992))))
def RootsRRRLRR (f : Nat → Bool) : Prop := RootsRRRLRRL f ∧ RootsRRRLRRR f
def RootsRRRLR (f : Nat → Bool) : Prop := RootsRRRLRL f ∧ RootsRRRLRR f
def RootsRRRL (f : Nat → Bool) : Prop := RootsRRRLL f ∧ RootsRRRLR f
def RootsRRRRLLL (f : Nat → Bool) : Prop := (((Valid f 10086913586276986678616840606234641624646976031628857017663909290348556328056507242323296286150460394449435912646426624 ∧ Valid f 40347654345107946713647143403144937026948215791346320058648198624809270648566364991889452769902075606588926209202061312) ∧ (Valid f 645562469521727147414253199341350845072973010985695580878333985314023557058763519983212582444934379849378732140314755072 ∧ Valid f 10576895500643977583230646022149699028760437113679613067365063400975208106387199746088330572011944157249421004156962244395008)) ∧ ((Valid f 676921312041214565326761276519182907175792357541675082106291049037576245672589036337879054695244951283621362725380507415085056 ∧ Valid f 10830740992659433045228180407902546078940088287873034610318496544452449199062331308212785327049271726542622379429739290968457216) ∧ (Valid f 173291855882550928723650886510036356827168823173174787061713784471090416453298207658211285684713700130686638646699479827822411776 ∧ Valid f 157608024785577921223617609966598303965323411317104517378132035403407759937530055265563063418291509010252866007334912))) ∧ (((Valid f 2521728396569246673960360015975215132270107767545031317455029639658151066227362691950419038711386447458650545425743872 ∧ Valid f 161390617380431786857869449699754265994351616506061712282622548645576901248904115877172740578407366311190974602342825984) ∧ (Valid f 645562469521727147418354294450318992431171452661541120938371177996948330377061839870231244318433209705422819347232980992 ∧ Valid f 10328999512347634358628051189461613521167568175771129294053343765024376912940216319731401319118950077590059714245036081152)) ∧ ((Valid f 661055968790248598951919682534220605852253427968735454527379501613267577661184197366402030345713683599437659051377404411904 ∧ Valid f 10576895500643977583230662426530134901349869907446316449525303549745939805480472939367878646659438152568845180505789917298688) ∧ (Valid f 42307582002575910332922597212103144813113294689731814975188445722917417784823417538976960747765771825253223357706911115902976 ∧ (Valid f 2707685248164858261307045119200235977401240976401713691130892388269321568049630763906139857240697800330740990242601091798663168 ∧ Valid f 10830740992659433045228180424306926514812677720666801313700656784601219930761424581406064875123919220537941803606088118641360896))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := (((Valid f 173291855882550928723650886526440737263041412605968553765095944711239187184997300931404565232788347624681958070875828655495315456 ∧ Valid f 11090678776483259438313656736589832819544012396898246318498859293381310586669648191651303789267837936383159851231402392732081061888) ∧ (Valid f 2644223875160994395807731224154277215695198651928392641022286482519411747743211007960161960254835519419908000521758170939392 ∧ Valid f 169230328010303641331690388848412579252453178758927259900753782891669671139293670155907842991063087301012893430827644463611904)) ∧ ((Valid f 2707685248164858261307045171694253372193527161341767141953805156745387909486729238124634411079569781115763147606917340351954944 ∧ Valid f 10830740992659433045228180476800943909604963905606854764523569553077286272198523055624559428962791201322963960970404367194652672) ∧ (Valid f 173291855882550928723650886578934754657833698790908607215918857479715253526434399405623059786627219605466980228240144904048607232 ∧ Valid f 10576895500643977583235124418008692245675589811989636397110624015384961958850781511404954950777804879452221147386916947099648))) ∧ (((Valid f 42307582002575910332927059203581702157439014594275134922773766188556439938193726111014037051884138552136599324588038145703936 ∧ Valid f 676921312041214565326765754915041900392707510239985105436036609651985999525052618103195679074010812005824162868610462117789696) ∧ (Valid f 43322963970637732180912726106725167221802750417631695123927299690394452403761970159977802022960923268093628433026917353041952768 ∧ Valid f 173291855882550928723650890988432215820385738325873097085043530031704826207150671239976602309092465991408841446842709782525116416)) ∧ ((Valid f 2644223875160994395825579190068506592998078270101672431363568345075500361224445296108467176728302426953411868046266290143232 ∧ Valid f 169230328010303641331708236814326808629756058377100539691095064754225759752774904444056148207536554208546397298352152582815744) ∧ (Valid f 676921312041214565326779193383494967217970854893668516101705339524969407422262018037801461825237892971496448133570091760484352 ∧ (Valid f 43322963970637732180912739545193620288628013762285378534592968420267435811659179559912407805712150349059300718291876982684647424 ∧ Valid f 173291855882550928723650904426900668887211001670526780495709198761577809615047880639911208091843693072374513732107669412167811072))))
def RootsRRRRLL (f : Nat → Bool) : Prop := RootsRRRRLLL f ∧ RootsRRRRLLR f
def RootsRRRRLRL (f : Nat → Bool) : Prop := (((Valid f 11090678776483259438313656754490292751168181985962804545229472547431649209099698771359810432126893281830852406892634233488753557504 ∧ Valid f 630432099142383339228214331337035659034254018544347039343084203253048347995186211122506025228410838332690739272613888) ∧ (Valid f 10086913586277058350175183955371502972253391443456054239650674620272021573154516757861929926400790592126281456946249728 ∧ Valid f 2582249878086908661327750921692746612167858771019440412723315268049432738816492425470985231045288083623982956664175198208)) ∧ ((Valid f 10328999512347634430295508437701782235156976149507110951215293337671375604867016009359921290885701577931692472582417678336 ∧ Valid f 2644223875160994396094348559129843098264971343769885744738165804743658305412443988224122201269921740399117167238859144036352) ∧ (Valid f 42307582002575910333209267041096105487969252321626758901817093521208005779591124737735474827652838831254589888740260642291712 ∧ Valid f 2707685248164858261307331789029228938076096934033608635057521036067612156044398471104898371320584867336742356773634441325051904))) ∧ (((Valid f 43322963970637732180913008314562681625133280655359046747906343017727103969603367558604523460736691968372746423591069575538540544 ∧ Valid f 173291855882550928723651173196269730223716268563600448709022573359037477772992068638603323746868234691687959437406862005021704192) ∧ (Valid f 11090678776483259438313657023259661812504687252855878213442785922029108877257642959358502547781917823450165852597933426081607450624 ∧ Valid f 630432099143458416704459677358103231328926871797845429181756835029800342763648831220672502482193659529461110688186368)) ∧ ((Valid f 2521728396570393418893853602164996693972754356780186869243274918433594987795514940568557282716669610288179254222913536 ∧ Valid f 161390617380432933602802943285944047556054263095296867834410793924352345170472268125790878822412649474020503311139995648) ∧ (Valid f 2582249878086909736405227167038767679740153443872693911113153940681209490811260888091083397522541866445179727035590770688 ∧ (Valid f 10328999512347635505372984683047803302729270822360364449605132010303152356861784471980019457362955360752889242953833250816 ∧ Valid f 661055968790248600098664616027806795633815130615324689682931289858546353105105765518650648483957688882600488580086201581568))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := (((Valid f 157608024790164914081096303423796097010923130963454916650129735864458064764762688197834034635679699669446763334336512 ∧ Valid f 10086913586281573675575414408659986775891017427120747476973099673734379951182059762274229130866678441152717016891654144) ∧ (Valid f 161390617380436373850726928393211463787397216225708062681894546346037951553731348510105011549624754501850168499669827584 ∧ Valid f 2582249878086913176653151152146035095971496397003105105960637693102895097194519968475397530249753971473009392224120602624)) ∧ ((Valid f 10328999512347638945620908668155070718960613775490775644452615762724837963245043552364333590090167465780718908142363082752 ∧ Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040) ∧ (Valid f 661055968790248603538912540012914063050046473568455100877778773610968038711489024599034962616684900987628318245274731413504 ∧ (Valid f 1732918558825509287236508865089427314647773172109885359481549737884138317378516014399984003815087236310869506850877232393108848640 ∧ Valid f 157608024858969872560798448772120723869985739187351866325178169576585729946370374480488578877780256262750533930975232)))) ∧ (((Valid f 10576895500643977876798467775253490123439549526095627930514699337930476498192352974729155506361499990523834190496461611859968 ∧ Valid f 42307582002575910626490402560826500035202974308381126456177841511101954477535297574338237607467833663208212367697582810464256) ∧ (Valid f 676921312041214565620329098272286698270471469954091096969440684974531514064394189566519879629594507116895775911720006782550016 ∧ Valid f 10830740992659433045521748229655649870034767400285450625181646180389404467454136461441426151983621282375896792616078790335922176)) ∧ ((Valid f 2644223875160995570078952619047698104053917126525638564979869635257558518590731149405269399063082871239864040484444949184512 ∧ Valid f 169230328010303642505961610243306000140811897233524505824711366044407817910141190297352950429871334652832849470790331241857024) ∧ (Valid f 676921312041214566501032566812474158729026693750092482235321640815151465579628303891098264047572673415782900306008270419525632 ∧ (Valid f 10830740992659433046402451698195837330493322624081452010447527136230024418969370575766004536401599448674783917010367053972897792 ∧ Valid f 630432103839396832944131097381259014459949883078812244503812435882513491408373420011845147005556647022443453908779008))))
def RootsRRRRLR (f : Nat → Bool) : Prop := RootsRRRRLRL f ∧ RootsRRRRLRR f
def RootsRRRRL (f : Nat → Bool) : Prop := RootsRRRRLL f ∧ RootsRRRRLR f
def RootsRRRRRLL (f : Nat → Bool) : Prop := (((Valid f 40347654349805031878921403518326021729980327067707982485795692187362201037077561716317425531929551612955524468138049536 ∧ Valid f 645562469526424232579527459456531929776005122262057243305481478876576487447274716707640555206961855855745330399250743296) ∧ (Valid f 41315998049395234519660254418503968950468871359322327570388366344391776534212523532124554869369132700971220288970023763968 ∧ Valid f 661055968790253296037080855699226818789598261638335970649746611914147205818254410243239439656602212245587981562429422174208)) ∧ ((Valid f 2644223875161013184148323422796907275158393046553343882598986447656588823273017640972957758626408848982351926249717688696832 ∧ Valid f 42307582002575929121263241904763169664862674024410217039677914164120936297451698390484310385009325939837824647751119186952192) ∧ (Valid f 2707685248164858280095385763892896002252990355736392093195381856710525086562259044757647206877941354445325591532645299869712384 ∧ Valid f 10830740992659433064016521068999586539664427100001479715765146253042423449274052862257572224761162774652526404896132326712410112))) ∧ (((Valid f 11090678776483259438332445077234525479568864146277580996900923782849751790188160819932155296617475179937274435832692436940152111104 ∧ Valid f 630432174295674316159127934065676918140060704349288711753408557101242637374644173450098450916526598565504544866828288) ∧ (Valid f 161390617455585149502257611542651621242865396927848311116982445646423787465083263468020304770846982413056546745318637568 ∧ Valid f 645562469596880510062742456293216347679685233083327719772731074997795216593240987461078808510872825807288391490208792576)) ∧ ((Valid f 157608325399028511899769330254090844255458461169228046936736624150227243208744057115537828373011455813620500048904192 ∧ Valid f 10086913886890437273394087435490281523135552757326520607259706562020149129626041131191932924604010197296890753606221824) ∧ (Valid f 161390617681045237448545601420041758534641751555913835812181153234323720732175329879022715343362086257994342236384395264 ∧ (Valid f 645562469822340598009030446170606484971461587711393244467929782585695149860333053872081219083387929652226186981274550272 ∧ Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := (((Valid f 41315998049691150885089757405218043505664327824771663571550814648100895196625581869288995533245558774767701145552047570944 ∧ Valid f 108307409926594330452281804068089207165485823256867834967596858617758644836157250899999000238442952269429344178179827024569303040) ∧ (Valid f 2644223875165804211017182042581801815575843294089190274998759420192831696854943347384191559851074794939056854403902836047872 ∧ Valid f 42307582002580720148132100524548064205280124271946063432077687136657179171033624096895544186233991885794529575905304334303232)) ∧ ((Valid f 676921312041219375141970796236008262440548619917656033945340530600086738757892516089077186208360665339482093119927728306388992 ∧ Valid f 43322963970637736990727931148046133583850591527309366052436603611342553142994810057963683530095273121427286363278234619230552064) ∧ (Valid f 11090678776483259443123471946093145264463404563727828532747316182622724326431034401857861707851276404603220392537620591125299462144 ∧ Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840))) ∧ (((Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640) ∧ (Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840)) ∧ ((Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240 ∧ Valid f 709236111535100625821022721802585048491435306868378040023069281276422991886949791005456792587928481534519303825522688) ∧ (Valid f 10165717598669775636767992345837052361710572731780085240330659698295396217046280337744880693760308235328110021499158528 ∧ (Valid f 161469421392824575811919506330388529373216771530367400445252106370598967819595569085575663112518384296025561504277331968 ∧ Valid f 5708990770823839524233143877797980545547763712))))
def RootsRRRRRL (f : Nat → Bool) : Prop := RootsRRRRRLL f ∧ RootsRRRRRLR f
def RootsRRRRRRL (f : Nat → Bool) : Prop := (((Valid f 91343852333181432387730302044767688728764219392 ∧ Valid f 365375409332725729550921208179070754915056877568) ∧ (Valid f 374144419156711147060143317175368453033018242629632 ∧ Valid f 5986310706507378352962293074805895248528291882074112)) ∧ ((Valid f 23945242826029513411849172299223580994113167528296448 ∧ Valid f 1532495540865888858358347027150309183623242721810972672) ∧ (Valid f 6129982163463555433433388108601236734492970887243890688 ∧ Valid f 98079714615416886934934209737619787751887534195902251008))) ∧ (((Valid f 1606938044258990275541962092341162602526925360265662480515072 ∧ Valid f 25711008708143844408671393477458601640430805764250599688241152) ∧ (Valid f 102844034832575377634685573909834406561723223057002398752964608 ∧ Valid f 6582018229284824168619876730229402019950286275648153520189734912)) ∧ ((Valid f 26328072917139296674479506920917608079801145102592614080758939648 ∧ Valid f 421249166674228746791672110734681729276818321641481825292143034368) ∧ (Valid f 431359146674410236714672241392314090779461961360877389099154467192832 ∧ (Valid f 1725436586697640946858688965569256363117847845443509556396617868771328 ∧ Valid f 27606985387162255149739023449108101809885565527096152902345885900341248))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := (((Valid f 356811923176489970264571492362373784096735232 ∧ Valid f 1427247692705959881058285969449495136386940928) ∧ (Valid f 22835963083295358096932575511191922182191054848 ∧ Valid f 23384026197294446691258957323460528314563640164352)) ∧ ((Valid f 93536104789177786765035829293842113258254560657408 ∧ Valid f 1496577676626844588240573268701473812132072970518528) ∧ (Valid f 24519928653854221733733552434404946937971883548975562752 ∧ (Valid f 392318858461667547739736838950479151007550136783609004032 ∧ Valid f 1569275433846670190958947355801916604030200547134436016128)))) ∧ (((Valid f 100433627766186892221372630771322662657932835016603905032192 ∧ Valid f 401734511064747568885490523085290650631731340066415620128768) ∧ (Valid f 6427752177035961102167848369364650410107701441062649922060288 ∧ Valid f 105312291668557186697918027683670432319204580410370456323035758592)) ∧ ((Valid f 1684996666696914987166688442938726917107273286565927301168572137472 ∧ Valid f 6739986666787659948666753771754907668429093146263709204674288549888) ∧ (Valid f 6901746346790563787434755862277025452471391381774038225586471475085312 ∧ (Valid f 110427941548649020598956093796432407239542262108384611609383543601364992 ∧ Valid f 441711766194596082395824375185729628958169048433538446437534174405459968))))
def RootsRRRRRR (f : Nat → Bool) : Prop := RootsRRRRRRL f ∧ RootsRRRRRRR f
def RootsRRRRR (f : Nat → Bool) : Prop := RootsRRRRRL f ∧ RootsRRRRRR f
def RootsRRRR (f : Nat → Bool) : Prop := RootsRRRRL f ∧ RootsRRRRR f
def RootsRRR (f : Nat → Bool) : Prop := RootsRRRL f ∧ RootsRRRR f
def RootsRR (f : Nat → Bool) : Prop := RootsRRL f ∧ RootsRRR f
def RootsR (f : Nat → Bool) : Prop := RootsRL f ∧ RootsRR f
def Roots (f : Nat → Bool) : Prop := RootsL f ∧ RootsR f
end Cert333555
namespace Cert333555
open Q7.Orbit333555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,63,7,56]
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
  if b then [11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52]
  else [9,10,12,17,18,20,27,29,30,33,34,36,43,45,46,51,53,54]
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
end Cert333555
namespace Q7.Orbit333555
open Cert333555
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
end Q7.Orbit333555
namespace Q7.Orbit333555
open Cert333555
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
end Q7.Orbit333555
namespace Q7.Orbit333555
open Cert333555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 63 7 56 = [3,3,3,5,5,5] := by decide

-- A same-color pair can have zero or two common neighbors. If k of these are occupied,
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
  have bound : missing w (outside b) ≤ missing w (common b) := by
    by_cases dis : common b = []
    · have e := (disjoint_exact w b (cut b) dis).2.2
      omega
    exact (cut b).outer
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
end Q7.Orbit333555
namespace Cert333555
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩, ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.upC 0 0 [16, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨linkRootsLLLLLLL m, linkRootsLLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRL {f : Assignment} (m : Model f) : RootsLLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRR {f : Assignment} (m : Model f) : RootsLLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨linkRootsLLLLLRL m, linkRootsLLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRLL {f : Assignment} (m : Model f) : RootsLLLLRLL f :=
  ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 0 [0, 20, 36] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [5, 0, 20] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRLR {f : Assignment} (m : Model f) : RootsLLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 1 [0, 12, 36] (by decide)), (m.upC 4 1 [0, 20, 36] (by decide))⟩⟩, ⟨⟨(m.lowC 4 1 [5, 6, 12, 20, 36] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 13] (by decide)), (m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.upC 5 1 [4, 7, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [4, 7, 21] (by decide)), (m.upC 5 1 [4, 7, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨linkRootsLLLLRLL m, linkRootsLLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRL {f : Assignment} (m : Model f) : RootsLLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩, ⟨⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.upC 6 0 [7, 22, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 4, 14] (by decide)), (m.upC 6 1 [7, 4, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 4, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRR {f : Assignment} (m : Model f) : RootsLLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.pinC 7 0 (by decide)), (m.pinC 7 1 (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 5] (by decide)), (m.upC 7 0 [6, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 15] (by decide)), ⟨(m.upC 7 0 [6, 23] (by decide)), (m.upC 7 0 [6, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [5, 3] (by decide)), (m.upC 7 0 [5, 15] (by decide))⟩, ⟨(m.upC 7 0 [5, 23] (by decide)), (m.upC 7 0 [5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [3, 15] (by decide)), (m.upC 7 0 [3, 23] (by decide))⟩, ⟨(m.upC 7 0 [3, 39] (by decide)), ⟨(m.upC 7 0 [15, 23] (by decide)), (m.upC 7 0 [15, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨linkRootsLLLLRRL m, linkRootsLLLLRRR m⟩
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
theorem linkRootsLLLRLLL {f : Assignment} (m : Model f) : RootsLLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 7 0 [23, 39] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 5] (by decide)), (m.upC 7 1 [6, 3] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 15] (by decide)), (m.upC 7 1 [6, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 39] (by decide)), (m.upC 7 1 [5, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [5, 15] (by decide)), (m.upC 7 1 [5, 23] (by decide))⟩, ⟨(m.upC 7 1 [5, 39] (by decide)), (m.upC 7 1 [3, 15] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [3, 23] (by decide)), (m.upC 7 1 [3, 39] (by decide))⟩, ⟨(m.upC 7 1 [15, 23] (by decide)), ⟨(m.upC 7 1 [15, 39] (by decide)), (m.upC 7 1 [23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLLR {f : Assignment} (m : Model f) : RootsLLLRLLR f :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [10, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨linkRootsLLLRLLL m, linkRootsLLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRL {f : Assignment} (m : Model f) : RootsLLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), ⟨(m.upC 9 1 [8, 11, 25] (by decide)), (m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRR {f : Assignment} (m : Model f) : RootsLLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨linkRootsLLLRLRL m, linkRootsLLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRLL {f : Assignment} (m : Model f) : RootsLLLRRLL f :=
  ⟨⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 14] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [8, 14, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRLR {f : Assignment} (m : Model f) : RootsLLLRRLR f :=
  ⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)), (m.upC 10 1 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 42] (by decide)), ⟨(m.upC 10 1 [8, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨linkRootsLLLRRLL m, linkRootsLLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRL {f : Assignment} (m : Model f) : RootsLLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 27] (by decide)), ⟨(m.upC 11 0 [10, 3, 43] (by decide)), (m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRR {f : Assignment} (m : Model f) : RootsLLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)), (m.upC 11 0 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [9, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), ⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨linkRootsLLLRRRL m, linkRootsLLLRRRR m⟩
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
theorem linkRootsLLRLLLL {f : Assignment} (m : Model f) : RootsLLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 15, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLLR {f : Assignment} (m : Model f) : RootsLLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)), (m.upC 12 0 [13, 14, 4] (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 28] (by decide)), (m.upC 12 0 [13, 14, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)), (m.upC 12 0 [13, 4, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 28, 44] (by decide)), (m.upC 12 0 [14, 8, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [14, 4, 28] (by decide)), (m.upC 12 0 [14, 4, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.upC 12 0 [8, 28, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [4, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨linkRootsLLRLLLL m, linkRootsLLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRL {f : Assignment} (m : Model f) : RootsLLRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 8] (by decide)), (m.upC 12 1 [13, 14, 4] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)), (m.upC 12 1 [13, 14, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 8, 28] (by decide)), (m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 4, 28] (by decide)), (m.upC 12 1 [13, 4, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)), (m.upC 12 1 [14, 4, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 4, 44] (by decide)), ⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRR {f : Assignment} (m : Model f) : RootsLLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 12 1 [4, 28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 29] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 0 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 29, 45] (by decide)), ⟨(m.upC 13 0 [15, 9, 29] (by decide)), (m.upC 13 0 [15, 9, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨linkRootsLLRLLRL m, linkRootsLLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRLL {f : Assignment} (m : Model f) : RootsLLRLRLL f :=
  ⟨⟨⟨⟨(m.upC 13 0 [15, 29, 45] (by decide)), (m.upC 13 0 [9, 5, 29] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [5, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 15, 9] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)), (m.upC 13 1 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRLR {f : Assignment} (m : Model f) : RootsLLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [15, 9, 45] (by decide)), (m.upC 13 1 [15, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨linkRootsLLRLRLL m, linkRootsLLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRL {f : Assignment} (m : Model f) : RootsLLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 10, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 30, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [10, 6, 30] (by decide)), (m.upC 14 0 [10, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [10, 30, 46] (by decide)), (m.upC 14 0 [6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), ⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRR {f : Assignment} (m : Model f) : RootsLLRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [15, 12, 10] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 12, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)), (m.upC 14 1 [10, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [10, 30, 46] (by decide)), ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨linkRootsLLRLRRL m, linkRootsLLRLRRR m⟩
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
theorem linkRootsLLRRLLL {f : Assignment} (m : Model f) : RootsLLRRLLL f :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 7] (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 7] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLLR {f : Assignment} (m : Model f) : RootsLLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 7, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)), (m.upC 16 0 [17, 20, 0] (by decide))⟩, ⟨(m.upC 16 0 [18, 20, 0] (by decide)), (m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)), (m.upC 16 1 [17, 24, 0] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 20, 0] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [20, 24, 0] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨linkRootsLLRRLLL m, linkRootsLLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRL {f : Assignment} (m : Model f) : RootsLLRRLRL f :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [16, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [16, 21, 49] (by decide)), (m.upC 17 0 [16, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRR {f : Assignment} (m : Model f) : RootsLLRRLRR f :=
  ⟨⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [16, 19, 21] (by decide)), (m.upC 17 1 [16, 19, 25] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)), (m.upC 17 1 [16, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [16, 21, 49] (by decide)), (m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 25, 1] (by decide)), ⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨linkRootsLLRRLRL m, linkRootsLLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRLL {f : Assignment} (m : Model f) : RootsLLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)), (m.upC 18 0 [19, 16, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [16, 22, 26] (by decide)), (m.upC 18 0 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRLR {f : Assignment} (m : Model f) : RootsLLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.upC 18 0 [22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)), (m.upC 18 1 [19, 16, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 16, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨linkRootsLLRRRLL m, linkRootsLLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRL {f : Assignment} (m : Model f) : RootsLLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)), (m.upC 18 1 [16, 22, 50] (by decide))⟩, ⟨(m.upC 18 1 [16, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.upC 18 1 [22, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [26, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRR {f : Assignment} (m : Model f) : RootsLLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩, ⟨(m.upC 19 0 [18, 23, 51] (by decide)), (m.upC 19 0 [18, 27, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 27] (by decide)), ⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨linkRootsLLRRRRL m, linkRootsLLRRRRR m⟩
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
theorem linkRootsLRLLLLL {f : Assignment} (m : Model f) : RootsLRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 3] (by decide)), (m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.upC 19 1 [17, 23, 27] (by decide))⟩, ⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)), (m.upC 19 1 [17, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [23, 27, 51] (by decide)), ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLLR {f : Assignment} (m : Model f) : RootsLRLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 16] (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 16, 28] (by decide))⟩, ⟨(m.upC 20 0 [21, 28, 4] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)), (m.upC 20 0 [22, 28, 4] (by decide))⟩, ⟨(m.upC 20 0 [22, 28, 52] (by decide)), ⟨(m.upC 20 0 [16, 28, 52] (by decide)), (m.upC 20 0 [28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨linkRootsLRLLLLL m, linkRootsLRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRL {f : Assignment} (m : Model f) : RootsLRLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 16] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 20 1 [21, 22, 4] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 16, 28] (by decide)), (m.upC 20 1 [21, 16, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 28, 4] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 4, 52] (by decide)), ⟨(m.upC 20 1 [22, 16, 28] (by decide)), (m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRR {f : Assignment} (m : Model f) : RootsLRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 20 1 [22, 28, 4] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩, ⟨(m.upC 20 1 [22, 4, 52] (by decide)), (m.upC 20 1 [16, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [28, 4, 52] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)), (m.upC 21 0 [20, 23, 29] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 29] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨linkRootsLRLLLRL m, linkRootsLRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRLL {f : Assignment} (m : Model f) : RootsLRLLRLL f :=
  ⟨⟨⟨⟨(m.upC 21 0 [20, 29, 5] (by decide)), (m.upC 21 0 [20, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 5, 53] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 29, 53] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.upC 21 0 [29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 17] (by decide)), ⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRLR {f : Assignment} (m : Model f) : RootsLRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨linkRootsLRLLRLL m, linkRootsLRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRL {f : Assignment} (m : Model f) : RootsLRLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [23, 20, 30] (by decide)), (m.upC 22 0 [23, 18, 30] (by decide))⟩, ⟨(m.upC 22 0 [23, 30, 54] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.upC 22 0 [18, 30, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRR {f : Assignment} (m : Model f) : RootsLRLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)), (m.upC 22 1 [23, 20, 54] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 30] (by decide)), ⟨(m.upC 22 1 [23, 18, 54] (by decide)), (m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 6] (by decide)), ⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨linkRootsLRLLRRL m, linkRootsLRLLRRR m⟩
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
theorem linkRootsLRLRLLL {f : Assignment} (m : Model f) : RootsLRLRLLL f :=
  ⟨⟨⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 19, 7] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLLR {f : Assignment} (m : Model f) : RootsLRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.sepC 24 (by decide))⟩, ⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)), (m.upC 24 1 [25, 26, 16] (by decide))⟩, ⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)), (m.upC 24 1 [25, 8, 56] (by decide))⟩, ⟨(m.upC 24 1 [26, 28, 56] (by decide)), ⟨(m.upC 24 1 [26, 16, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨linkRootsLRLRLLL m, linkRootsLRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRL {f : Assignment} (m : Model f) : RootsLRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)), (m.upC 24 1 [28, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)), (m.sepC 25 (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 29] (by decide)), (m.upC 25 0 [24, 27, 17] (by decide))⟩, ⟨(m.upC 25 0 [24, 27, 9] (by decide)), (m.upC 25 0 [24, 29, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 29, 57] (by decide)), (m.upC 25 0 [27, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [27, 17, 57] (by decide)), (m.upC 25 0 [27, 9, 57] (by decide))⟩, ⟨(m.upC 25 0 [29, 17, 9] (by decide)), ⟨(m.upC 25 0 [29, 17, 57] (by decide)), (m.upC 25 0 [29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRR {f : Assignment} (m : Model f) : RootsLRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 29] (by decide)), (m.upC 25 1 [24, 27, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)), (m.upC 25 1 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 1 [27, 29, 57] (by decide)), ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨linkRootsLRLRLRL m, linkRootsLRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRLL {f : Assignment} (m : Model f) : RootsLRLRRLL f :=
  ⟨⟨⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 24, 30] (by decide)), (m.upC 26 0 [27, 24, 10] (by decide))⟩, ⟨(m.upC 26 0 [27, 30, 18] (by decide)), ⟨(m.upC 26 0 [27, 30, 10] (by decide)), (m.upC 26 0 [27, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRLR {f : Assignment} (m : Model f) : RootsLRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 26 0 [27, 10, 58] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [30, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 24, 30] (by decide)), (m.upC 26 1 [27, 24, 18] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 10] (by decide)), ⟨(m.upC 26 1 [27, 30, 18] (by decide)), (m.upC 26 1 [27, 30, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨linkRootsLRLRRLL m, linkRootsLRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRL {f : Assignment} (m : Model f) : RootsLRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 26 1 [27, 30, 58] (by decide)), (m.upC 26 1 [27, 18, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 18, 58] (by decide)), (m.upC 26 1 [27, 10, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.upC 26 1 [30, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRR {f : Assignment} (m : Model f) : RootsLRLRRRR f :=
  ⟨⟨⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 19, 11] (by decide)), (m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), ⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨linkRootsLRLRRRL m, linkRootsLRLRRRR m⟩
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
theorem linkRootsLRRLLLL {f : Assignment} (m : Model f) : RootsLRRLLLL f :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 59] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 19, 59] (by decide)), (m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLLR {f : Assignment} (m : Model f) : RootsLRRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 24] (by decide))⟩, ⟨(m.upC 28 0 [29, 30, 20] (by decide)), (m.upC 28 0 [29, 30, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [29, 30, 60] (by decide)), (m.upC 28 0 [29, 24, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 12] (by decide)), (m.upC 28 0 [29, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 20, 60] (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 24, 20] (by decide)), ⟨(m.upC 28 0 [30, 24, 12] (by decide)), (m.upC 28 0 [30, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨linkRootsLRRLLLL m, linkRootsLRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRL {f : Assignment} (m : Model f) : RootsLRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 30, 24] (by decide)), (m.upC 28 1 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 1 [29, 30, 12] (by decide)), (m.upC 28 1 [29, 30, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [29, 24, 20] (by decide)), (m.upC 28 1 [29, 24, 12] (by decide))⟩, ⟨(m.upC 28 1 [29, 20, 12] (by decide)), ⟨(m.upC 28 1 [29, 20, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRR {f : Assignment} (m : Model f) : RootsLRRLLRR f :=
  ⟨⟨⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 1 [30, 20, 12] (by decide)), (m.upC 28 1 [30, 20, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 25] (by decide)), ⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [28, 25, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨linkRootsLRRLLRL m, linkRootsLRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRLL {f : Assignment} (m : Model f) : RootsLRRLRLL f :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 13, 61] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 0 [31, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 21] (by decide)), ⟨(m.upC 29 1 [28, 31, 13] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRLR {f : Assignment} (m : Model f) : RootsLRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 21, 13] (by decide)), (m.upC 29 1 [28, 21, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨linkRootsLRRLRLL m, linkRootsLRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRL {f : Assignment} (m : Model f) : RootsLRRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 14] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)), (m.upC 30 0 [28, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [28, 26, 62] (by decide)), (m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 26, 14, 62] (by decide)), ⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRR {f : Assignment} (m : Model f) : RootsLRRLRRR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 26, 22] (by decide)), ⟨(m.upC 30 1 [28, 26, 14] (by decide)), (m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)), (m.upC 30 1 [28, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 14, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨linkRootsLRRLRRL m, linkRootsLRRLRRR m⟩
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
theorem linkRootsLRRRLLL {f : Assignment} (m : Model f) : RootsLRRRLLL f :=
  ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 27, 63] (by decide)), (m.upC 31 0 [29, 27, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 63] (by decide)), (m.upC 31 1 [30, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 15, 63] (by decide)), ⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLLR {f : Assignment} (m : Model f) : RootsLRRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.sepC 32 (by decide))⟩, ⟨(m.upC 32 0 [33, 34, 0] (by decide)), (m.upC 32 0 [33, 36, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 36, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 34, 0] (by decide)), (m.upC 32 1 [33, 36, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [33, 40, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 36, 0] (by decide)), (m.upC 32 1 [34, 40, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 40, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.lowC 32 1 [33, 34, 36, 40, 48] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨linkRootsLRRRLLL m, linkRootsLRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRL {f : Assignment} (m : Model f) : RootsLRRRLRL f :=
  ⟨⟨⟨⟨(m.upC 33 0 [32, 35, 37] (by decide)), (m.upC 33 0 [32, 35, 49] (by decide))⟩, ⟨(m.upC 33 0 [32, 41, 49] (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 49] (by decide)), (m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), ⟨(m.lowC 33 0 [35, 37, 41, 49, 1] (by decide)), (m.upC 33 1 [32, 35, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRR {f : Assignment} (m : Model f) : RootsLRRRLRR f :=
  ⟨⟨⟨⟨(m.upC 33 1 [32, 35, 41] (by decide)), (m.upC 33 1 [32, 35, 49] (by decide))⟩, ⟨(m.upC 33 1 [32, 37, 41] (by decide)), (m.upC 33 1 [32, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [32, 41, 49] (by decide)), (m.upC 33 1 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 49] (by decide)), ⟨(m.upC 33 1 [35, 37, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.upC 33 1 [35, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨linkRootsLRRRLRL m, linkRootsLRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRLL {f : Assignment} (m : Model f) : RootsLRRRRLL f :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [35, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 32, 38] (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [32, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [32, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRLR {f : Assignment} (m : Model f) : RootsLRRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 38, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 32, 38] (by decide)), (m.upC 34 1 [35, 32, 42] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [35, 32, 50] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 50, 2] (by decide)), (m.upC 34 1 [32, 38, 42] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [32, 38, 50] (by decide)), (m.upC 34 1 [32, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨linkRootsLRRRRLL m, linkRootsLRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRL {f : Assignment} (m : Model f) : RootsLRRRRRL f :=
  ⟨⟨⟨⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [33, 43, 51] (by decide))⟩, ⟨(m.upC 35 0 [39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRR {f : Assignment} (m : Model f) : RootsLRRRRRR f :=
  ⟨⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 33, 43] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)), (m.upC 35 1 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 43] (by decide)), ⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 43, 51] (by decide)), (m.upC 35 1 [33, 43, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 51, 3] (by decide)), ⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨linkRootsLRRRRRL m, linkRootsLRRRRRR m⟩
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
theorem linkRootsRLLLLLL {f : Assignment} (m : Model f) : RootsRLLLLLL f :=
  ⟨⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.sepC 36 (by decide)), (m.upC 36 0 [37, 38, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [37, 38, 44] (by decide)), (m.upC 36 0 [37, 38, 52] (by decide))⟩, ⟨(m.upC 36 0 [37, 38, 4] (by decide)), (m.upC 36 0 [37, 32, 44] (by decide))⟩⟩, ⟨⟨(m.upC 36 0 [37, 44, 52] (by decide)), (m.upC 36 0 [38, 32, 52] (by decide))⟩, ⟨(m.upC 36 0 [38, 44, 52] (by decide)), ⟨(m.upC 36 0 [38, 52, 4] (by decide)), (m.upC 36 0 [32, 44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLLR {f : Assignment} (m : Model f) : RootsRLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 36 0 [44, 52, 4] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))⟩, ⟨(m.lowC 36 0 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.upC 36 1 [37, 38, 32] (by decide)), (m.upC 36 1 [37, 38, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 1 [37, 38, 52] (by decide)), (m.upC 36 1 [37, 38, 4] (by decide))⟩, ⟨(m.upC 36 1 [37, 32, 44] (by decide)), (m.upC 36 1 [37, 32, 52] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 44, 52] (by decide)), (m.upC 36 1 [37, 44, 4] (by decide))⟩, ⟨(m.upC 36 1 [37, 52, 4] (by decide)), ⟨(m.upC 36 1 [38, 32, 44] (by decide)), (m.upC 36 1 [38, 32, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨linkRootsRLLLLLL m, linkRootsRLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRL {f : Assignment} (m : Model f) : RootsRLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 36 1 [38, 44, 52] (by decide)), (m.upC 36 1 [38, 44, 4] (by decide))⟩, ⟨(m.upC 36 1 [38, 52, 4] (by decide)), (m.upC 36 1 [32, 44, 52] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [44, 52, 4] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 44, 4] (by decide)), (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 36 1 [37, 38, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 39, 45] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 53] (by decide)), ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRR {f : Assignment} (m : Model f) : RootsRLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [36, 45, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [39, 45, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [33, 45, 53] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)), (m.upC 37 1 [36, 39, 45] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 53] (by decide)), ⟨(m.upC 37 1 [36, 33, 45] (by decide)), (m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨linkRootsRLLLLRL m, linkRootsRLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRLL {f : Assignment} (m : Model f) : RootsRLLLRLL f :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)), (m.upC 37 1 [36, 45, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 5] (by decide)), (m.upC 37 1 [36, 53, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [39, 33, 45] (by decide)), (m.upC 37 1 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 1 [39, 45, 53] (by decide)), (m.upC 37 1 [33, 45, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [33, 45, 5] (by decide)), (m.upC 37 1 [33, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [45, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRLR {f : Assignment} (m : Model f) : RootsRLLLRLR f :=
  ⟨⟨⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 0 [39, 46, 54] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩, ⟨(m.upC 38 0 [36, 46, 6] (by decide)), (m.upC 38 0 [34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [46, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [39, 36, 34] (by decide)), (m.upC 38 1 [39, 36, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨linkRootsRLLLRLL m, linkRootsRLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRL {f : Assignment} (m : Model f) : RootsRLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 38 1 [39, 36, 54] (by decide)), (m.upC 38 1 [39, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [39, 34, 54] (by decide)), (m.upC 38 1 [39, 46, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)), (m.upC 38 1 [36, 34, 54] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 6] (by decide)), (m.upC 38 1 [36, 46, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 46, 6] (by decide)), (m.upC 38 1 [36, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRR {f : Assignment} (m : Model f) : RootsRLLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 7] (by decide)), (m.upC 39 0 [38, 35, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 7] (by decide)), ⟨(m.upC 39 1 [38, 37, 7] (by decide)), (m.upC 39 1 [38, 35, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.sepC 40 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨linkRootsRLLLRRL m, linkRootsRLLLRRR m⟩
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
theorem linkRootsRLLRLLL {f : Assignment} (m : Model f) : RootsRLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)), (m.upC 40 0 [41, 44, 56] (by decide))⟩, ⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.upC 40 1 [41, 42, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 32, 56] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 56] (by decide)), (m.upC 40 1 [42, 32, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 32, 56] (by decide))⟩, ⟨(m.upC 40 1 [44, 56, 8] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩, ⟨⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 43, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 33] (by decide)), ⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLLR {f : Assignment} (m : Model f) : RootsRLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 41 0 [43, 45, 57] (by decide)), (m.upC 41 0 [43, 45, 9] (by decide))⟩, ⟨(m.upC 41 0 [43, 33, 9] (by decide)), (m.upC 41 0 [43, 57, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [45, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.upC 41 0 [33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩, ⟨(m.upC 41 1 [40, 43, 33] (by decide)), ⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨linkRootsRLLRLLL m, linkRootsRLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRL {f : Assignment} (m : Model f) : RootsRLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRR {f : Assignment} (m : Model f) : RootsRLLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 0 [43, 40, 46] (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)), (m.upC 42 0 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 0 [43, 46, 10] (by decide)), (m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 10] (by decide)), (m.upC 42 0 [46, 34, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)), (m.upC 42 0 [46, 58, 10] (by decide))⟩, ⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨linkRootsRLLRLRL m, linkRootsRLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRLL {f : Assignment} (m : Model f) : RootsRLLRRLL f :=
  ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 40, 46] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 10] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 46, 58] (by decide)), (m.upC 42 1 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 58, 10] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), ⟨(m.upC 42 1 [40, 34, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRLR {f : Assignment} (m : Model f) : RootsRLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 42 1 [46, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [34, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 59] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨linkRootsRLLRRLL m, linkRootsRLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRL {f : Assignment} (m : Model f) : RootsRLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRR {f : Assignment} (m : Model f) : RootsRLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 46, 40] (by decide)), (m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨linkRootsRLLRRRL m, linkRootsRLLRRRR m⟩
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
theorem linkRootsRLRLLLL {f : Assignment} (m : Model f) : RootsRLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 60] (by decide)), (m.upC 44 0 [45, 46, 12] (by decide))⟩, ⟨(m.upC 44 0 [45, 40, 12] (by decide)), (m.upC 44 0 [45, 36, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 40, 36] (by decide))⟩, ⟨(m.upC 44 0 [46, 40, 12] (by decide)), (m.upC 44 0 [46, 36, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [40, 36, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 0 [45, 46, 40, 36, 60] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.lowC 44 0 [45, 46, 36, 60, 12] (by decide)), ⟨(m.lowC 44 0 [45, 40, 36, 60, 12] (by decide)), (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLLR {f : Assignment} (m : Model f) : RootsRLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 40] (by decide)), (m.upC 44 1 [45, 46, 36] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 60] (by decide)), (m.upC 44 1 [45, 46, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)), (m.upC 44 1 [45, 40, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 36, 60] (by decide)), (m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 40, 36] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 12] (by decide)), (m.upC 44 1 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 36, 12] (by decide)), ⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨linkRootsRLRLLLL m, linkRootsRLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRL {f : Assignment} (m : Model f) : RootsRLRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 36, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.lowC 44 1 [45, 46, 36, 60, 12] (by decide)), (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 1 [46, 40, 36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 41, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [44, 61, 13] (by decide)), (m.upC 45 0 [47, 41, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRR {f : Assignment} (m : Model f) : RootsRLRLLRR f :=
  ⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)), (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 37] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 41, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)), (m.upC 45 1 [44, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 61] (by decide)), (m.upC 45 1 [44, 37, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨linkRootsRLRLLRL m, linkRootsRLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRLL {f : Assignment} (m : Model f) : RootsRLRLRLL f :=
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 42] (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [44, 42, 38] (by decide))⟩, ⟨(m.upC 46 0 [44, 42, 62] (by decide)), ⟨(m.upC 46 0 [44, 42, 14] (by decide)), (m.upC 46 0 [44, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRLR {f : Assignment} (m : Model f) : RootsRLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 46 0 [44, 38, 14] (by decide)), (m.upC 46 0 [44, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 44, 42] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 38] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨linkRootsRLRLRLL m, linkRootsRLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRL {f : Assignment} (m : Model f) : RootsRLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 42, 38] (by decide)), (m.upC 46 1 [44, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 38, 14] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.sepC 47 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRR {f : Assignment} (m : Model f) : RootsRLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 63] (by decide)), (m.upC 47 0 [46, 43, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 43, 63] (by decide)), (m.upC 47 0 [45, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 63] (by decide)), ⟨(m.upC 47 1 [46, 63, 15] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.sepC 48 (by decide))⟩, ⟨(m.upC 48 0 [49, 50, 56] (by decide)), ⟨(m.upC 48 0 [49, 52, 56] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨linkRootsRLRLRRL m, linkRootsRLRLRRR m⟩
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
theorem linkRootsRLRRLLL {f : Assignment} (m : Model f) : RootsRLRRLLL f :=
  ⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 52, 56] (by decide)), (m.upC 48 1 [49, 56, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)), (m.upC 48 1 [50, 52, 56] (by decide))⟩, ⟨(m.upC 48 1 [50, 56, 32] (by decide)), (m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 56, 32] (by decide)), (m.upC 48 1 [52, 56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.upC 49 0 [51, 53, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLLR {f : Assignment} (m : Model f) : RootsRLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 57, 33] (by decide)), (m.upC 49 0 [51, 57, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 57, 33] (by decide))⟩, ⟨(m.upC 49 0 [53, 33, 17] (by decide)), (m.upC 49 0 [57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨linkRootsRLRRLLL m, linkRootsRLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRL {f : Assignment} (m : Model f) : RootsRLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.upC 49 1 [51, 53, 57] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 57, 33] (by decide)), (m.upC 49 1 [51, 57, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [53, 57, 17] (by decide)), (m.upC 49 1 [53, 33, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [57, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)), ⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRR {f : Assignment} (m : Model f) : RootsRLRRLRR f :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [51, 54, 34] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 18] (by decide)), ⟨(m.upC 50 0 [51, 34, 18] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.upC 50 0 [54, 58, 18] (by decide)), (m.upC 50 0 [54, 34, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [58, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))⟩, ⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)), ⟨(m.lowC 50 0 [51, 48, 54, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨linkRootsRLRRLRL m, linkRootsRLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRLL {f : Assignment} (m : Model f) : RootsRLRRRLL f :=
  ⟨⟨⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [51, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 54, 34] (by decide)), (m.upC 50 1 [51, 54, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)), (m.upC 50 1 [51, 58, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 34, 18] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [54, 58, 34] (by decide)), ⟨(m.upC 50 1 [54, 58, 18] (by decide)), (m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRLR {f : Assignment} (m : Model f) : RootsRLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)), (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))⟩, ⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)), (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 1 [51, 48, 58, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [48, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 49, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨linkRootsRLRRRLL m, linkRootsRLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRL {f : Assignment} (m : Model f) : RootsRLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 49, 19] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRR {f : Assignment} (m : Model f) : RootsRLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 54, 48] (by decide)), (m.upC 52 0 [53, 54, 60] (by decide))⟩, ⟨(m.upC 52 0 [53, 54, 36] (by decide)), ⟨(m.upC 52 0 [53, 54, 20] (by decide)), (m.upC 52 0 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨linkRootsRLRRRRL m, linkRootsRLRRRRR m⟩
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
theorem linkRootsRRLLLLL {f : Assignment} (m : Model f) : RootsRRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 52 0 [53, 48, 20] (by decide)), (m.upC 52 0 [53, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [53, 60, 20] (by decide)), (m.upC 52 0 [53, 36, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 36] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩, ⟨(m.upC 52 0 [54, 60, 36] (by decide)), (m.upC 52 0 [54, 60, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩, ⟨(m.upC 52 0 [60, 36, 20] (by decide)), (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))⟩⟩, ⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))⟩, ⟨(m.lowC 52 0 [53, 54, 60, 36, 20] (by decide)), ⟨(m.lowC 52 0 [53, 48, 60, 36, 20] (by decide)), (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLLR {f : Assignment} (m : Model f) : RootsRRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 48] (by decide)), (m.upC 52 1 [53, 54, 60] (by decide))⟩, ⟨(m.upC 52 1 [53, 54, 36] (by decide)), (m.upC 52 1 [53, 54, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 48, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 60, 36] (by decide)), (m.upC 52 1 [53, 60, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 20] (by decide)), (m.upC 52 1 [54, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [54, 60, 20] (by decide)), (m.upC 52 1 [54, 36, 20] (by decide))⟩, ⟨(m.upC 52 1 [48, 36, 20] (by decide)), ⟨(m.upC 52 1 [60, 36, 20] (by decide)), (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨linkRootsRRLLLLL m, linkRootsRRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRL {f : Assignment} (m : Model f) : RootsRRLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))⟩, ⟨(m.lowC 52 1 [53, 54, 60, 36, 20] (by decide)), (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))⟩⟩, ⟨⟨(m.lowC 52 1 [54, 48, 60, 36, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 49] (by decide)), (m.upC 53 0 [52, 55, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)), (m.upC 53 0 [52, 49, 61] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 37] (by decide)), (m.upC 53 0 [52, 49, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 61, 37] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 37, 21] (by decide)), ⟨(m.upC 53 0 [55, 49, 37] (by decide)), (m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRR {f : Assignment} (m : Model f) : RootsRRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 55, 49] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 37] (by decide)), (m.upC 53 1 [52, 55, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)), (m.upC 53 1 [52, 49, 37] (by decide))⟩, ⟨(m.upC 53 1 [52, 49, 21] (by decide)), ⟨(m.upC 53 1 [52, 61, 37] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨linkRootsRRLLLRL m, linkRootsRRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRLL {f : Assignment} (m : Model f) : RootsRRLLRLL f :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [49, 37, 21] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [55, 52, 50] (by decide)), (m.upC 54 0 [55, 52, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRLR {f : Assignment} (m : Model f) : RootsRRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 38, 22] (by decide)), (m.upC 54 0 [52, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [52, 50, 22] (by decide)), (m.upC 54 0 [52, 62, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 38, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 50] (by decide))⟩, ⟨(m.upC 54 1 [55, 52, 38] (by decide)), ⟨(m.upC 54 1 [55, 52, 22] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨linkRootsRRLLRLL m, linkRootsRRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRL {f : Assignment} (m : Model f) : RootsRRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.upC 54 1 [52, 50, 62] (by decide)), (m.upC 54 1 [52, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)), (m.upC 54 1 [52, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [52, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRR {f : Assignment} (m : Model f) : RootsRRLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 51, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)), (m.upC 55 0 [53, 51, 63] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [54, 53, 63] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨linkRootsRRLLRRL m, linkRootsRRLLRRR m⟩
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
theorem linkRootsRRLRLLL {f : Assignment} (m : Model f) : RootsRRLRLLL f :=
  ⟨⟨⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), (m.upC 56 0 [57, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [58, 60] (by decide))⟩, ⟨(m.upC 56 0 [58, 48] (by decide)), (m.upC 56 0 [58, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)), (m.upC 56 0 [60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 40] (by decide)), (m.upC 56 0 [60, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [48, 40] (by decide)), (m.upC 56 0 [48, 24] (by decide))⟩, ⟨(m.upC 56 0 [40, 24] (by decide)), ⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), (m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLLR {f : Assignment} (m : Model f) : RootsRRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)), (m.upC 56 1 [57, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [58, 60] (by decide)), (m.upC 56 1 [58, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 40] (by decide)), (m.upC 56 1 [58, 24] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)), (m.upC 56 1 [60, 40] (by decide))⟩, ⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩, ⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨linkRootsRRLRLLL m, linkRootsRRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRL {f : Assignment} (m : Model f) : RootsRRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 0 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 49] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)), (m.upC 57 1 [56, 59, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 49] (by decide)), (m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)), (m.upC 57 1 [56, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [56, 49, 25] (by decide)), (m.upC 57 1 [56, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [56, 50, 42] (by decide)), ⟨(m.upC 58 0 [56, 50, 26] (by decide)), (m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRR {f : Assignment} (m : Model f) : RootsRRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 26] (by decide)), (m.upC 58 1 [56, 62, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 50, 42] (by decide)), (m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩, ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [57, 63, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [63, 51, 43] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩, ⟨(m.upC 59 0 [63, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 63, 51] (by decide)), (m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨linkRootsRRLRLRL m, linkRootsRRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRLL {f : Assignment} (m : Model f) : RootsRRLRRLL f :=
  ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [57, 63, 51] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 60 (by decide)), (m.upC 60 0 [56, 52, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 52, 28] (by decide)), (m.upC 60 0 [56, 44, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 28] (by decide)), ⟨(m.upC 60 1 [62, 56, 52] (by decide)), (m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRLR {f : Assignment} (m : Model f) : RootsRRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)), (m.upC 60 1 [56, 52, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 52, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [63, 53, 45] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 1 [60, 63, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 63, 45] (by decide)), (m.upC 61 1 [60, 63, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), ⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨linkRootsRRLRRLL m, linkRootsRRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRL {f : Assignment} (m : Model f) : RootsRRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 58, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 54, 46] (by decide)), (m.upC 62 0 [63, 54, 30] (by decide))⟩, ⟨(m.upC 62 0 [63, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 60, 46] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 30] (by decide)), ⟨(m.upC 62 1 [63, 46, 30] (by decide)), (m.upC 62 1 [58, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRR {f : Assignment} (m : Model f) : RootsRRLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.pinC 63 0 (by decide))⟩, ⟨(m.pinC 63 1 (by decide)), (m.upC 63 0 [62, 61] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59] (by decide)), (m.upC 63 0 [62, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 47] (by decide)), ⟨(m.upC 63 0 [62, 31] (by decide)), (m.upC 63 0 [61, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 55] (by decide)), (m.upC 63 0 [61, 31] (by decide))⟩, ⟨(m.upC 63 0 [59, 55] (by decide)), (m.upC 63 0 [59, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [59, 31] (by decide)), (m.upC 63 0 [55, 47] (by decide))⟩, ⟨(m.upC 63 0 [55, 31] (by decide)), ⟨(m.upC 63 0 [47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨linkRootsRRLRRRL m, linkRootsRRLRRRR m⟩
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
theorem linkRootsRRRLLLL {f : Assignment} (m : Model f) : RootsRRRLLLL f :=
  ⟨⟨⟨⟨(m.upC 63 1 [62, 61] (by decide)), (m.upC 63 1 [62, 59] (by decide))⟩, ⟨(m.upC 63 1 [62, 55] (by decide)), (m.upC 63 1 [62, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 31] (by decide)), (m.upC 63 1 [61, 59] (by decide))⟩, ⟨(m.upC 63 1 [61, 55] (by decide)), (m.upC 63 1 [61, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 31] (by decide)), (m.upC 63 1 [59, 55] (by decide))⟩, ⟨(m.upC 63 1 [59, 47] (by decide)), (m.upC 63 1 [59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [55, 47] (by decide)), (m.upC 63 1 [55, 31] (by decide))⟩, ⟨(m.upC 63 1 [47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLLR {f : Assignment} (m : Model f) : RootsRRRLLLR f :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩⟩, ⟨⟨(m.conC 2 (by decide)), (m.bitC 0 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 4 (by decide)), (m.conC 5 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.conC 11 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨linkRootsRRRLLLL m, linkRootsRRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRL {f : Assignment} (m : Model f) : RootsRRRLLRL f :=
  ⟨⟨⟨⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), (m.bitC 7 4 (by decide))⟩⟩, ⟨⟨(m.bitC 7 5 (by decide)), (m.bitC 9 0 (by decide))⟩, ⟨(m.bitC 9 1 (by decide)), (m.bitC 9 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 9 3 (by decide)), (m.bitC 10 0 (by decide))⟩, ⟨(m.bitC 10 1 (by decide)), (m.bitC 10 2 (by decide))⟩⟩, ⟨⟨(m.bitC 10 3 (by decide)), (m.bitC 11 0 (by decide))⟩, ⟨(m.bitC 11 1 (by decide)), ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRR {f : Assignment} (m : Model f) : RootsRRRLLRR f :=
  ⟨⟨⟨⟨(m.bitC 11 5 (by decide)), (m.bitC 12 0 (by decide))⟩, ⟨(m.bitC 12 1 (by decide)), (m.bitC 12 2 (by decide))⟩⟩, ⟨⟨(m.bitC 12 3 (by decide)), (m.bitC 12 4 (by decide))⟩, ⟨(m.bitC 12 5 (by decide)), (m.bitC 13 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩, ⟨(m.bitC 13 3 (by decide)), (m.bitC 14 0 (by decide))⟩⟩, ⟨⟨(m.bitC 14 1 (by decide)), (m.bitC 14 2 (by decide))⟩, ⟨(m.bitC 14 3 (by decide)), ⟨(m.bitC 17 0 (by decide)), (m.bitC 17 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨linkRootsRRRLLRL m, linkRootsRRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRLL {f : Assignment} (m : Model f) : RootsRRRLRLL f :=
  ⟨⟨⟨⟨(m.bitC 17 3 (by decide)), (m.bitC 17 4 (by decide))⟩, ⟨(m.bitC 17 5 (by decide)), (m.bitC 18 0 (by decide))⟩⟩, ⟨⟨(m.bitC 18 1 (by decide)), (m.bitC 18 2 (by decide))⟩, ⟨(m.bitC 18 3 (by decide)), (m.bitC 18 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 18 5 (by decide)), (m.bitC 19 0 (by decide))⟩, ⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩⟩, ⟨⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩, ⟨(m.bitC 20 0 (by decide)), ⟨(m.bitC 20 1 (by decide)), (m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRLR {f : Assignment} (m : Model f) : RootsRRRLRLR f :=
  ⟨⟨⟨⟨(m.bitC 20 3 (by decide)), (m.bitC 20 4 (by decide))⟩, ⟨(m.bitC 21 0 (by decide)), (m.bitC 21 1 (by decide))⟩⟩, ⟨⟨(m.bitC 21 2 (by decide)), (m.bitC 21 3 (by decide))⟩, ⟨(m.bitC 21 4 (by decide)), (m.bitC 21 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 (by decide)), (m.bitC 22 1 (by decide))⟩, ⟨(m.bitC 22 2 (by decide)), (m.bitC 22 3 (by decide))⟩⟩, ⟨⟨(m.bitC 22 4 (by decide)), (m.bitC 25 0 (by decide))⟩, ⟨(m.bitC 25 1 (by decide)), ⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨linkRootsRRRLRLL m, linkRootsRRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRL {f : Assignment} (m : Model f) : RootsRRRLRRL f :=
  ⟨⟨⟨⟨(m.bitC 25 4 (by decide)), (m.bitC 25 5 (by decide))⟩, ⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩⟩, ⟨⟨(m.bitC 26 2 (by decide)), (m.bitC 26 3 (by decide))⟩, ⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 27 0 (by decide)), (m.bitC 27 1 (by decide))⟩, ⟨(m.bitC 27 2 (by decide)), (m.bitC 27 4 (by decide))⟩⟩, ⟨⟨(m.bitC 28 0 (by decide)), (m.bitC 28 1 (by decide))⟩, ⟨(m.bitC 28 2 (by decide)), ⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRR {f : Assignment} (m : Model f) : RootsRRRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 29 0 (by decide)), (m.bitC 29 1 (by decide))⟩, ⟨(m.bitC 29 3 (by decide)), (m.bitC 29 4 (by decide))⟩⟩, ⟨⟨(m.bitC 30 0 (by decide)), (m.bitC 30 1 (by decide))⟩, ⟨(m.bitC 30 2 (by decide)), ⟨(m.bitC 30 3 (by decide)), (m.bitC 30 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 30 5 (by decide)), (m.conC 5 (by decide))⟩, ⟨(m.conC 11 (by decide)), (m.bitC 33 0 (by decide))⟩⟩, ⟨⟨(m.bitC 33 1 (by decide)), (m.bitC 33 2 (by decide))⟩, ⟨(m.bitC 33 3 (by decide)), ⟨(m.bitC 33 4 (by decide)), (m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨linkRootsRRRLRRL m, linkRootsRRRLRRR m⟩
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
theorem linkRootsRRRRLLL {f : Assignment} (m : Model f) : RootsRRRRLLL f :=
  ⟨⟨⟨⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩, ⟨(m.bitC 34 3 (by decide)), (m.bitC 35 0 (by decide))⟩⟩, ⟨⟨(m.bitC 35 2 (by decide)), (m.bitC 35 3 (by decide))⟩, ⟨(m.bitC 35 4 (by decide)), (m.bitC 36 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 36 1 (by decide)), (m.bitC 36 2 (by decide))⟩, ⟨(m.bitC 36 3 (by decide)), (m.bitC 36 4 (by decide))⟩⟩, ⟨⟨(m.bitC 36 5 (by decide)), (m.bitC 37 0 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), ⟨(m.bitC 37 2 (by decide)), (m.bitC 37 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLLR {f : Assignment} (m : Model f) : RootsRRRRLLR f :=
  ⟨⟨⟨⟨(m.bitC 37 4 (by decide)), (m.bitC 37 5 (by decide))⟩, ⟨(m.bitC 38 0 (by decide)), (m.bitC 38 1 (by decide))⟩⟩, ⟨⟨(m.bitC 38 2 (by decide)), (m.bitC 38 3 (by decide))⟩, ⟨(m.bitC 38 4 (by decide)), (m.bitC 41 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 41 1 (by decide)), (m.bitC 41 2 (by decide))⟩, ⟨(m.bitC 41 3 (by decide)), (m.bitC 41 4 (by decide))⟩⟩, ⟨⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩, ⟨(m.bitC 42 2 (by decide)), ⟨(m.bitC 42 3 (by decide)), (m.bitC 42 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨linkRootsRRRRLLL m, linkRootsRRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRL {f : Assignment} (m : Model f) : RootsRRRRLRL f :=
  ⟨⟨⟨⟨(m.bitC 42 5 (by decide)), (m.bitC 43 0 (by decide))⟩, ⟨(m.bitC 43 1 (by decide)), (m.bitC 43 3 (by decide))⟩⟩, ⟨⟨(m.bitC 43 4 (by decide)), (m.bitC 44 0 (by decide))⟩, ⟨(m.bitC 44 1 (by decide)), (m.bitC 44 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 44 3 (by decide)), (m.bitC 44 4 (by decide))⟩, ⟨(m.bitC 44 5 (by decide)), (m.bitC 45 0 (by decide))⟩⟩, ⟨⟨(m.bitC 45 1 (by decide)), (m.bitC 45 2 (by decide))⟩, ⟨(m.bitC 45 3 (by decide)), ⟨(m.bitC 45 4 (by decide)), (m.bitC 45 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRR {f : Assignment} (m : Model f) : RootsRRRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩, ⟨(m.bitC 46 2 (by decide)), (m.bitC 46 3 (by decide))⟩⟩, ⟨⟨(m.bitC 46 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 46 5 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩, ⟨(m.bitC 50 2 (by decide)), ⟨(m.bitC 50 3 (by decide)), (m.bitC 51 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨linkRootsRRRRLRL m, linkRootsRRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRLL {f : Assignment} (m : Model f) : RootsRRRRRLL f :=
  ⟨⟨⟨⟨(m.bitC 51 2 (by decide)), (m.bitC 51 3 (by decide))⟩, ⟨(m.bitC 51 4 (by decide)), (m.bitC 51 5 (by decide))⟩⟩, ⟨⟨(m.bitC 52 0 (by decide)), (m.bitC 52 1 (by decide))⟩, ⟨(m.bitC 52 2 (by decide)), (m.bitC 52 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 52 5 (by decide)), (m.bitC 53 0 (by decide))⟩, ⟨(m.bitC 53 2 (by decide)), (m.bitC 53 3 (by decide))⟩⟩, ⟨⟨(m.bitC 54 0 (by decide)), (m.bitC 54 1 (by decide))⟩, ⟨(m.bitC 54 2 (by decide)), ⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRLR {f : Assignment} (m : Model f) : RootsRRRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 54 4 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 56 0 (by decide)), (m.bitC 56 1 (by decide))⟩⟩, ⟨⟨(m.bitC 56 2 (by decide)), (m.bitC 56 3 (by decide))⟩, ⟨(m.bitC 56 5 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 8 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.conC 1 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 63 0 (by decide))⟩, ⟨(m.bitC 63 1 (by decide)), ⟨(m.bitC 63 2 (by decide)), (m.poolC true [11] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨linkRootsRRRRRLL m, linkRootsRRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [13] [] 0 0 (by decide)), (m.poolC true [14] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19] [] 0 0 (by decide)), (m.poolC true [21] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22] [] 0 0 (by decide)), (m.poolC true [25] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26] [] 0 0 (by decide)), (m.poolC true [28] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [35] [] 0 0 (by decide)), (m.poolC true [37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38] [] 0 0 (by decide)), (m.poolC true [41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [42] [] 0 0 (by decide)), (m.poolC true [44] [] 0 0 (by decide))⟩, ⟨(m.poolC true [49] [] 0 0 (by decide)), ⟨(m.poolC true [50] [] 0 0 (by decide)), (m.poolC true [52] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC false [9] [] 0 0 (by decide)), (m.poolC false [10] [] 0 0 (by decide))⟩, ⟨(m.poolC false [12] [] 0 0 (by decide)), (m.poolC false [17] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [18] [] 0 0 (by decide)), (m.poolC false [20] [] 0 0 (by decide))⟩, ⟨(m.poolC false [27] [] 0 0 (by decide)), ⟨(m.poolC false [29] [] 0 0 (by decide)), (m.poolC false [30] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [33] [] 0 0 (by decide)), (m.poolC false [34] [] 0 0 (by decide))⟩, ⟨(m.poolC false [36] [] 0 0 (by decide)), (m.poolC false [43] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [45] [] 0 0 (by decide)), (m.poolC false [46] [] 0 0 (by decide))⟩, ⟨(m.poolC false [51] [] 0 0 (by decide)), ⟨(m.poolC false [53] [] 0 0 (by decide)), (m.poolC false [54] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨linkRootsRRRRRRL m, linkRootsRRRRRRR m⟩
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
end Cert333555
namespace Q7.Orbit333555
open Cert333555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 63, 7, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit333555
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
namespace Packed333555
open Replay
def leaf (v : Nat) : Store := .tip (readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20342374440963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 1105927) (leaf 12644987756547)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 7305658333200028598407)) (.fork (leaf 1122313) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 7379454317793297612932) (leaf 1138699)))) (.fork (.fork (.fork (leaf 23640372502531) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 85221614641283) (leaf 94017707663491)) (.fork (leaf 111609893707907) (.fork (leaf 85221748859011) (leaf 94017841881219)))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 7453250302387237781643) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (leaf 86321394720907))) (.fork (.fork (leaf 95117487743115) (leaf 112709673787531)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (.fork (leaf 87420906365067) (leaf 96216999387275)) (.fork (leaf 113809185431691) (leaf 87420906365063))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (leaf 7600842271574514024582)) (.fork (leaf 16) (leaf 144))) (.fork (.fork (leaf 1140973581) (leaf 1140973577)) (.fork (leaf 2214731791) (.fork (leaf 3288473615) (leaf 5435957263))))) (.fork (.fork (.fork (leaf 1140957193) (leaf 2214731789)) (.fork (leaf 3288473613) (leaf 5435957261))) (.fork (.fork (leaf 2214731785) (leaf 3288473609)) (.fork (leaf 5435957257) (.fork (leaf 3288604689) (leaf 5436088337))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 5436219409) (leaf 673463561658670717739598970888)) (.fork (leaf 9731956877) (leaf 9731956873))) (.fork (.fork (leaf 10805715087) (leaf 11879456911)) (.fork (leaf 14026940559) (leaf 9731940489)))) (.fork (.fork (.fork (leaf 10805715085) (leaf 11879456909)) (.fork (leaf 14026940557) (leaf 10805715081))) (.fork (.fork (leaf 11879456905) (leaf 14026940553)) (.fork (leaf 11879587985) (.fork (leaf 14027071633) (leaf 14027202705)))))) (.fork (.fork (.fork (.fork (leaf 62870636594530327349788808) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 45631276212227)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 98416425328771))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496403) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 83418980840616371656237060)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091)))))) (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (.fork (leaf 7822230220957885309074) (leaf 7822230218758660702340)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 47830433718291) (leaf 17044108140551)) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 30238650327047) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)))))) (.fork (.fork (.fork (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279848181766) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 87421443301511)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 100615985488007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (leaf 6715326495144419672198))) (.fork (.fork (leaf 7895918115861830975622) (leaf 7896026205551489900690)) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)))) (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (.fork (leaf 31337759301653) (leaf 48929945346069)) (.fork (leaf 31337759301641) (.fork (leaf 48929945346057) (leaf 48932092846103)))))) (.fork (.fork (.fork (.fork (leaf 31338296188949) (leaf 31337759285257)) (.fork (leaf 48929945329673) (leaf 48932092846101))) (.fork (.fork (leaf 48932092911641) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 101715631349911) (leaf 119307817394327)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119309428007063) (leaf 101715631349909))) (.fork (.fork (leaf 119307817394325) (leaf 101715094446217)) (.fork (leaf 119307280490633) (leaf 119309428007061)))) (.fork (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))) (.fork (.fork (.fork (.fork (leaf 17044376608787) (leaf 17044376608779)) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (.fork (leaf 32437539397651) (leaf 32437539397643)) (.fork (leaf 50031738724379) (leaf 50029859659795)))) (.fork (.fork (.fork (leaf 32437673615371) (leaf 50029859659787)) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (.fork (leaf 50031738707979) (leaf 85231410240267290920763402)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 85232590957989897477251090) (leaf 85232590957989897477251082))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85232590957988797898440714) (leaf 85232590957989897410068490)) (.fork (leaf 87421711769747) (leaf 87421711769739))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027)))) (.fork (.fork (.fork (leaf 102814874558603) (leaf 120407060603019)) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 102815008776331)) (.fork (leaf 120407194820747) (.fork (leaf 120409073901723) (leaf 120409073868947)))))) (.fork (.fork (.fork (.fork (leaf 120409073868939) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263826))) (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (.fork (leaf 33537319477275) (leaf 51129505521691)) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51131384569883) (.fork (leaf 33537319477269) (leaf 51129505521685)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51131384602653) (leaf 33537050976269)) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (.fork (leaf 51131384569869) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084)))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (leaf 103914654638229))) (.fork (.fork (leaf 121506840682645) (leaf 121508719763613)) (.fork (leaf 103914386137229) (leaf 121506572181645)))) (.fork (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 52229017165847)) (.fork (leaf 52231030448159) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (.fork (leaf 34636696838159) (leaf 52228882882575)) (.fork (leaf 52231030431767) (leaf 52231030431759))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572064459407374) (leaf 88521357615255)) (.fork (leaf 105014166282395) (leaf 122606352326811))) (.fork (.fork (leaf 105014166282391) (leaf 122606352326807)) (.fork (leaf 122608365609119) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592727) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470673) (leaf 18144022437905)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342700049)) (.fork (leaf 88521357631633) (leaf 88521357598865))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893777) (leaf 123705863938193)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 8265006124671624773784) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283)))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 88253503491431971867082756)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 88255274414894044227608580)) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)) (.fork (leaf 8412526040113757855876) (leaf 1368103)))) (.fork (.fork (.fork (leaf 25841275035683) (leaf 30239321546787)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199971) (leaf 56628540137507)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952419553286) (leaf 88859811120685952352403462)))) (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005338427555)) (.fork (leaf 127005875298467) (leaf 100617059360903))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (leaf 6715398561535624495238)))) (.fork (.fork (.fork (leaf 8486322024707362447522) (leaf 8486285992611741450374)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494))) (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 26940786663461) (.fork (leaf 31338833174565) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 31339370061863)) (.fork (leaf 57727649128487) (leaf 31338833174537))) (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 31339370061861) (.fork (leaf 57727649128485) (leaf 31338833158153))))) (.fork (.fork (.fork (leaf 57728185999397) (leaf 57727112224777)) (.fork (leaf 57728186064937) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318121824421) (leaf 101716168335525)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 101716705222823) (leaf 128104984289447)) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 101716705222821)) (.fork (leaf 128104984289445) (leaf 101716168319113))) (.fork (.fork (leaf 128105521160357) (leaf 128104447385737)) (.fork (leaf 128105521225897) (.fork (leaf 128105521160329) (leaf 6789194545579406164104)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 32438613270539) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 32438747488267)) (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 58827831861259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90067113590792198824411146) (leaf 90068884532267570048622626)) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267570048622602))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (.fork (leaf 96218878664843) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129204227498147))) (.fork (.fork (leaf 102815948431499) (leaf 129205167038635)) (.fork (leaf 129204227498123) (.fork (leaf 102816082649251) (leaf 129204361715875)))))) (.fork (.fork (.fork (.fork (leaf 102816082649227) (leaf 129205167055019)) (.fork (leaf 129204361715851) (leaf 129205167022243))) (.fork (.fork (leaf 129205167022219) (leaf 6862972516324592599178)) (.fork (leaf 8633913991695816810658) (leaf 8633859947400709554314)))) (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 26941055131685) (leaf 33538393350187)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403964941) (leaf 59926672416805))) (.fork (.fork (leaf 59927477755949) (leaf 59927477723173)) (.fork (leaf 59926403915789) (leaf 59927477723149)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 103915728511147) (leaf 130304007577771)))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (leaf 130304007577765)))) (.fork (.fork (.fork (leaf 130304812916909) (leaf 103915460010125)) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349415))) (.fork (.fork (leaf 34637904994347) (leaf 34637904994343)) (.fork (leaf 61027123601455) (leaf 34637770743847)))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61027123585067) (leaf 34637770711055))) (.fork (.fork (leaf 61027123585063) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (leaf 97318524510375))) (.fork (.fork (leaf 105015240155307) (leaf 131403519221931)) (.fork (leaf 105015240155303) (.fork (leaf 131403519221927) (leaf 131404458762415))))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 26941189333009)) (.fork (leaf 26941055115281) (leaf 62125695672337))) (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 106114751783057) (.fork (leaf 132503030849681) (leaf 97318390276241)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132503030833297)) (.fork (leaf 106114751733905) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827497320616) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 100617462112419)) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 6863008549520194945170) (leaf 1482805))) (.fork (.fork (leaf 33538930286643) (leaf 31339638579237)) (.fork (leaf 31339638579221) (leaf 33538661834773)))) (.fork (.fork (.fork (leaf 33538930286629) (leaf 33538930286613)) (.fork (leaf 64325524332597) (leaf 31339638464533))) (.fork (.fork (leaf 64325255864357) (leaf 64325255864341)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797)))))) (.fork (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 103916265447603) (leaf 101716973740197)))) (.fork (.fork (.fork (leaf 101716973740181) (leaf 103915996995749)) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 134702859493557) (.fork (leaf 101716973625493) (leaf 134702591025317)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702591025301) (leaf 103915996881045)) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 34638441930803) (leaf 31339772796951)) (.fork (leaf 34638441930791) (.fork (leaf 34638441930775) (leaf 31339772698647)))))) (.fork (.fork (.fork (.fork (leaf 65424767508503) (leaf 34638307680279)) (.fork (leaf 30239992635415) (leaf 34638307581975))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 105015777091763) (leaf 101717107957927)) (.fork (leaf 101717107957911) (.fork (leaf 105015777091751) (leaf 105015777091735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505339063) (leaf 101717107859607)) (.fork (leaf 135802102669479) (leaf 135802102669463))) (.fork (.fork (leaf 105015642841255) (leaf 105015642841239)) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))) (.fork (.fork (leaf 94300641436780481776877608) (leaf 94300641436780481776877592)) (.fork (leaf 94300641436780481776779288) (.fork (leaf 94300641436780481642561560) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719529))) (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136901614182553) (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024)))))) (.fork (.fork (.fork (.fork (leaf 9150449853405433594008) (leaf 9150418326558640242840)) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1531963) (leaf 34638710399027)) (.fork (leaf 34638710399019) (leaf 34638710399003)))) (.fork (.fork (.fork (leaf 67624193466427) (leaf 33539064487979)) (.fork (leaf 33539064487963) (leaf 33539064422427))) (.fork (.fork (leaf 67624059232299) (leaf 67624059232283)) (.fork (leaf 34638576115755) (.fork (leaf 34638576115739) (leaf 34638576050203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))) (.fork (.fork (.fork (leaf 105016045559987) (leaf 105016045559979)) (.fork (leaf 105016045559963) (leaf 138001528627387))) (.fork (.fork (leaf 103916399648939) (leaf 103916399648923)) (.fork (leaf 103916399583387) (.fork (leaf 138001394393259) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 105015911276715) (leaf 105015911276699)) (.fork (leaf 105015911211163) (leaf 138001528610987))) (.fork (.fork (leaf 138001528610971) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 33539064504365)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33539064504349) (leaf 33539064438813)) (.fork (leaf 68723570860061) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 95507501207548606221221916)))) (.fork (.fork (.fork (leaf 95509714830349899919687724) (leaf 95509714830349899919687708)) (.fork (leaf 95509714830349899919622172) (leaf 95509714816837451367415836))) (.fork (.fork (leaf 95509714830349899516968988) (leaf 106115557187765)) (.fork (leaf 106115557187757) (.fork (leaf 106115557187741) (leaf 103916399665325)))))) (.fork (.fork (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 103916399599773) (leaf 139100906021037))) (.fork (.fork (leaf 139100906021021) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 106115557073053)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (leaf 139100905906333))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (.fork (leaf 9298023808194401632412) (leaf 9298010295745849426076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9298023808193998979228) (leaf 1564735)) (.fork (leaf 35738356244511) (leaf 35738356146207))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 34638576082975)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216607263))) (.fork (.fork (leaf 96111964126363120197550110) (leaf 96114251527134608856891438)) (.fork (leaf 96114251527134608856891422) (.fork (leaf 96114251527134608856825886) (leaf 96114251527134608588390430)))))) (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691405471) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551))))) (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646))) (.fork (.fork (leaf 1581121) (leaf 70922862583869)) (.fork (leaf 70922862583865) (leaf 70922862567481)))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197744825)) (.fork (leaf 141300197744817) (leaf 141300197744801))) (.fork (.fork (leaf 141300197728441) (leaf 141300197728433)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695665) (leaf 141300197695649)))))) (.fork (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 1597507)) (.fork (leaf 39037293846531) (leaf 41236317102083))) (.fork (.fork (leaf 54430456635395) (leaf 41236451319811)) (.fork (leaf 109414629007491) (leaf 111613652263043)))) (.fork (.fork (.fork (leaf 116011698774147) (leaf 124807791796355)) (.fork (leaf 111613786480771) (leaf 116011832991875))) (.fork (.fork (leaf 124807926014083) (leaf 116012101427331)) (.fork (leaf 124808194449539) (.fork (leaf 8338874188302428700867) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181763) (leaf 55530236715075)) (.fork (leaf 55531042021443) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 55530236715013)))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 97926681115943860034904068) (leaf 112713432342723)))))) (.fork (.fork (.fork (.fork (leaf 117111478853827) (leaf 125907571876035)) (.fork (leaf 117111747289283) (leaf 125907840311491))) (.fork (.fork (leaf 125908377182403) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)) (.fork (leaf 8412670172896167501956) (leaf 1630279))) (.fork (.fork (leaf 43435608825923) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 56630151012419)) (.fork (leaf 56630687883331) (leaf 56630687948871))) (.fork (.fork (leaf 56630151012359) (leaf 98531217821735768226848834)) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622)))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768226848774) (leaf 98531217821735768159698950)) (.fork (leaf 113812943986883) (leaf 118210990497987))) (.fork (.fork (leaf 127007083520195) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (leaf 118211393151171))) (.fork (.fork (leaf 127007486173379) (leaf 127008023044291)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 8486466157489772093634)) (.fork (leaf 7896134315035445444742) (leaf 8486430125394151096454))) (.fork (.fork (leaf 8486466154191170060422) (leaf 8486466157489772093574)) (.fork (leaf 8486466157489704943750) (leaf 1646665)))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 48933703852103))) (.fork (.fork (leaf 57730333745223) (leaf 57730333745221)) (.fork (leaf 57730333810761) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119311039013061) (leaf 128107132035269))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 128107668971721) (leaf 128107668906121)))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8560262142083443769540) (leaf 7969930299079227113608)) (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288))) (.fork (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096)) (.fork (leaf 1663051) (leaf 43435877294147)))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 43435877294091) (leaf 50032947060803))) (.fork (.fork (leaf 58829979623499) (leaf 58829174300739)) (.fork (leaf 58829979639883) (.fork (leaf 58829174300683) (leaf 58829979607107)))))) (.fork (.fork (.fork (.fork (leaf 58829979607051) (leaf 99739700883462732043010058)) (.fork (leaf 99740291179273090748661770) (leaf 99740291233317385855918090))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 113813212455107) (leaf 120410416455883)))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 113813212455051)) (.fork (leaf 120410282221763) (leaf 129206375243971))) (.fork (.fork (leaf 129207314784459) (leaf 120410282221707)) (.fork (leaf 129206375243915) (.fork (leaf 120410416439491) (leaf 129206509461699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129207314800843) (leaf 120410416439435)) (.fork (leaf 129206509461643) (leaf 129207314768067))) (.fork (.fork (leaf 129207314768011) (leaf 8634058124478226456770)) (.fork (leaf 8043708269824413548682) (leaf 8634004080183119200394)))) (.fork (.fork (.fork (leaf 8634058124478226456714) (leaf 8634058123378647646346)) (.fork (leaf 8634058124478159274122) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (.fork (leaf 51132458688581) (leaf 59928551710789)))))) (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 59929625501773))) (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 130305886871749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 121510062301381) (leaf 130306155323589)) (.fork (leaf 130306960662733) (leaf 130306960629957)))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 130306960629901) (leaf 8707854109071898132676))) (.fork (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260)) (.fork (leaf 8707854109071898132620) (.fork (leaf 8707854107422429315212) (leaf 8707854109071898083468)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 61029271347279) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 61029271330891)) (.fork (leaf 52232104534031) (leaf 61029271330887)))) (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 114912858300615) (leaf 122609573945547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405666967755) (leaf 122609573945543)) (.fork (leaf 131405666967751) (leaf 131406606508239))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 131406606491851)))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 131406606491847) (leaf 122609439662223))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 8781650092566125297862) (.fork (leaf 8191291231262545068174) (leaf 8781587041621250719886)))))) (.fork (.fork (.fork (.fork (leaf 8781650092566125297806) (leaf 8781650092566125265038)) (.fork (leaf 8781650092016033906830) (leaf 1712209))) (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 44535388905489) (.fork (leaf 114912858316945) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 8855446076609906966728) (leaf 1728595))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63228026216531) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691523)) (.fork (leaf 133605361377491) (leaf 133605092909251)))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344707)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 48933972369429)) (.fork (leaf 51132995625029) (.fork (leaf 46734814781461) (leaf 51133264076869)))))) (.fork (.fork (.fork (.fork (leaf 64327672078421) (leaf 51133264076821)) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 64327672045589) (leaf 64327135043605)))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 121510599237843)) (.fork (leaf 119311307530437) (.fork (leaf 119311307530389) (leaf 121510330785989))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 117112149942421)) (.fork (leaf 121510599237829) (leaf 134705007239381))) (.fork (.fork (leaf 121510599237781) (leaf 134704738771141)) (.fork (leaf 119311307415701) (leaf 134704738771093)))) (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 134705007206549) (leaf 134704470204565))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721043) (leaf 48934106587207))) (.fork (.fork (leaf 52232775721031) (leaf 65427317923927)) (.fork (leaf 52232775720983) (leaf 65426915254343)))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641470535)) (.fork (leaf 47834326425623) (leaf 65427317907527))) (.fork (.fork (leaf 52232641372183) (leaf 65427317907479)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))) (.fork (.fork (leaf 122610110882003) (leaf 119311441748167)) (.fork (leaf 119311441748119) (leaf 122610110881991)))) (.fork (.fork (.fork (leaf 135804653084887) (leaf 122610110881943)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 135804250415255) (leaf 122609976631495)) (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804653068487)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 135804116066455) (leaf 9076798002144061571270))) (.fork (.fork (leaf 8191327264458147414166) (leaf 9076798002144061571222)) (.fork (leaf 9076770979996205891734) (leaf 9076798002144061472918)))) (.fork (.fork (.fork (leaf 9076798001593970114710) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 48934106603593))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 53332287332425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 53332287234073))) (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103972048137830297584173080) (leaf 103972048106303450790821912)))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 123709622395033) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (.fork (leaf 52233044189267) (leaf 52233044189259)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341212251) (leaf 52233044189211)) (.fork (leaf 51133398278171) (leaf 51133398212635))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905995)) (.fork (leaf 52232909905947) (leaf 67626341195851)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 50033349713947) (leaf 67626072629275))) (.fork (.fork (leaf 104576584825608357357961290) (leaf 104576584825608357357961242)) (.fork (leaf 104576584825608357357895706) (.fork (leaf 104576584816600607743361050) (leaf 104576584825607806998102042)))))) (.fork (.fork (.fork (.fork (leaf 122610379350227) (leaf 122610379350219)) (.fork (leaf 138003676373211) (leaf 122610379350171))) (.fork (.fork (leaf 121510733439179) (leaf 121510733439131)) (.fork (leaf 138003542139083) (leaf 121510733373595)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245066955)) (.fork (leaf 122610245066907) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675210))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8191345281055680184474) (leaf 9224371956933029675162)) (.fork (leaf 9224371956933029609626) (leaf 9224362949183415074970))) (.fork (.fork (leaf 9224371956382669815962) (leaf 1810525)) (.fork (leaf 53332555816989) (leaf 51133398294605)))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 51133398229021)) (.fork (leaf 68725718605853) (leaf 53332555767837))) (.fork (.fork (leaf 53332555702301) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)) (.fork (leaf 105181121517887267174711324) (leaf 105181121531399715324264476))) (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 123709890977949) (leaf 121510733455565)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766861) (leaf 121510733389981))) (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 139103053717709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)))) (.fork (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (.fork (leaf 53332690034719) (leaf 52232909938767)) (.fork (leaf 69825364451415) (.fork (leaf 52232909938719) (leaf 69825364451407)))))) (.fork (.fork (.fork (.fork (leaf 52232909873183) (leaf 69825364451359)) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910)))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 105785658228184424395685918)) (.fork (leaf 105785658223678075989245982) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 123710025195679)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122610245099727) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612367))) (.fork (.fork (leaf 122610245034143) (leaf 140202699612319)) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161194654) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (.fork (leaf 9371950412022486253726) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 70925010329689)) (.fork (leaf 70925010313305) (leaf 70925010313297))) (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345490641) (.fork (leaf 141302345490593) (leaf 141302345474265))))) (.fork (.fork (.fork (leaf 141302345474257) (leaf 141302345474209)) (.fork (leaf 141302345441489) (leaf 141302345441441))) (.fork (.fork (leaf 8302034753247350751392) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63229100089443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564419))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782147) (leaf 133606166782115)))) (.fork (.fork (.fork (leaf 133606435217603) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430972003) (leaf 57731139264581)) (.fork (leaf 59930162520101) (.fork (leaf 55531981545509) (leaf 64328745951333)))))) (.fork (.fork (.fork (.fork (leaf 59930430971973) (leaf 59930430971941)) (.fork (leaf 64328477483077) (leaf 64328477483045))) (.fork (.fork (leaf 57731139018789) (leaf 64328745918533)) (.fork (leaf 59930162274341) (leaf 64328208785445)))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 134706081112293))) (.fork (.fork (leaf 130307766132933) (leaf 130307766132901)) (.fork (leaf 134705812644037) (leaf 134705812644005)))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 134706081079493)) (.fork (leaf 134706081079461) (leaf 130307497435301))) (.fork (.fork (leaf 134705543946405) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))) (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 57731273482279) (leaf 61029942616135)) (.fork (leaf 61029942616103) (.fork (leaf 57731273252903) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 65428391780391) (leaf 61029808136231))) (.fork (.fork (leaf 65427854647335) (leaf 108203214782563847118798918)) (.fork (leaf 108203214782563847118798886) (.fork (leaf 108202919607636519910162470) (leaf 108203214755541699262988326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 108203214782563297027211302)) (.fork (leaf 131407277777123) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 135805726957799)) (.fork (leaf 131407277777095) (leaf 131407277777063)))) (.fork (.fork (.fork (leaf 135805324288199) (leaf 135805324288167)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 127008828350631)) (.fork (leaf 135805726941383) (.fork (leaf 135805726941351) (leaf 131407143297191)))))) (.fork (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394310)) (.fork (leaf 9076870068535266394278) (leaf 8781695141208057757862))) (.fork (.fork (leaf 9076843046387410583718) (leaf 9076870068535266164902)) (.fork (leaf 9076870067985174806694) (leaf 1908841)))) (.fork (.fork (.fork (leaf 57731273498697) (leaf 57731273498665)) (.fork (leaf 62129454243913) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738601) (leaf 57731139051561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751488355205487820872)) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 108807751456828358694338600) (leaf 108807751488355205487591464)) (.fork (leaf 108807751488355205353373736) (leaf 132506789404901)))) (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659657)) (.fork (leaf 128108608659625) (leaf 132506789404873))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048))))) (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 1925227))) (.fork (.fork (leaf 61030211084387) (leaf 67627415085163)) (.fork (leaf 61030211084363) (.fork (leaf 61030211084331) (leaf 59930565173323))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930565173291) (leaf 67627280851019)) (.fork (leaf 67627280850987) (leaf 59930564976683))) (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627415068747) (leaf 67627415068715)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 58830516477995)) (.fork (leaf 67627146371115) (leaf 109412288176133265261609034))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 109411845445267746617638954)) (.fork (leaf 109412288176133265261412394) (.fork (leaf 109412288167125515646877738) (leaf 109412288176132714901618730)))))) (.fork (.fork (.fork (.fork (leaf 131407546245347) (leaf 138004750246123)) (.fork (leaf 131407546245323) (leaf 131407546245291))) (.fork (.fork (leaf 130307900334283) (leaf 130307900334251)) (.fork (leaf 138004616011979) (leaf 138004616011947)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411962027) (leaf 138004750229707))) (.fork (.fork (leaf 138004750229675) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 9224444023324234498250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 8781713157805590528170)) (.fork (leaf 9224444023324234301610) (leaf 9224435015574619766954))) (.fork (.fork (leaf 9224444022773874507946) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 62129722712141)))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189709) (leaf 59930565189677))) (.fork (.fork (leaf 68726792478797) (leaf 68726792478765)) (.fork (leaf 59930564993069) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228)) (.fork (leaf 110016824881924623630434348) (leaf 110016824868412175078228012)))) (.fork (.fork (.fork (leaf 110016824881924623227781164) (leaf 132507057873125)) (.fork (leaf 132507057873101) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350669)) (.fork (leaf 130307900350637) (.fork (leaf 139104127639757) (leaf 139104127639725)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 62129856929895) (leaf 62129856929871)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 61030076833871)) (.fork (leaf 61030076833839) (leaf 69826438324303))) (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422)) (.fork (leaf 110621361578709332567638062) (leaf 110621361578709332299202606))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 132507192090855)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 140203773485287) (leaf 131407411994831))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485263)) (.fork (leaf 140203773485231) (leaf 131407411798191)))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762366017710)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)))))) (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 70926084202605) (leaf 70926084202601))) (.fork (.fork (leaf 70926084202545) (leaf 70926084186217)) (.fork (leaf 70926084186193) (.fork (leaf 141303419363565) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 141303419347153))) (.fork (.fork (leaf 141303419347121) (leaf 141303419314385)) (.fork (leaf 141303419314353) (.fork (leaf 8892402629997261095088) (leaf 114))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))))) (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 66528306159669))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 65428660215895) (.fork (leaf 65428660215863) (leaf 65428660084791)))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376855) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (leaf 70926621122617))) (.fork (.fork (leaf 70926621024345) (leaf 70926621024313)) (.fork (leaf 70926620893241) (.fork (leaf 141303956300009) (leaf 141303956299993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 141303956283625)) (.fork (leaf 141303956283609) (leaf 141303956283577))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 2056315) (leaf 67627683504219)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))))) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665179)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 70926889492573) (leaf 70926889492541)))) (.fork (.fork (.fork (leaf 70926889361469) (leaf 141304224768237)) (.fork (leaf 141304224768221) (leaf 141304224768189))) (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (.fork (leaf 141304224653533) (leaf 141304224653501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 70927023792191))) (.fork (.fork (leaf 70927023726687) (leaf 70927023726655)) (.fork (leaf 70927023595583) (leaf 141304358985967)))) (.fork (.fork (.fork (leaf 141304358985951) (leaf 141304358985919)) (.fork (leaf 141304358953199) (leaf 141304358953183))) (.fork (.fork (leaf 141304358953151) (leaf 141304358887647)) (.fork (leaf 141304358887615) (.fork (leaf 141304358756543) (leaf 140204310388927)))))) (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 128)) (.fork (leaf 256) (leaf 8658083965))) (.fork (.fork (leaf 8658083961) (leaf 8658083953)) (.fork (leaf 8658083937) (.fork (leaf 8658083905) (leaf 8658067577))))) (.fork (.fork (.fork (leaf 8658067569) (leaf 8658067521)) (.fork (leaf 8658034801) (leaf 8658034785))) (.fork (.fork (leaf 8658034753) (leaf 8657969249)) (.fork (leaf 8657969217) (.fork (leaf 8657838145) (leaf 950776942677992641820227272768)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17249067261) (leaf 17249067257)) (.fork (leaf 17249067249) (leaf 17249067233))) (.fork (.fork (leaf 17249067201) (leaf 17249050873)) (.fork (leaf 17249050865) (leaf 17249050849)))) (.fork (.fork (.fork (leaf 17249050817) (leaf 17249018097)) (.fork (leaf 17249018081) (leaf 17249018049))) (.fork (.fork (leaf 17248952545) (leaf 17248952513)) (.fork (leaf 17248821441) (.fork (leaf 77682855991272830574264512) (leaf 3162371)))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3375377))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3522833) (leaf 3178773)) (.fork (leaf 3195157) (leaf 3227925)))) (.fork (.fork (.fork (leaf 3277077) (leaf 3162391)) (.fork (leaf 3211543) (leaf 3227927))) (.fork (.fork (leaf 3277079) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689)))))) (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3162395)) (.fork (leaf 3195163) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3293467)) (.fork (leaf 3326235) (leaf 3375389)))) (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3473695) (.fork (leaf 3178789) (leaf 3195173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3260709) (leaf 3309861)) (.fork (leaf 3326245) (leaf 3162407))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3260711) (leaf 3309863)))) (.fork (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3162411) (.fork (leaf 3195179) (leaf 3244331)))))) (.fork (.fork (.fork (.fork (leaf 3260715) (leaf 3309867)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (leaf 3522861)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3440943) (leaf 3457327))) (.fork (.fork (leaf 3506479) (leaf 3375413)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871)))) (.fork (.fork (.fork (leaf 3178809) (leaf 3211577)) (.fork (leaf 3227961) (leaf 3309881))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491)))))) (.fork (.fork (.fork (.fork (leaf 3178813) (leaf 3195197)) (.fork (leaf 3277117) (leaf 3309885))) (.fork (.fork (leaf 3162431) (leaf 3211583)) (.fork (leaf 3244351) (.fork (leaf 3277119) (leaf 3309887))))) (.fork (.fork (.fork (leaf 3326271) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (.fork (leaf 3293509) (leaf 3162439))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3375433))) (.fork (.fork (leaf 3424585) (leaf 3457353)) (.fork (leaf 3490121) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3375437)) (.fork (leaf 3391821) (.fork (leaf 3440973) (leaf 3457357)))))) (.fork (.fork (.fork (.fork (leaf 3490125) (leaf 3539277)) (.fork (leaf 3359055) (leaf 3408207))) (.fork (.fork (leaf 3440975) (leaf 3457359)) (.fork (leaf 3490127) (leaf 3375445)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3473749) (leaf 3490133))) (.fork (.fork (leaf 3359063) (leaf 3408215)) (.fork (leaf 3424599) (.fork (leaf 3473751) (leaf 3490135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3539287) (leaf 3178841)) (.fork (leaf 3211609) (leaf 3277145))) (.fork (.fork (leaf 3293529) (leaf 3359067)) (.fork (leaf 3391835) (leaf 3440987)))) (.fork (.fork (.fork (leaf 3473755) (leaf 3490139)) (.fork (leaf 3539291) (leaf 3178845))) (.fork (.fork (leaf 3195229) (leaf 3244381)) (.fork (leaf 3277149) (.fork (leaf 3293533) (leaf 3342685)))))) (.fork (.fork (.fork (.fork (leaf 3162463) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3514795) (leaf 3162467))))) (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3359079) (leaf 3408231)) (.fork (leaf 3424615) (.fork (leaf 3457383) (leaf 3178857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3228009) (leaf 3260777)) (.fork (leaf 3309929) (leaf 3342697))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3441003) (leaf 3457387)))) (.fork (.fork (.fork (leaf 3539307) (leaf 3178861)) (.fork (leaf 3244397) (leaf 3260781))) (.fork (.fork (leaf 3162479) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3260783) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3309935) (leaf 3482023)) (.fork (leaf 3359091) (leaf 3391859))) (.fork (.fork (leaf 3424627) (leaf 3473779)) (.fork (leaf 3539315) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3416479))) (.fork (.fork (leaf 3383707) (leaf 3178881)) (.fork (leaf 3211649) (.fork (leaf 3244417) (leaf 1245208))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1277980) (leaf 1294366)) (.fork (leaf 1376296) (leaf 1409068))) (.fork (.fork (leaf 1425454) (leaf 1474612)) (.fork (leaf 1490998) (leaf 1523770)))) (.fork (.fork (.fork (leaf 1638472) (leaf 1671244)) (.fork (leaf 1687630) (leaf 1736788))) (.fork (.fork (leaf 1753174) (leaf 1785946)) (.fork (leaf 1867876) (.fork (leaf 1884262) (leaf 1917034)))))) (.fork (.fork (.fork (.fork (leaf 1212436) (leaf 1228822)) (.fork (leaf 1261594) (leaf 1343524))) (.fork (.fork (leaf 1359910) (leaf 1392682)) (.fork (leaf 1507384) (.fork (leaf 1540156) (leaf 1556542))))) (.fork (.fork (.fork (leaf 1605700) (leaf 1622086)) (.fork (leaf 1654858) (leaf 1769560))) (.fork (.fork (leaf 1802332) (leaf 1818718)) (.fork (leaf 1900648) (.fork (leaf 1933420) (leaf 1949806)))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem exactSeed (f : Nat → Bool) : Claims f s0 ↔ Cert333555.Roots f := Iff.rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem start {f : Nat → Bool} (c : Cert333555.Roots f) : Good f s0 := init ((exactSeed f).mpr c)
def a0 : List Nat := [17986326528,2555188035206958122131335024641,36243148802,37316890627,39464374276,43759341573,52349276166,37316956167,39464439816,43759407113,52349341706,39464570891,43759538188,52349472781,43759800334,52349734927,52350259216,234555518615963271040208913,81369497767954,151738241945619,151742536912916,327691245096981,362875617185814,362878838411287,433247582588952,433251877556249,85768081215514,156141120360475,367273663762460,367275274375198,367277421858847,437646166036512,437650461003809,340886458568738,446439574835235,340886995439652,376074588753957,446443332931622,446447627898919,2693854246634682864360789119016,38390894633,38390763562,43222798379,47517765676,56107700269,37853892654,43222732847,47517700144,56107634737,43222601778,47517569075,56107503668,47518355509,56108290102,56108814391,251482546378114711792390200,50583172649017,332092513292346,340888606314555,340889143185468,393666775060541,354085430530110,354085430399039,424454711644224,494823455821889,354084893528130,85771840229443,94567933251652,94568470122565,367281180872774,376077273894983,376077810765896,393669996810313,499223113076810,107764220465227,389274098110540,389274097979469,389273561108558,530012123336783,424459006939216,530012123205713,156149175390290,437658516033619,446454609055828,446455145926741,499232777801814,459651433271383,459651433140312,459650896269401,530020714319962,530020714188891,66311589980,65774129245,66311000158,66309427295,60940718176,302267762492004626020765793,257312834621538,556418657849443,538822176313445,538822175264870,538817880297575,261711418069096,547623101239401,547623100190826,560817240772715,560817239724140,543220759761005,543220758712430,543216463745135,270508586012784,270508584964209,270504289996914,26040373363,68459335796,68459204725,68458942582,68457369719,67922333816,67922071673,67921547386,66848329851,66847805564,66846756989,64700321918,64699273343,307104351286267064900128896,2416744297419719984415066329222,36012296340163349581963,37634708984360607813774,4594067489201885333,2810450701072109718,3278745884057964696,10973229897432633152145762878650215406532530338,2297877872327683874247232753834,694491337919925693803705349031066471019106622296101087,2010652806095694520773513449697,11330139855165472055251685588216194323279581411,1263281024837111669567496627244352815796466,11151712102876455280176354895618203033992466679,286549954688454516608930041,1350394640970720502776650464467365617471738,2278020050173109356807255789829,2278020049434987392280277848334,1921489691638559018391263383824,1881881655748592835267933802771,299849762161795914414723364,2846483888619622703,18012661590352666903965637693641008,2702461068111745333,278079799997522262062469498,268413264137713599937974670,297426745722423392894390674,543220755534227,279292858428203955273798036,2287967096243936987947092087189,543220755534230,50222503135179040773703457624583860533163932251517361098396130,2129499885127557560317533524456,1990788943886490223280664842733,24517888077107785697991297032645362891258196550814093217741863913539998207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 54230665875875244573265446187704385030805428541015995733966720732874804467668542137786641450574121167145359743108033412980153942893856718190895523749655417581898749256000586656864904633608049684428680300006598890777461287985091241919700088274204123375466656971549682153701160938681533967300526792439101063746131225981800569368207028323011067368121075061463944800045181227492118508312437893028242898055750943085098052247179569106002235705032561675359057916386782166295606548044278663105033648496578697234792483047328349599050746943592553496993335179913347471022173902846252868310827550894870929988921753924042541914393432903011265537359281149478749602432544331996842489317053285307765341508259576925692659619045949090471055134477906837465861816275328468847067178396960580743983414649551309366527717875450715913715321443477140034203256519545987193013518070374886322223093270374057232420651644721707418009783588655321582192865319864621044530779372075250530729284584751989777229232216416046516882820723866038654937210377732806742998943635102714350764137266909689909084545849699949503029963995120908171824339417158990583827103299315194482519121569485900291737350353282660855239546051280709005061895564498831029138088870562270849254199532171027664071517431380606502533124403038716720046484662990692286692627725345025800053491307170580855387087152090591965742123024545137547674417953215475003308270725990629751728211095948153451535299137602874128292918767467644237552717084894458024265718092170757695275749827173762486605744847438707519743636925286941442846281875054359080605920344870714547153000058460215269174380690586647858339167521324955554295004850247287492851244157352245391491383343219846863817177410464344954489614516278991460393602122148038232190058264010805827022456811689245610638596794808632572563670728477463466586575047588353468832517605017980057818265503339000175830680323511394969082664226180945902685212548449597760095933430583569987814421060311844107466622459389964015337005386379740260674944727876641625741751483009225328691920489471010017351225622408417231259047065297563024209983230025254822938208142262902994607224970739961983256439272528149619046578237917321539259043584405892058732773744848374681793819842913906440878184609266534502301731824719247347179492336814309834993203458601942117883630646397531555243913026185873801226674144061309347374227732059794955250330019572840839406206865111843493975997913650905499643657351201757580631500519309098528378168726200107840120929775340503848281942652586237098647406975188213080831244647907654769331522078302520232448392586368498798605358886714391681892288111950901679068986521902333193216954680522911270577870939693475904309188787509807747412435328829700995980720188208083470042826838311593154645595337863426775896704961261147166218291327593935891838304562114457415316858029821216861093967251213422406477270121740461750766562198072135076533843482715505862861223895292732744918901185064750457272344180617191609854320852963157968222403788392847656664900360738429449701858186229742818538421135398691141034271614347552111610729290595031465032114202048787533145554462022647697222146698644149608727192258428800239737245381611650214268448493269559572001735209677136777425413145363946037314899502129690646784916557615459436055018978658312715453753335169219184059227737608004260088686685033116020393607362110966989592710748667623366755868265988238074655607817273811664898)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [295010370147111160102130195,32764840560311006859807,160539703808584,336487338185289,336487338119754,371676005306956,442044749484621,442049044451918,380468877169231,380473172202064,450846211347025,349683088462418,384867460551251,455236204728916,349683088331349,384871755649622,455240499827287,455244794794584,129756600832601,129757137703514,402469848453723,411266478346844,402469311058525,424462765691487,424462765560416,424462228689505,424462227903074,424461154685539,424461154161252,494840100852325,494840100721254,494840100459111,494838489846376,226526510551657,235323140444778,508035851194987,516831944217196,503637266764397,516832481088110,248519427789423,248518890787440,530028768432753,530028768301682,530028767515251,530028231430772,530028230644341,530027156902518,530027155853943,547623101829752,547623100256889,547622564958842,547622563385979,547619343209084,547619342160509,547615047193214,274907169460863,556418656539264,556416510104193,556416509055618,556412214088323,279301456892548,560817241559685,560817241035398,560817239986823,560815093551752,560815092503177,560810797535882,280504588657459513487659660,2129499891030677800062742139616,299841498074500688627110644,14604880047576503616343981614207734,50222503135138479196510122961862493103142911162857585009038311,33945288079029109560300,139585248575865456961717322450773677044,262365240388335740371309562,9902701579075053279022838809494609450763588607]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 40603397361931477916240872812195524396974454948504363951423669064321286342868489503105628419406134681757609735957958055634611086276326650465526861486091876491398359013268948264638147125116518109051249449122063653777910134468339581200561281264264215265670959483569659771649840837222681353268905994799681040173178083563730430414491708755295604392808801793657427037830605138800104397402779343387933343041615336742282341035307540637015625501835878905287085291468400038736723065119802528799767509202298366188592470085456341657638288046305224482701378982320711989030294035919485513830747634754079885784711023616709008709719186793937704459698293096463611377418435562552578310323294245288960228428080297027857762106797870283329265005400000635752278914489751773978503108732377253236361280150539608899272120203825323324573222460330333905219452088148448014128166903337501480541445193682311429079816715673767173545096055998727274340553823408078774189854826435452841768936550611810156024926452147403622044040332814172722491378524384109086469233262293136762824734338431662486436608799879605582655775142398557676919829412027754560771046808916141977466804036076615387622165399605514718728648130467735797564066119626162578206348122831049734583158507140390933995519367604237963884895148112345928167061730746550188980904044822402721690159150459226544281474047353595649010863324676164568214272662427442165418714980568332359683258690232524291239076975167269747480122976916934079088798192075226700216449280794591994947367204334342393659847431700349159996604737763972545631950506365177340389727736845661302469872144623427483362759223239880743920360555257891841688220993097176904031690085438472361548517016495872857798848733685410066390650200950055382738108923835751309955250958744279473752350794997963706519659258168442303754619872271691847522548695058231849730695606602451025820538137118537835896792944009885477733125631949519745996612536541045936282857339100335566510947823418940882438284937409246671441930922295686623196336142180931683232574898125018874287122815185759202582524381298362632188854029121933296560937299825617259219637079979260413880970531973811896161558458704544392019142759990253309845389118198239899190128092010281530002472950345598982797784602692913475480468346039823618601388584693268526580203433284727095266074100063225629871405756206830060685965168237188307793779105236786875203007189000103582314125969303529267651586125818479380771828492420919932423400289366620233316030689154723374768833490216489168987811564495780383221486269643830959659413984860063732049662398546223477982732646730460292628149252386481203257646486243097511856024882665014929971265881813783668042080407625383273082808743298029922894413082001700571349245709493140076126065988250550211969454243036411545565898743864923867052187233531176792423771943201512920176456470550166041199605387365660776488791796069699073860344023814130929726610877234034726119268077419017833959340104251640601803587144250505756770852508305356322407070582388116147177836711342092458894655896444306599848609596802092220718199575377361845090496157254326311606912598944900743142674038463060853171270729980)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1990846978672953010244125168649,297427631382311713066652695,3621331742275343385,4107513776126989338,4161768112786183195,243023458670673802325627934,278081128109034773111149602,6130676652238583886292739619367980115129749891207593268305,279293744088197828562326612,263575789034960902129783911,2515798845737099725284760851628,307104351286267047987614893,27009258233307499107505,287757110233206792685851826,3675177014435943714,411419933541785290749637194977818985695580073955394501841911616896,291385510825279600787166607,411419933541785267000235588350646564885701542315795432433007793606,46205084500667852935254603219345144554909195484043662360614380,34830623719179284289010,393321593343441615489689482379607957599457236983826573205431424511]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2859964501322702637314298346292565252973603820763516908606973177816182002578257980283830494626283147850523670037246382768014078477360956949124499710282728932107872760937751089697738389601357991231844199884106375594408637419905458091231577485273426999028259791760073590134317204254084255935861201669331106033324204037730443687339480394015917639148016866769345262910978220147312884573524875282793182105436300430676968796770732525147949974287376607283155461115513307860865920649079180717423592520316692796590782135247353832872685024181499149612201357629413553555049953856484984675445331184163534152904737189513545009781632175341735031456999127843577136554111767742902200482485847633508421620921341627362058903509143090499473771216510172712353424043501442210414705176126423149754494840712093110330464869272139235031131809273307048999320337718614900295996958642978924085955263343394730929644808216748483395031591727426700852437632695634849295788725799769664710276908094154448772325168582034153100500580597488835010955369335943568099897427447159019904635819421389181963656790767625642278506875438536756142008864092462216979566571967820077789355510678342467329330647296928921749823092146986321659587778296931370610471330713545558513330794162456456695348584541244847537221404399697286590032163896432549806368542206272868844448812256754385269486061959578621437381060100128061709494021767911253257439083007253240517425197275775864070218523644131907444680385246110164670246453342862121147164442119592701179970754024837999843343199653545502538430798148582068967160106118627384948425855061275320702772935315455929518933867185223571563627867496115713935392074582395456917242827448035019975592099258661172517868293117405483630295297086534943413109180025516737587614177865335164568103621094256146956413612307198157413114640904774650763651330695431422153312542173101935749593390969211250033119023817539847618037613787778552927742034339510664486684531126594679693206023373541990993755105070871860228121054218908076894149897310216981104203986609828228265778726321738546361444227232263144748621572177269529194072556817433139047565093224143955652241758506265107262943537648326986240959240462379833381539043084776954567166067622491086656915446596955407849079763229258385673837841858292728741897536602253054851279972440110970860449040301996598880279171528066951781308750920061397361211370284971384176526015561126969406261730512336278683140720238908431863713286651856994316748383593693105117031904887933510555752614798536367312210590590694120289477832282249129913944424690919966979234485512844187170176139525206794380934369474097237870539121540278174484725732936913575864622494245483339088660051326754148952288820609106452012740391446140359641674386895657361606920279153720650007045604593352623677245199510154085168483772501813645652779469189272191640309419310943569661)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [168832402589928009646043156220056639186,282920816586851719831688915,291385510681199616144643828,285338963446048150155859881,287755044017583587957381037,253903645058649688845785007,33945288098829449795505,6130610760802551028886604013295652166815788864956852410290,3242717085965129651,87700670045468938637614188265394679712408743942079,2377133843677988552642852755392,3945599703754151874,87700491579610341599847303138111127659493906946047]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 171579840986053616553523341614292793614524422613343514508151821689575982583342609334201935312141022963728199744164417893433967453434351864426715864960814865892002789797853359257338428416939387072914902425342111682040409667090193353240233335828899753920212593818244015275605325543563283056196598266397753802555365195445500490161240846188271894693180456258129096451293049920270647996445802702387797837973456053621466093793306850951159851111964776395354170229089344849536734389497207751718048999404050547191118281017506050867270734299598805318985971381764528737255564262548791330104925385649599899563385147513453777391712486058570421401416382431567345552519017609478115042653950894143713261808291982032606253094829113113969444588007758749071430358682618271605844546075477130032915713795468586282531293102687175934825757486761578522268008771683450333676963580619968680304690928724394606015125467756911935069471616794080835470075903300681287229878442686277693645752554952575968824650762774313640419502295350607511928122449614665310002281173822623337588598152892528556638123838552765633054281780919439909511392127138762296313084170435557874476327934738636683918678587482838061360555678650718716265119087936212153717722679581565625946006812854700288403085512472332685326540774173139995211985108607619628397109007129436437189888463443096224496309250890515668055053859997297410476193402300527122423155182162809647055702654889631225026444161007992555631645380370679227764952834614820352708015932072065565649509138224591658593484332154292334990970177895384902279628504093218643093342780451882701975099229789660780643919858888238663306440932646589175753895624442118059771518341757020138987722909946794422681570737112815113945269896829499582675145399383190614516917321778656915762933594499833231867036653126020248359706491036316551755085549757751248694597455076152038815482131143817513839859515779714523569835192746627554644020208396964168054397270217523980961973362150736477345219691038940289884999372729361729697876489238680134375842735423203395006679714189047597274948697834691900725228348895181403190167728613940239110954299727463233315297174782757628903754471257238546465792666165469360051534356499874579025644245155083206381720820259457001006050232404337998998640799161075332476112398846366237160748858094531692172747602667122743030626900489937722514638563545636400669751594918021543496176925449546463674672439107513632863498378099492751948505940736804929298243762214289639027216028484178497827043738799528334519734350216231930063000045227757913662073622407914840579165230293617276148764532611912160779414490135195613793096222548539200620635562783849522868947333699108512428086606255105580166362881308214491216562835047092830859902705747343660310669971307092749951588618525313442934751577667068692775378517019333306255492190610542140967247890241435081900896)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10393339756166507626213175134146480137954367488,288968250058424836534245513,224885883414904452635072661,1921482437640811386457202825381,263576675289445355636463787,3134749449144080556,3134635095102953646,142908886502515665081860253098630355169,4305958068727191778,24517968976695649692041945582989596914493781737102104657368802056086624640,411420737256069581319635747750996778453809136944555781714365094372,5370513966643844774573031468274667670024381788620714154487,126831997072557505825137419061579518947484498403687038193687505248831350811312808829360639]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 224384961450575266827525907581133503424298499299507213512049491621463292506801341247779554301304112924632318183485419732536553379717109861931700258655100255198708084561442298958582169864911289699137342625207800096836716411560457027749323307049056742295332267922905623514285926208763918936738103907981203382584731406905032259152868069217092087717296886125291043684912467407565497919407892472665867158046979549451398996264954178420199704805614017074610685824499105203124297873695654506135363084743637492935850120994629837834461945865889106403121452155933497074310940703435298252995577633952794322920718876821223997607618648397732764052015734278690978345905998398259814058012384387452996886174722814727061261087763828903647829370397834717485888282547969155159268196199813883860669867091869923849664775245098743863946474912565725298078157479285109897244617318836341015206836110267878786289981743947065831308665702004927392026869063611673369443016257899267586378922250065695311758679585168771290244242141129348582735740257173409980931374800882999618843307081969365173070741295126561390954952103852857111648183379542718016596231436774828084777428165199767530642372116266040167063411537066334582871891045442640566499049719979954881657671146975323391188992072075517380584315165520504494597670406224231167870090893269965290491932353692734096146950230677175452447208017606206086738050053983021925612743178693656257870644583953628390755912597793371695985868249459079359377897769818039926123280953796687153022251153528557381381661734672960855600602948435866396756400630205186822195199960583706817480881670646082740832704734822980040101869011463873215468271469623744727135960759585567819356959714060053974442219870188967292718104373303190500648502546449035620673688592933701724717770698367056218247567912991300305182980254399964935306563987460515626794704246069158612876823413891925250014089095342689229127091960607575651520860665674768122763169671422755813570966959649389840470436749918654892059540972167162247082710484680519858610159394879808103608633839373860675662883989375968009145453156467775386477330266527157046412571168396807464861854633762892793044261792615655909528793741187320586057034148854808133227302184407517260907812207779378130921660848715057420909910961061747970673214208468714916970156091339205291148795882389073086448710528327104305287775237099774813551081913875715223722147982801308142309965020019887159379591119760234365088996969132002412166181798980220387320756748770887059010474495590333255249551911863488151970531228735175272608801313730978131414077381006555790299009724940804356863286621232334307553341795986573759908221733665350684789721995754685020886999442547063753422721060203476744867506308079219677364723130740555256969016323459088697618854794819387111352109254027658580699873780380648589367451604258219369425538420764389811324257340367572959754704926345849862882804)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [34831632655246777522739,27451890065297295874623,50221963669796006108348791659916497179576461019045231160269378,295012731672674567399283267,2208736512631478539320622848581,2188925834745685122616025848396,27156489921150046181965,287752387290181791840049744,4107652310297123410,459616263871060,230932283400428473622534741,10527149662567801974635512506896743064285387352,18986494601885870437777281764366940,2456363214527740652510875195998,3675280368529676895,4269858877999487585,36158879360048925153892,20284846164661863298907017096534630,27156489905753926900329,307102432626687626469382764,389273556884077,2347359200368495925452584491636,28042366043830084115062,10571669473234886187224707946761021841025964672,217632033277264906562968193,2208697826857875101175316847235,19554610084614287291744715950430853,281708053502165408314825356,4305817305199483534,4305931681520753295,2515798845737081809859210386064,23762252987163816467091,298637738027883797481986709,290176585582253295453608600,259950487784048082832562846,33502602289648111393440,2367210976122400219995077614242,4179430624623499939,2515780708159267553864612911783,284127970924342401594268331,28189976023019903982254,2522031335569569247489861346908842594484319103837146111139752021703116649579515370954635090379565423886965130282805140185,1018635866524459788368162965078112957222518632782543921032142181174511045683249624892006013674,1822468997524223522771563748078,2738384292685716207,301049833526073604098923248,2515783121436420671368143805171,220049737342541574431021815,20122349138054995108805994819066625,263573280511976074260323078,36602664203718583655177,261158970863647591313939210,8344709844800474173983456905499965501163850805189835778545929282487272192873093485996065545853724,754365772514811150593796642317085567300981442722700065,278078619405901543845829410,268409573888055763624762148,366990306157865011549718932946185151616854560789650870975966092075,9947264941229965492562501450065413800418482990,2515798844556219858803940432688,267200796110834046675524405,218839924601848183105755968,1822437562058478414887004117851,44597876701262650234163891650027948795787833871977985853856667,43794211435895208996106411068236238286460516626574240207575982,13539589563919468760414091207363665212846312611407446958839704228312846190491323833343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1394429678033426880809537815388380646639917597961471544340008679332484817073335303608100579634627510701909792136557632368103624657301394583876593941092456776834309191905596300696741103192308220551927201209564480560125390676692572075684081844523292793121442479624518811388656988824578350251144269343187938549641496295241466047540728077379247317959804071044106392152751176314366093209689498723730444317123819640641981993178348448580381065946593191134802466173213291253623668719566905284226704872617107689940078726479038260113993824348351906865443102939706488290035416931404457329255896402295856571032621257829682123568637307783932989656677556991213987599686707722541762825408176587133487121801416382361778763550331438421759652842233148718805125801696088610079465947129096720825479854376906775507207983314453787583921121393256903797257575847005464649011770704060180295165929505422633506984914134598867997878407567634270480128203462482772445195429511868647493718630664657684741650091067213804538775992014416951939559460133054198030485337974463058163645670887690215061733850973179812271037572745240408462702616088408559484628058308728948522551486318943454624528137810706295307923883991126785190159571162794546274791771378947284505802464085426844044747707444940078937320366996409826216720453589423597745895852977295880750712889519451805752937096782687252608043486813789986402891013655679933915501106826153831797399193352887618582009750411033617763004733088305122556565485861948519520191253984219517053159169457425744690553982556274450580465951672360676749713405876176473033393792402590175796858897137600209765437676929323032482279161590013716821514002909726293123970644131036952559209825833365974178572790894210014243336775570867116701131306016699657490805673302397104159623924673617533316151758623081053028114817775028904278911096391646427840241434537851966052563855571934210148602227285546598717933988640146275736991401224311544556823193881911868545491903246097579833702646092286962191014016997522109374364657250809402475053140080835402867108723717198451307731429555144072598607737073476590736918807449465555989264702381295165772692243455820783068585469357308018320538314307136139445532493384044127054076488183552070457604325073043808835644184664709622657622545598042410752799859293285333691867586500253112272346067031011061133881902485961906039110826673017810404472581609784486649350043694761358909295249118072722062933449805198738605367491890538575567473674189631480585792753601751255156319643180308975311654235141839862987612657607767656249623571273667293633428561566017720159888521140840234885459025597408875569032720613317412235155066736687656524138366183367265833036480307774910974708262038816337092513042862792125915296774215156355822682470865983646844773693702264144167169894743736058475163480655899692375201113098341145860249775428782680275782290566272049768944268743641569150433483174420040043022621720553051300323521113712887808297853332482903306357567150457519657077731444046908156566495166459980609882423955168973)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5345973075670087874443587560686575796700794505484674243602,32174472690159777062022,263574018651965995669625991,268405146651496674939477183,3909597307630918958,223677990558754206030470511,3098716248709700976,37339615137735317298547,25533104354268745145716,3370352095574133519222190472565941470767547192043052452835414430686585,34535655962383877479807,263576232585586576919436672,516831403187593,34683968366757331246474,1852870659391416735633710929511519076543913873475085837461802609346266217384222199,564483486777389914927155617306711012729967608615860972360687413168935967502653061996491065238495530032639]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 17104310177094431922210071622973412298303921975088496695602214392985311442886952911298559700424947751556953169595565572424692854001213710939241361595868309499076214932424997105507699999553968819939115614426339652479451779135653320124809586248255843721122908844310451186235217372580012601200005128664551688921091808149538833616772780208396673187189992363376255628989216483042808765742645168665708383277680843402042762384600297370996592124841110117638069950817305921016001509425732494501587605730753903170112599292668264381922349752000062247345422411547229817639827525699422389138019668287792549471179807352625917564903109735730124307188987515463941242688109781534560613370966875661117482960380847222925591123914688996389642724292570734279417121884556294431014274687995361162053952327039349644627879207658162617578690988902292029084455991720373544133353526649871230791264223998663518241397163443207552106209846467589198560639344483216777770098864766694405913369468699550186566319177619662275239542380508646979031086629588797656663066265523416921397058465093549496988356735260515315133669102434526193020947129476349476729789578857954774542502841295786735216198267297315755105497196234656334708346103754123712230091926729712106688292024273224042152043486483138975812550846724677561227705837904314949901430633273798552267769328668845107335793613754445712647373642016316390248111907193299708871171599859597392430248315160645120461541692204854343506001659472660037468571324080115667687989312323747663234571327022327627178547729609911906333297560872764548226531897622871202764935805382413668222264285222033672926028303515387445004050288382115298388505900211712365108523880080882034391756425683212355078930799758791120379546874874429776699880703031160890168168709332918480221044636273967994777784863251140646449720192263699179373405474335419549704628017644881364263155507159206489982702074243432323942691767095400879414788905119190114853919117028420056607937006307819742813257807568210169282277377584948187107577005606471768340651959964297929203357920758719978110204421466639343647778600142015485575953572916353922746430403932396602168318428271865702555924135428295567446479303957038796278060226622741851536041081926318939804246741178686103287489595751097740908120007880356860467072250111238897513786975083647795238610680040841990715578059189855401020879100812975587030485637846069103223043090348053154193829627795013745310209779264716638585913594301774810613847710354179173480041750026551899100517123575072173106151481429689327646797166744161057821732431015852665437209608430943294652286299424125440068745425692855870518424957255806655164711805659160588298792921589444391544076541800987608540066633670397872533548738920831104455320529674128556067698325213908885255335632208761505204978657667643927022593486533553419701413251790365409235263163901)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2268154010838824976415243574828,2495986968077035636252448136749,2810450701072113207,3098850406845029952,4305962475362524830,34831632620064821354271,411419933541746385576051457232501616479883287204257729026955386765,286549365167327066289610641,27156652061732012531606,2900663421442432919,15178657138997239416599852118045176581064554238036847169543068255057480412499551166463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 116373236815371847343770493224593796974480291615038401908043689760356473121870611331790542411796588170885869586823801790896980111035439771192161446666936844801218828626361869516489431313608327613728981496664619184538627617427024591059764404753649489683420627908139341845473767850152919310176945665409297390915757866755655295544115470354651841623640270461517229038233901601029319929176533350940311817705702185360161897844548695646452817204299828988002601138404700816295150940396829582727803889592347776137570242649046944924195295214818881084705606682708387277233940628983308271898260674277450172784585445330953052332044213181400352376614493612913630810361404194762794291530180802334822524314978551686512323613781162658728784123198033287903463121998791239987592657920811766942923755990841735114876158498696612389889411297060534079637740730895688249953077223382279277283866232077905772222639742433008761436840122168431333859491657058032048984393019917965029430066467787659190538845369948222066587170220882146315052184323751491681799541176612920218685565431484660531541243409343071213515992446965095169533925980065769357561324624907791315486523177833704981117507968698410841695899931053194594995352354850263605089153376502322531202023608604691377266049918415361453755453811920866173021856779844287159440810846089649808495795966337645564718990177120305358653110729927407049374966462236076212097887067436872332915128849122012105091541569033310057085355978819223254508029929882303687180663198370481882997958153567193256793948602092972365426372977915888298446408920632585975048206931212803534352938114982147623236660997766801406358068375070661263164782587850813283803906991298218994012985574778595262953005422053499636180063197493416401597110546462197321313763914635045867737123509286625880110650269367981925460188538386734008686954295779429264597972523564367578049489373746563235235557881505860360947122978159118306829319802107782143118768547328096497148518668925155308491967235166361174305370483884717408239050035730494299374736938377110896177496785059106430839415790064842154238977755392529259034972757320450850169685513959139238617933871393696769987839480559779849528949325413941067019375015580405904926998777051500657256663790287950285402949125216719568432889205811809741754787837462300835343967814040849293072519283238264708362994597394148297118440334408156883646504386477450836653949920186478990022083432375421452610059414127550688896575465782136318176314174687908849465388534162564010809504686759585821323694550892374312236580811925808071366750055089508778430308810392159592964768616975621680945680159014810003973683011160268613430432225769172566414312244100865708564295806556056317443805235336197244651986897659326690443171057977496980540846610064380514703484307628117439401581102435488996952887275761204719250559011406049)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [17688103451628678707624222522613769,2159192315872641443798023217164,263574018651965995665399929,50222159856169113076445540813803023284058801642885746845786279,89891717967185378823922651673668876145298781479139,168832402510680498858572699962968809704,27609924366941895620551878210068014511899443929322080111082856934158344547,5787253969766324098919212032739812866675215157288202117499,371671708213628,1867720997707660418247755033837114598984936129810484018318783502006958225657405909,15010795658879194615782365001851356,27451890065295953699293,20284846164661567700626481847050718,15300370396937007917627906390828008563241929143753158214102455381014940762519980712429,228514136342818538633634289,709454555987773249716999450874720416414822720187638271]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1467189624864642352710211052043984875201961611147848859869640905788549506507567797780069442072277680720951488966424291573591332082620192800522178424280165964911298392699379738525650086048011048584232707436891776180172493944475140130141962355514983530469749538968189216857555879858540902331701921263232495801749827947661467327214019565455551330496190318641227805272978783958202190748837525420089865912822699188319122597852095583885224641439306362078198594407677558259304899868342768721359756429700383881006316120644150209839232407041070354999293224911426760029337271282063390378962567908782739400347482471360311222367476686210598928771452091219734895012093889810126111615338601607966597086370592847553465206250621227378457778088957807908491034059535153845743489477207322123754134649637566739128885664483484086655597644658769287806305402266259811383827447669600683403864958626507058482127002628781451783591338871128132587526472660483610500139641477147501399261605480936829224424561994030795434276943338404970468666602228715056385000820579162872839379646103406137632285777367576915045165387127139647493359054519803241061446918018177602534895912362601560635530801765606552972990914670586437517933984676811646793562627062893242035374986401900331473746598423025652443303878880521013816337246963419322946811965912792982567952003243919774352073024447410120695568704423095074307623188960100413480147513516228460203839179373371157543096283466915275453110753517809686794919329932421856639812144995777359659316881523868820091264472884856912837901933142738163090786634104604743969669779900958340540503396960273731812235856411352274066762744675655723601011064194250909015403305551657192101092617194782601944728816371226658027753228660223634286256151489793680245126134351502236792649383314026187859249068976161876342184020671426885672683103197858311125061881384179213743031973973906476252823843573780590115913123730664442442624844830925360835131663704515048367073993091434130693851033364309156383268776357464203215809242993634463968780490161212400411001090113802525349689837327500929591136905903448998384326119961736465865879451932810243381838764726273839432244578318860704591308687713265014780007726363170911885918783775678025348086046300674018317581477582470591161010449755859754353992149901322503045740772171318850856215077107478154910674358293597148006032749049940276616226387308806713520593691970279075926254578015125820821003837093475202038081250919279310927044781917502697705568385461580776127878987848295673633676331421080447042879029593544006091821466714435167778148349225529044835880136637097591333116569489891486926535456599446815770019592531462321680815861425488911529464005175951211434202694300311073866384639461532915567488373177167279553640635991020413194082001090866499697593110587356236513530693673720585281339583008501362880428011592)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3370352095574133444384172255990393915500110726764885077578818651923046,10661041266653468857713653642456649350043214662,10527149662568045393266154301289038647412040524,706465055236139202012164133463221872848587894501057359,2198811231504886363643049648978,298637738027883803656823712,3370381716263569148996344551190582977646616712524489572492295577248729,15178857252154654565380530224966352466474906845863656703320530351253888496353571218407,286548331897400156629607403,754361752939119357415429547668009683929486415722030068,86602447307834731935092710928232594568871620027389,286545377896079679804515327]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1277860465073174091578386395808967698015159087552308307044111353689461748394326159953597622395933773410250842109415789664995398914817359434051171780269313454091295198815850465144917448412480254459698118933217905042378790381794351771642470467732090701525795862414628327599445450868498360136176667193430924718521734808781620524306887146630361556223268064664286476507273838232717990029975329542898243043604428839736899646849849671910162334559530269947569821140391046050815433672015254367001441484947723449807134481173580183439209479041169051020867108635425047724363259747129762137958165011019330935227336272623345025947737729918904985157508252812361155935847329344253924841141092217418197375347740486767261807608214503138862305092515755040110513479852554604690252779502710595165652429389252299111791814616007908916228557069486889191713134464993502245283966135680640825672283531182656776173456783998740985604894728403545475170686489269565659786343969062827777031008021637638652580400377037183279431420476718590205519158267711955234342915030399179019846737289328854901400298069709449217511672199137959849155682264587967160426959467798593280585918958939414539462677479144049875013425407144389544175017255606196713354007917780815680185032760129931876494204512475624732113933802949573297645736564597646933203455754722299558820458118217687547485141094376793999834310858234018249635522843370645975877735077779795158368541179837461773454259568412927849941107121028297113886143892074889203983287480758883361329392098649924747749024851410823392197368589448206382487024971544803942972318205005112894369743248339115590807351599935632976701762688013124544618531670373589951684577715444963496126458435828412167273271843870070168172600317053086494435449910937645680780500366210043119145056216776115367398945698501392088481637292890786312479071853226391523439483895767899516410969844225101549655073654468530462042719157314870289374418073593324337254233212052270280650183915953475447807946250231571775899698289975176864384393993391802904509918517589814534421284092472953166185088986885491420702487263755348524576741742621346070302627328702712703757228279590014180808111903993419373589592184446151427575235579890637128809388454067857115840582285085228279643695914527092893545061814336580996267803009282776372625938396742458330543680531405250411908882250378136968851068030382868069201089734558948265905104237649866509771930466239222931446104311522483411061674650847331308399894530818291911128573831162222536549196257949005568110606546531966804596219935721451367617082318266694522735192443412467119605245966927400553212431649865837934249340673736253619950827173594375621887607023345965738516045686165299896534382328332018867436179049274179647303520209528906545676252209250740264764550335998002988623069611375979907326678269)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [268409574158311323685594147,754365772113223511118748241486073455442183249158382629,50222159856159978691212222670564250253854324874012897267393644,411419933541764336469911974047594453238841124950446653018414490856,228514284349239839987967236,2515784337298990773616043697442,15178857252154654592347059111507795691062171127498627093951361403944409802800376816958,9367342120893645041014569114466341244491146577,3370352095574010844740172234063059796278836859613837436939215997478279,226182488224818455196640804799893710818407832583946026846446142924979104884173,15178849845080329683700710241732866170302321426038310205066817164050450483127081739754,9947319389731986240921784263982093564321146353,38182532478783079446401427415139075884458678840172093643295766352524468344085803402522214178868912781486958814717,2515785546224612203460452886015]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 256211565648041600342787433253818708660226324053999439386163747127484988291846055251496974588473466593229638237065065062381828726116256888068323828825327259459728174412286578070406550605507161873232545550857155542186420061379476017866541966917596684944613081834951574542315143355070556658476856346121250318553287630550959923015919558343812558396414307444935615913139175516177987339897894858331242392908113954020972943075838999138408415673142704890788252167586050799170497621913282813609183647470219548665206282437151745572022590640619492698089728864268105508505612787783940407782627834955318327426777411468232797871487622654448056113829057640244033811794248670295867302189365211067727947906117821037140126782090998346537264317604723650334872136301427854577401807620192488165546632357875308660780157364952980016728210249994821083067726629180171907884771667737758875039094400951969164797952174547392070262548183830317359554634682113842268795166698156125728842302949033780152250915997808877184623459641731283042407183489214265255282631232776036203257968263565310599383896159143370595456548473417571979908513240117192607487380880409381565295461268900139791689642968292533524773299904415631219295752688709791116986311414956326869890415561518633595989721777958152554813460619981585849036837361606966210618512797324053706971892296564310225524403820057492364167088074214300189609021191812365004477788266595189257681697882653861504761066088215982332733644608898082987290638325984076947333444984650304512664927250324521282632785326210771291513894989080882309421356494552229137142791887609170332061064502870669220255449806224965257277408458348254867781864376738850621543237728085184902120867886736060390513826982333628574050065627004125401496604678151777745597617358492850217031133248710296187662417288682606392090441387386467358008528223346144999190407441136927436368554368046044870651743200650231808769610840181275958450407392691748099141456311124961630461649780179163591344082672956434803503707662894393086059571295752329278240298891697581671191160808426878982259627030107151779988818291493187224960615812756987309103704155650109236927351989625149437280892114148392029828485583410441951981960112983582586246246430297977548054437214563766695098262799746220325434615067072463763575196090718032518102212285759467009759798384560603581113408386624049306372761407726167318642472636635784714866211958671679733177432630646107440556864305973147776391422004596255529160810482413477913766117778100454006694912646649832474938432596539447578186116136700300123119660787658517643162021980140124083161860319060519545507878825703012348247735075698279230759836969811685157075955746388822069394666030128726511152182165114968495226134944357964986837385629082573051245902565325311910323749237798427533348805686657651121615302320325885)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [50222159856161074817440220847752903017478862086277639216801600,50222159856170574578082871716721226968891517925905402778331069,26566122046599964272637,414717371046182762978842161582202350696315594418477058889884608510,2456371678041585756612058654719]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 178834947767647798302291619427096770786947723483101520393020109413477638262779821325786471068670205467339177130790866726759259930605981019187142123660621762210113278342683475599960170075090265535813312742884135752840121286151906538875550384691098981899384272681150892714665214138856428533842590710308691468050959862947641649817103748245590270213285350475694229883460219441989734456725039886839932426399584704158198973160620459681017738279222343863566597470187402275047364641171947734261672489452902246263674692312592058278751781955851760053710574128736913574052237353968875479140714105242129089347395123015521548336937684875603890647626217406780676433887153157723499958034193376958921289640648969495013240541366198106341531407692599117360914812503777396303839170428601890703965464365668823281024748569974323882136741931358357472133542438071820730170977308190823692121567888111897122953082370561157044234239983583515664388760225895037927291592328627713127090993752555745916192549297921261998097716591596820420921720886807702048395361253221082448782070588214317457680510502660070218016058549914173021879933001230259696405141913379610601528723645636557304440342032524580740294276668242160300593551943278192567278660712707826886187873552338555439341253896019573285022145053277341076835998492910200326222916719742076423773532101340896512677912443998810384619023267406486224213449207787611267433629789709694434979926474814743542142790966990718262978869457074216539287671955322691890736504663818904579778553381183819917368191341982415787528270598853687447379820999778613823139499812202287455166561631253579167042681193526038141622220603199197080963567126311654880412912430317221626487787800527018332360957374021190256948427743110680327888703082118580526367954785973049134239499972172614020849175924679415148497325845396047829376754576265387148285117802513662847746037849111236244976294280239281037542907707862281559527688781178208075477999427682021689143568893064709781978384926597528892705382882444567046343666610834209746139431811436142236790633631235681770323548153704140581718061689438354493781148511534512599574083471419914277774801371590895613691116814814706784330757269988704230272767318384531640249125303307810504961852010088224001098761684020006685241688636551885344781276864242909267635533818901529718136002175178066754557937657053409803680825843713219549342138184012581639563047222910833291436627589782932458790708568246682559451343219998076500926969385449469164631942335186778845002079491035408311120484883460674755132984290938828563131643493153241200770535774621298844578217644707953050901368960360240403964276326861615797574415980730599365814345554582935628188045485660570863116584159488566711517548055947834624853668104167870556910811619368066254916128)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [91353219163455829454758823116058888534724960922086]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 487 s12 10240 (Replay.Compact.unpack 487 10240 129293003463290098915621809711052445788544040671508658654007902615690362471687976791463714741337686430143143330238635386047734172124320720408240946159759623407047579461579508667068365816641623969351514178130707463807530119274839167749086789838665420353383544421139733817883558349462715425221943524103808380590792106778117557679530050749587712625318023504154362953573459863756101966625535345661178451576178151322591112466941501320103649726579669572473422354914973475087053577433582537397309709331161628384158036860552264368925048958048439954042599327388982220562093992646776446632274528090458405124796180660634239079808111004386430738590381222152056612444998407195900532800854549771400295723967851330360233511879583730117706889207333815472791660713503731848338337762602442563293189949106309373636610787454773353611251512443726507772091453416889108436403267828693682289812923410314075991792120518178202958251930203921252255652533383346536449242389040025131563125485060448344859059551972962771988350429590742956409108848009794354132034933346993405109652800680524254895512883135590483370942626839444737960140143976127968217528272153201098846285657829399661949185974622918069461753057888134429814009451680765504581953546116332570593505175667461263712470628635470226549234781448308864132977997394023109221166053402233442615344005018349724032709150179408719162300852223741163341126212452723896233551876280144788025126582144328199405443168292896082453732066945107033073187584643340402415228583234774751498036704660156233557082650854578496388737710034312715549573880110792164260703651855917712064238798184938119260910148489914715098945419382843792412028327402728805216072037922238002181847911416118978368709614640339521520967461823481511117340197251802964210657985684486747117510934858678914506451070123490823436504316437995563681661651200622331341689854058638982402328084407749232325451131033138724396468255886380754791792156630580005037124221475828670749512743087683785766497355563994641496308853413025755512640377636455457989039775017855178608089249080291373328500298451932580604074517816640278920520585205088662384011138640512575948906877154521538981694819708884862412792055076245332608682792707285590208662081724082814516735755514339428483329604078594388103392202582032441915563978575476817002205350220112217071928699461562783026455946885499636609920599348183989003068885744703406305597657274695371699188275552325947545160830150459323071947253705088153316767444133167789237786196469828367647446863523160790575699498983300388107131459409947164004493623586226152592362707106581343120421158764715155924855003941285597567449186232733874711285298030545655552463602536634655276036282252054876313513840340868235004316031854832207422740769697246168230765128802918728240494409490543626782121251298995685860896387903224262175947835930869199500112911570061626043271312855285967956405551400375883592715826255730241241748631779042092342196770093208603886064307911660439554034215514666144117584634215953050454089544066705866737302113941259558336705166711049)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert333555.Roots f) : Sat f 1809251394334711058050617846802903529389900860958325735969158256422257950720 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10726
  rw [show get s13 10726 = 1809251394334711058050617846802903529389900860958325735969158256422257950720 by decide +kernel] at h
  exact h
end Packed333555
open Q7.Orbit333555
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed333555.last (assign z) (Cert333555.linkRoots (h.model cut))
  have bit0 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 46 = true := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 125 = false := by
    have eq : assign z 125 = true ↔ Seen z 60 1 := cell (x:=60) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 45 = true := by
    have eq : assign z 45 = true ↔ Seen z 44 0 := cell (x:=44) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 37 = false := by
    have eq : assign z 37 = true ↔ Seen z 36 0 := cell (x:=36) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 47 = true := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 43 = false := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 44 = true := by
    have eq : assign z 44 = true ↔ Seen z 43 0 := cell (x:=43) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 35 = true := by
    have eq : assign z 35 = true ↔ Seen z 34 0 := cell (x:=34) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 105 = false := by
    have eq : assign z 105 = true ↔ Seen z 40 1 := cell (x:=40) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (1809251394334711058050617846802903529389900860958325735969158256422257950720 : Nat).testBit i → i=26 ∨ i=60 ∨ i=71 ∨ i=74 ∨ i=84 ∨ i=86 ∨ i=89 ∨ i=91 ∨ i=93 ∨ i=95 ∨ i=210 ∨ i=250 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1809251394334711058050617846802903529389900860958325735969158256422257950720 : Nat) < 2^k := lt_of_lt_of_le (show (1809251394334711058050617846802903529389900860958325735969158256422257950720 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1809251394334711058050617846802903529389900860958325735969158256422257950720 : Nat).testBit i.val → i.val=26 ∨ i.val=60 ∨ i.val=71 ∨ i.val=74 ∨ i.val=84 ∨ i.val=86 ∨ i.val=89 ∨ i.val=91 ∨ i.val=93 ∨ i.val=95 ∨ i.val=210 ∨ i.val=250 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
