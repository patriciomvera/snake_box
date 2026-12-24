import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,52349276164,37316956165,39464439814,43759407111,52349341704,39464570889,43759538186,52349472779,43759800332,52349734925,52350259214,234555518615963271040208911,81369497767952,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,85768081215513,156136825393178,332089291673627,367273663762460,367275274375197,437644018552862,367277421858847,437646166036512,437650461003809,94565248110626,446439574835236,340886995439653,376074588753958,446443332931623,446447627898920,13153767465,38390894634,38390763563,43222798380,47517765677,56107700270,37853892655,43222732848,47517700145,56107634738,43222601779,47517569076,56107503669,47518355510,56108290103,56108814392,251482546378114711792390201,50583172649018,59379265671227,59379802542140,332092513292349,340888606314558,340889143185471,393665701318720,464034445496385,72575552884802,354085430530115,354085430399044,424454711644229,494823455821894,354084893528135,94567933251656,367281180872777,376077273894986,393669459939403,376077810765900,393669996810317,499223113076814,389274098110543,389274097979472,424459007135825,389273561108562,424459007070291,437658516033620,446454609055829,446455145926742,499232777801816,178142092628057,178141555626074,459651433271387,459651433140316,459650896269405,31946543198,3664450022650534889795930886239,66311589984,67385331809,65774129250,65772556387,67385397348,66311000165,66310475878,66309427303,67384217704,67383169129,60940718186,56645750891,302267762492004626020765804,257312834621549,547622564827246,538822176313455,538822175264880,538817880297585,261711418069106,261707123101811,547623101763700,547623100190837,560817241297014,560817239724151,543220758712440,543216463745145,270504289996922,560818314645628,552017926656125,552017925607550,552013630640255,68459204736,68458418305,68457369730,66847805571,66846756996,60404306053,307104351286267064900128902,36012296340163349581963,4594067489201885330,304682367035748586935980180,3134740651977314453,308312391427939388411023511,4125695326173925528,2297877872327683874247232753933,11240838845796850802619838821171034601615724815,3909592921395826960,2010652806095694520773513449746,250271259267068881972171031,1263281024837111669567496627244352815796518,92085308783713569326370378239781160272182924579116,18824354184226865558904415108501811,147561184547156191804870330266111185209,2278020050173109356807255789885,2278020049434987392280277848390,1921489691638559018391263383880,3134731851052323145,268409573888073368427499850,22138561069971382669646,278079799997522262062469455,2436561009897564944799674995024,3567180783869989202,32765182902053750247764,32764840560311006433622,3711401529357341016,3909566521305338210,33503142772189789655397,352179358850479120751272745791986013730165128241731378386402906517,186375092315346552837102026803859787204279315301367265235341127403268631073264,147559723827417764040358570555208831479,1094480364321539775096450318828099103494649,18012661586725888598427432333021694,3405066606553731583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7513244739436576455195755587604854191278437449449677706032836374866040732365586190873319718695223819993579060185078569175510187440209985267531088791760499206897800307611593080942741177534244569636999549818205706304882869285185631900826581755728798534478942922770365816227009838084591501188668038811171498467129237923229496249920128261796577296204534850905121262766400551896660038330039978603463996143945762064432271456938641145964648517833802615157891086167258064960112091012217902319436524503895125105567012188051692784299368317044561171555432399059927030030402207744524139276214327519823246965146467025395426732992544345921684242119084006882230092194270339737584274029717940444030877103894573958624151995265573614780110347681985738166029806354947857108647654432156271980344720879350045118788417815137806354562080362190939114725226594551387144239124596103404028726673721122406872574231926425318390230469591971915631465497630132391526156890315441015214538762823901927069069652881194886221229790039805255456612606355726594760508005309379338956204961773066239244098390760461426241059416350975523327902209769965640910496275041279185325935185200783265302792299087799219089757311018000632229550654114217041075476236723269199912805544005585224684707070978779148242192977549181772218995368057190181909308413806452664594496069059678595225765525622812388824572675016016143708766157297630596828093938441467676387302476609321448845254429585731028284624240144091863356085074478146271032982518650235030303993983999061181980616510968451056578551860839968968971679010163188191838797122014599544780810263489942743921432580732178037273558968435396319822394441169713619637817355013309716942655620457697266801514660335819306929325791786622521775502093496105971720952751847707533284694076086829126106557614662325383205723369167997571516122718744239003719521700317106924036047966815113769899494355257239323764983057844198563972708060181415522184863818926856117678631009788386822721156427166000326498583143794339678150533535444430888741200191470228356848925595590937626948756641814331800646373037706334206848191288913497812464780275020695707375460477338501198736969892367934620290133368907329868971047654373471127958813205409617171731028203344518296299938206151798806308436331883036868586479269899656241168893735581445159708686831681260292324876096819158224340881985404849113579494586942994594912065730224190305768269248309826318481880964124196238471058415464084845017159969586607964880880346304254478786673777543659539920542484895065781209841168417210559737849419693008945562824165838831855450579384104123334010499265264757517407427424907507101047413652401092660951496844055874643398116111781075777590289068224480060002994733428569130503983647817610813765920768580024865815052510451924230164062578257098078927803164852741287497787711588423180530992120893612740774029688620087697725406845783816943648874121627600079171194427366369006180021747083263253186900246049974401590718220316610465880273503279306485656535370925334311397782377376115235641586888566438531537775858327982824350899315308265980655047065457983891900116533930208123748151151319096107803161679279761176234758008649292090948012809049448773900423284845974864921573991384058973457828756990388327298551083746716961386922425767589815288422018722000907325128014793720360074859305508038039825047313302753476973923126882197624496066493658114743874821940148663078448929733259010556530570948237958830505347763526657649681444085131239877505076695042)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32764840560311006859833,133603560097844210827203408060070629946,336487338185340,336487338119805,442040454386302,371676005307007,442044749484672,442049044451969,169332575736450,345284505080451,380468877169284,380468876972677,380473172202118,450846211347079,349683088462472,349683088331401,384871755649674,455240499827339,455244794794636,120960507810445,129757137703566,402469848453775,411265941475984,398071264023185,411266478346898,411265404080787,142953424917141,424462765691542,424462765560471,424462765298328,424462228689561,424462227903130,424461154685595,424461154161308,481643276636829,481643813507742,481642739241631,213330760077984,494840100852385,494840100721314,494840100459171,494839563850404,494839563588261,494839562015398,494838489846439,494838488273576,226526510551721,508035851195050,516831944217259,503637266764460,516832481088173,508035312226990,516831406297775,547623101829808,547623100256945,547622564958898,547622564434611,547622563386036,547619343209141,547619342160566,547615047193271,279305752908472,279301456892601,560818313728698,560817239986875,560815093551804,560815092503229,560810797535934,280504588657459513487659715,3927347805632828135,4215613364008096488,2756535064461054697,4107522581884736237,46606254990478198872464048011545266681659726535106603785327405,494838486012722,299841498074500688627110723,14604880047576503616343981614207823,46606132384856291778416763647539945037405615539323693444305837,115391498267793681999096532113058276681447647702702670740044943666411428162470843882574835,1990799824957727439565435311094,46606868033626590919023621011227637369426952141759074327041023]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 38050490151429707507401959165818912863132949811033673257761512401534681728660823913797560232861232035003000089933208223388091084308014184124643779023736744738943515890735460673658862756024238593374734254234713532935254649179526307046752844751870011338644041641795622866822640980485388891677945734979277079881440757014270414800019907618429751973949376679370378049384331941109613545960500459413206714830895878554742038400926706280736597249435245842196617655779312276186839203085590234436520087956289802713846528768367480970232198176824495988349763914878365369083333447923177043542626452979582496778154554122643549024142211646612383965565078344181092263811654695913264526304445468436784092236609143884539137362861178637387081064920506227081016206803422120982574388997944379234403088487346059607481516364964470997929003945777906012814185990089046800866455238481717831633292983188936732083832819742543862197565930300221317035724468878308278986662302333092966967188446912098391024750326093313725461234193558819414389412538525347614472841443793299672652416195459675592680385367525164349619746859857902009389098563869798379808506696369206319135834171746900371466983150132363428890669759223241633989586158593695350376894317877877800379767147907380913106660120608591474365727034603164998199667496974523397561726517415530255841174372692146866060579587811704625076454455861988717619193651615244610838787287109507745306293347984410046204131124726196108732410735376734144643394428620542064680367947049128157156725836344319955003518003105429903083269632073849579988898804216126559985639343770833247494391823632303465686401181533275668719482320061211742223524695141776162644133299652721404863253429692632358916204627929973601482366702199950117753552170949479288654439471141823015229501775125658118710468758817209866955941575961536670421115525525222751121529956280807120425642276234043160146860222531346850753846580817477563392103282198592703631392657888266739888185962742984787161661885493434203265375155289436918258690543226266401566981607733873651282644819431259316883458557065896377863421795251538164708685357541692390256708279524021535148085221599072339301963352602121237784122521660693291568607359291541305464646035998711710929619091629260333636953745789304127770149555324364618183437704396277171741179331085011275081304660011086092361442146645306007496556950302052593718548929817963360246428402107832889463037341686659788544306041072861608335246589521972139211146409353006749849396075884880801751592035955504857445836379628625582497146382308266964438186486051508833030264175393049106178997803236700914049412249826151631469900221607988164509113834844666872828462398050900236712623062861907004257848955538363223133882066375614357892520010260923603499065704547329312291279951181341309796931176302586385412131739539741789857437329189664777188320629008575835063215660331094275501056914914499761263018145338160330311636907040876124424692158982161362206391416934132789165298415084966510164667133584918012424558034792667560603982941329813899498295122830061992965306521278579031052607221761705094041637885001340349359535791141035146706336721119504658777416875176927174141)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3397348247758662983552833880443770090793328294219775531832850793829577,33945288079029109560526,262365240388335740371309805,16065570112924601074119610737071345,1990846978672953010248420922616,16065471057167210535187836534756602,133603479136565641563333352679988237565,20284766926826317993020278772700419,27830968984480627771158609356015794054737297497915441809105381484951180752,227991297920865302701920015658894754357279286905244209247917970711865082189304,264782501767781238547912187,3891439957040666109,16309028360062847708605020310345214,133603560325634850347678006606276335103]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 382508537442517561073887017798460569810222377618705618496650654865185322969080768083928431977551527317142937849606609925745722129179871132261473614022651590230821109295020183537921049726531561592421993403930394672276530736966379848185576899133510979232433081772145389509963068610793214051911234274546241773032734247900279867951997988626836869701040609369330137184656089810883473910537039023722785367187023635799832225236317586201716300233399353738981580297109359151752835232343894498803705037751544872490128540539892472845898508264465818590182856925181210611455337977982873855880780236348835057947793927269763909626470902667011718953056394540686918158264386831364688824146304206781335527051191759288731060672564180156659309895027300937745228019339041984968006431955639913563848002253259214261720314832937559945936070289129368996088495882055049008249389137011081892563355409473765267163231036106136716341931239707601935033308443438599253903614884733345987007810443047033536271023149812310797868915931289852161091686096054290376955175581828932862054533114518221446713344878560091468551115059956622298515472179258454806266299344545233057419123503385657663093837693336841308678726247137558601289001573788223173580597102689071061536891112041263540044723402631055167824265530094917662818657879972874159219457213870608649087648898465811702174601493364084722607017720822630494600141315182925487847173004898961696386251246190010360703657612126138844908312237494743732286205838347825392312529550010070994196854431421441870704142993039016329582882952609556622155532347333449479458607639091867037804536888988212702925025587256595193294457518576035258650668643184586653401476405785705711473172315687803362275100891229836520880629677065810932757319467607731047179356113760370732275112836437209060205271598088555862766629625346469543850789376760594973047937351035165919456297964544044215039634806561232431140562297284294549060857920276160921120454863370482677537041081535500685483934451833231121526411175925174434280575139137091866529420224404371568240112775477614434746643692682246702926308923980462169047474550222588828795070079461808651163097738856312977744081789320736217683291736295559594133997363850223270901523234891822041294919829871210272486654376076949352675359456285091605600593044039872182649259731038711942965555539467080290727058008144981002144678672468821502727439171875649226340755940732499420844859171082920011550356649373123145035930339474822785580065797046161270021885884084183373528586586848606456798742695175937351163016653371086889396423361114802306638369033291070088598239240648620878045487214226045045727661550628504398222683833686709916547563359448482398587440810929816223911974008166762018298038246009794568538265226559651954063361233777690599059171010419260801386543479802231766008678930944509554630510479811744017439789522488573)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [240604428007252440766453301,262365092814383150694897206,220050180064399343460521527,243023459391258540141942338,299841792627792145412167241,4215499006208742986,279291530280524099342800460,278081128109034773111150160,3891319008613602897,414715362275227414984476792046358653661294957199933914314781431421,389274093885054,287757110233206792685852292,279294629477876795813893766,29221642419917019879055,19311052767209473328652704207312531,227304030166014491901695636,285334240503047358164375190,285332469507516696850994840,168832402589928009646043156220056639163,282920816586851719831688892,3981527358856107709,2756535039495378623,19229784464999962900390357737150146,268409574302424328311346884,2456305176494957219296534304483,1026785503796081868196557984971276107766461867661397921641170518654570911102001256088835397434,125340027318846792098728673592315622604384184283760089253521580170975055761479791234979839]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 125173889854483742620423395290689795484983229574271075362145754392660398276924448145119418386710579524890261193925535551978165656492305631975136783860168868118272029840984663943831288390400222102013943124327434987352245316577755398157500399852163973005813655275532597011880425346532523195406395508306131097742096367538802049097485719459621136107732872025580023340627897402851509108707811763558801236561210520536220616266994979884156082289570674701098692063423481388944624378752756464039549271576348191480891088538054138963500538058851014925860121168170115393735284848493501850344076892700767691511319219367318059027589235459323620901596813026279362977499921685728562768303766950302293740340597878346179073387221721313376441818736259254524392186829557347502533725733181237739296350564979537801167931524398537757219486240158265830581506470799199933673843412229776225782343445186330853249425388816413265863914468535208426164941949847365533822486472369253898981764630780225669290146849934988032922053676804915088617861542882177478788897276449551293834558315769768383793377159472812859988129196819041730819503723841981350428899384736427675709435849763011767073519967900591104581852637954809361924016940177108595912394096640954506405514050602403930794516120429597427327232497739415949053684210279022265529331187969735835823348977009031016441734313844124254103673139556561911543696191383052596636507543627149461079080095935849791185188112051796389675915385732641575984027084017538276813312687648136830692407044265840792099499093616921718484800591469019880469769445864744126104125961926579778762686407791621842821917751506767889513479299126482918610552722715711076508659411784796902274821840463485048442228198100897422606101717378600738335995113820386682651454876214206394327094369676176117294914947651518970011041508557694490594488411052398637383963612843267505903098709946570828131991002512699032624917350906233623590425912288982702889516042301003967226429878436991990552042512758276311292565348249888260344067918327257249052459591475701849040974425719902386586890898799275596898573920713299231126206795782681440620059868184252031472216438520185477997812086463120435395480752324009086805042442176401852262091345585652989187094733130076057534315775556715725867136034591761368314803705515707181956424995156707328951769469556882058816647284113274961332372580681825728790491762802995531369793658363582735632950997339719142159893586838760055581985469458884907649121072005342759791743043808561362419386881818615177668565212857614817167080580342891706272026626581694867303338762135585664791794918505099300346282241345940343858264774832407064319865028237919829607792776399179319558492525323918188389925600395888842309428787914987389368427937096856316964129377881314154292128940522467167249330712534259297598420790975835361933911854242399792155076381315388827671167943029261520827060710814922361159349)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [287755044017583592253134876,3567180783869990945,4197796880008288294,33945288098829449795729,287754010999988032285677860,50624433509310077671644854913257624788877867961070579685988645,192242082001681370691639593,32322389015265096997164,32322352784155791038766,33945954695347583818032,3134749449144080691,2738379903229204804,285332469507516666517264714,34831632655246777522512,285336159324725594442406231,295005499630151183516178779,2738313923941538141,14929438212898631056038243930380638,538809287186783,2188925848914982596132277197152,3397348241533886991443683181337019692397709272724320129147196960348589,14389633196015290322826342256951847043365617392461576672705198047049483043557243558334,4269929263654902224,3397348241533323033084644534237143820691717958944748433150233394747897,2188929472002876426125754767867,27831076853888588362265906688059114752722644584945943512896430982000417279]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21060321344161620013820457735964570590409861500516053494219441295613338133248017955560137711682713858452472068675772970769512560325478436852545213780474208968815255588024453730911313746601753930228903152160264135880232181604750220867457350862195235436991891747703631518831738736825861780488824240779198265026612847704817487673646811067476221301940313463572288300880169013328290349539919749954931330476719470162805891101224645625192905108428643922479083354858058730689731315214790645653549722901077240439033658940242189462490649885324074509773044393091692323114581133794403587969611997311306108857249898426628199722968959590046561610154020101030884389410989487528078810353326413073351262394988307789427292600668009202070868331930286671738937352023497498473231653205570558198098898231176927016627534217317791297377674002449605675386003824328430735407028607000703979239353955539023581795870647386616398987959775944738822258209616519364720941023422424871308391545600620559819605543302366369576075470596039108687214622082840754506086902154091136050018446798255748850776861813015283755685392805018937755885105800206506316757012634290609409073002000795621771642368202203822700680454598497722369463133261997437537536520880300940633937572172987607762191344948438273927381835927605196866496733256463077251890160151932705958281814044614411009107784799370392949102124675385204682165739396539982204229631882019626089059576612622173084435621334681398105382012684310136034935847324257890000642808171860016332740039956302760951492241806423519142407496154625424162917238022079786890007619595006453787873177158933459156732286900649714073197183764044251883879692529561601964673712634591221059635485239976369869524888663485420318413747370611263762007982168144049929688476205290530877941757747581968511294530089561244238896799614640179677029838009258429846072130482196862759044146808157816154866869066269512090326092813880115343740625363797249373830401536164564360299806538141479440667002332279579384675510008587652287607658495560681909348680791978132353300966178230199571624523289877500061349364833757071093442331686685724642064047125697142475579094892894430090817049188403467102361262863983836998915764881695126405176244135706608168988210255582390724418547450592927808015115422923400173523142234607317371390978797227926758296743758754743796119990041709131929540202014874520032368879579498259610272530939802683497126100997345590758516725780306239060065012008445185007857924787647734556198196874224795456862803076479229924333258160479211933458259337816853975771463815777847940272968498772485992136884361630447046480835651526216322964068653506846828176277141026048557259366681394476585865635735293251724937353224888777959103232546996141044704381827641042518559864285558684106170783993224481236134600664068556211556204521516840933647536733186453293718027251090066115393883760921757259001228826365)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [414715361515277265338150156737050098394175398086793481437074889238,32912973080210688547354,2297883916956799961808261880348,3134749459882678813,27747218134252147841567,2357267556681169238771887348257,2307760835146946680451397524002,4179465809532459555,268405146561409287078222372,1802651075087559421630697937445,2010655223947171602853091482150,3314770286252169767,34830839898560078682667,2436561009897564944801017174572,27156489905753926900274,389273556884020,4215875073278974524,20041229429757218027209524607949377,28042366043830084115011,211587108959169585750612549,10571669473234886187224707946761021841025964623,3422869873059273296,18093642691681694300356544089627220,2515798844556382074161560820309,28042438110221288938071,4305931681520753240,229721734051125155718732380,20122527449784473389884112100432483,4017692509274577510,3729204811164490350,547619338984047,1802651074939949440238096685682,37044377151800345303668,547606454082165,3981659315820960374,2774351526717921911,302264220266723133394590337,4215822296720841349,3981522943361751692,28189976023019903982222,4070477426737039633501965916851,10616287281897003490830862457796712927404038848,50624433647001069927863880643063180235446139793134372550056776,227304768179892630508411722,147559074849732778441180765206455491412,91353710308029582461249153762221055345384342854499,1361291652648161886005803393381984288086887,257527913147671453343914856,1822468997524223522771563748204,20609424134604553209427075639450477,3981650502548069230,414715361123000314705182253973041291004431970137843390195776297848,3891444335757663098,36749247256583064951676,20122527447362489679977937248754558,3603101823917005704,168829724757203947643147476322967952266,3397348239524920238864196666317891808124916070651364649027710520892362,31879288745186678152140,2109672296007189264188886981627,15300296292710901865456105945061097311555278898205200919520910788368713650918415637503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8391405776317636569080881422898418097893518617956043501724971798889666327300757193252579924477807248706519454552124077428971108113551081628448685941187167576489549440481180539303819399244627462065497374870712104791777688353299281264011818403643033982104143381997980148041781268812919356818403371790230629954734103280055637036128958968634596102941648161036109136805636910136994038332089933568448053096078196543477190605745633894359394067454846574735539933916484935119806635791652789606746798422072224427564826363019568678704133268515013488171673702686182503431283945891718082281994956440543456286157865440489254266309192660797449586346035203966953598202338464913182950162674227802836950727318459087078484144150778735448920840210674396196957962667738760901121414785717809417597909376229224459425357257286990662167392583302579190584843760219645234783140453205098645668626374643819018188899184828263536455514173142530646354361360968744074475804941237753183500892294400134089387380647653510157465836224474761725598925469398190417155779887688900022286935089509200274194464384079999592681829283890542722620201635723206899583310702902713598662683530697573997904598354932747368090346826148681945910352754974070545641796252662367867983341473162832898742391867150672467263265729633185549195105567565420026034250747165057853319553021342293407217995712042699253077269436725863071722857510457347301186286762534600681936215756382398555787141663885537899448351965917145380089815556973087083437531150111394617924918916320438517052920647576961964270512740843124355547100939285451796290840501930405363458227558918789588154179058015104272916160323687551311663064368236643105779178241432270837962437421969885224931953029287774593103294011033698058100726033634371978370665776496242692230089293533396516207822322911187887022894450692100011996338868010433100183818001780633506240432777532467423725997548182084264926080272702015646672210379310249063568300989996594581627087162067141049121354741446630874587926150813564822078828031448260286436396006073046728290054195559453252369957914692006082089422317435612025039699578969979166273880186572819177364321537611338359541558072428903454851520673246860471486775300402713619012233461919324665146488154650416984945145474156063599555344679437278190417951845044890468300546153851640444462313500825048860975930597055815870143816855934980042922453682329865378351564991401043608111119667118218697144107193184555280775984777090513257206323404970073651672373244431294257889502956503434427675587289320252651965506319155049860411141992072153757292231392287855044878283959132345224784103843847804663816684914262674948133555285992349866652517647821054314491696090904659437885398069801848915861194666215916063166997406027285855312690712902083719729525542324031219336051510089299718915443380461630645219022902797853879672525644798599591244083189421734075734718447158944964937649034166108015714646708140048446772254758318295112830373027293371420314736736854322950044658029543818616941706327835625400399954839550161528979203136155738931269687097540096837579808859485)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2515783121436420671368143805481,4053725672127569047,36454099355808201743524,11240860633174309342916611816442288854380453053,6179740418616819009081184880933719804653100081894874913983,36602664203718583655618,4143764702682913988,3891319008612031685,1372183347170033054450369211709582658444496,268409573888055746176457937,2515798844556219858803940433107,3397348244948262578472058403166321986442071712552054835262295607319876,3397348245550913313080163099978835956470382885683820723561850932534641,227992181371370800588849774035848770786705941185715892153094272244117700058623]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5848824305924636571370034515432284696919288935387248792921099517198866653166598655931039744943547498358316824722889355075841816939685071391730674588229851042994799303947209407205298013515837415969443575953114396582080646332282546911060891270498136650314810246735819844002571134000121735357520595080985135361049017147192919550412136325095889423316401186963842870473399517083755045178891069021673216203184998136907590720011308906141796874825773931616713813049051467141627577170566931063208686576917216571576668305516248587834796197623751260348391874010837819030723310386933335408578630778032486161677895715333877288143527589218612865981999639722718913575440019401666154794222518014926599211759268098781340780724032832931423148508937720375121848192904142676957372799795154967873461497381197451349385074560580726969995291676272145834388839437619053129945650637147177683511464541141148185053880406443598831819972110508110047107578572067124278325956254470936385420558932667307551303508124243442541264377169948362019561183571234321559269206931910478938103666902447028354073964724635754477373313290011836256743333215803625641261791434599946551103947092230763124579758716339888352091686979484295984715697261371347331071524009417081513762793957857963348006204254882750946520544558626189221473162146005115568982565688687818424929683504024332191471864254712228372877055238448342086027837224010993962499830111769124048601622203640449238054531337109584395037360981414936339448803102298792335445713852969069765839081062084502840744201636204805322659270877797997441816844044650098418201797671349937302017519661362854931954292984973020602065495197466519676270196966356786346560219052988138239025225291390305544005348799805834002266562112520363369473319466396712600965874184920608372041207793660005440805214587127336538385673643387707305421789543344815452088043745372945772713233069852155857012651719290387388514060077105695825278722465659691691746269610034259542991804194191556131663518572456967744015562689945621555292279717385798305827123062363813690636505419403338377070317804372476654959233590162861243855410813499096764202301099793701024231561931580548575823931448472293606406924605337746071069239022757957457124052579671788227411192463446868717704042878078857918035845427319754601504680292757084005193551662094691266797433362937749006472707558704997396646615476414427493341404256540755359924156015590982684724827846376778553902055142389175500028177322770826168663439339004168082259512810652431262454860590231836993968152970122103386146567801708446665347212317178432344581619246076451359978182833737978224040738968905767963466948737044632013698888678570347474475468440862620242518074798087061675369270815708316229080853182918851379506543677168471153038810215059145447074355168702198827703611703517116101261925169781706799668650062205680047615185983156371698762562256159901693)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [269618795414118706327690801,32174472690159777062546,34241048568332430876461,304682219461795997259571059,27156652061732012531589,354084889501575,2337461724830902914598339747733,50624433829609488977857086063138519750794057857239775072460775,3134749443775242216,168832402510680499891626603595908685803,414715361932187892201279501073862136703338405808245547071414444016,18093731835455256963556909282729975,371671708213240,11330150738883246688442508313495094749322485754,228512513029425819469127679]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 807352125127683207131190394906078609528654000255894640163803554098309080057037304099470460358997459455019839134015138229854673986829396129349231744318652408563061644139641199804546191177418940177897560468574361201206618187572349171935347695854252783783931747940513303981981814088225733700575665108099102106145679192757562555016906196849311654465556556486603851001376496800276827054907879064063592212865109413379484328296675855584861013149618026539948991813653105703899756244489686253737110779104127865563306298222209124196289713510030989290193660212777287532963420144751709987328301975451490246130616011300358811542300285126581458510255159851428850615778316304262339233571891581314009874562066738315852987456737447733290396532414674197080280851410758631443592510401424994603132853514198457015053983555274701499083002463877192610034615493239676979831907391214976292856603324121551085295381929049080389628478268275196155250472222830957212066550268920469311472063563205176043941567556640863176538095973233170145196098573393847107023096992835355787082000715845649111469988972984275791483194119450249169826859696861047504799753340995716675173582578198187220732682314595782678319751629634999843111845143540547470506282744979957907509345566114562202893613834044560186132400385195891422026645151930943614196545945368487666870570946015492732185370456775337271487959127808400637175828569234433538412158990418312273576074800077392472627545899023478480002000096889545284116095001830408911450420096977730126254187962784367739446630912996354874957990142908635271792187553192701205781604361199783634356996635183496261552524486163170473721153508586888583651292278929750680478839968247288392374760901879091608337562847387053973268724043450330680746415065548273593447747467496093122077541584893291067925420894837150321290536378110475517835738522932605452692683058682390670647774584221363970218383051827411460455885557627470282333296786593456956995321175729396641134269238465972571875991130684682173658069257979086899062587975944040491641786680968937983106871922436338559597726101483595526034934848203243424130454458582111976140864353221407334485334417049923466246583640450102982707810628893229969369085199346729323964968702588936589640593631948771789704144850117779242976003912790935569142605384863324768899352460123953343779312915817825009546414949184099127069968557775919520800274241856213469426743783490861776972840160753979054490548197142309970372757272861819184540126215174077933720951465992907065003560755062975684356706555970865331079050001073056775573104122459358514833461551105833264125408387666474836284880298210092660280350756975192347079770451832966377385053319793841134750500310969402717037600144868029002654289829946428041497777666602770033523224763302253928747993262737654665688932274732354474334866637472007128216021832989606130916775936305264768056486107445465835461547958713246635446792956)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2738313931995258967,389273557082200,268409574158311306237288541,304684284974780691619422311,2515798844556382067564491055211,2515784337298990773616043696258,2476167837747353270632356094083,3909592908510929028,26566122046599964270727,6179740457712835263224965870167617067212631787860061298827,28042113804866210341009,494823451598994,494838486016149,6179764410998960810994126895835632314626558581263502647503,3765167636948853015,3397348248563971269740196475990764705696256731585658313824228713669026,3397348248564093872385755485586440693178348323927772206082202828251592,3397348248563971269748234734996084671746376998165597870432336342655437,2542197774264771211829067706248256816722795457589218405258670162699408002666471460184444612726611174633944780180172808683,227992181573572046298100380526633939374987318540294213480870015684069265482239]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 66262665060122015343631842924138875774925685087042708787580579216953063368948962421938031567759597032011380076067294759182856697854499180475229101657791120176699030861692721602362821569474814719183802142915077419816281755228272290326379201595791300401728007159683994946877489405567298465925772925036506836023259113787980338187935499454485477819392531892230210495913500673504191352271974158250528934231084267254920105012791800769743662813842746809831361705076884770178603135349432019869560186782076957502416243863646184324604703566939364758539340075099511662967226328640633637963510428959272655975048158435327936882186681285149139014390372914477135661241705937554527333365612677647663249025487454332971380014719413314424453877334701299792166781273145619716343414725793948157362333493916420735122167556143171401771856279869435815505498251564133349543883530305803676786803324513578345025729008397652843553520927368559445200263936787871868779541545020936736984567457463981652816816597045642654996204377954062429209774470442967917950997327483472603642171770310699909514751678554193967014919824469305723556612340875721210193952611814952235386079826124765284291117605362083210732293601307543221256582506462198791814129487743357904641023668121180441838603933760164154451177861031048247744119179612448221120557064701121336080446610438663646525833625415400973403206610724092711578170810046000978758112306504226004005008658276516844717190802495284409316002358193642119616916118296552487954756335709640354985955116195335518914896744777784333258001307264878335296107854037894953344609865530519409758426690435733855139556562098698685956866516756363263496545070229766673211687160585401530977758332738524269909826827127055719659988232710651216591112040140765040467071542711921221203267070740693365146229364024839852170557909959208749753303523280515315692585543869126778502943811349160238288776567143885046387974518990714617300042990332448045237126894786624046375535829243866823964561656197969968140514262736291959811396151212198313757267958606481884502055575993132362333897847755415164760246039258679789976049182706817030657179277248908720685807378756160139585278667511260376542592134901101152708826048642282620944489987978742236328038338817312630456209503072720726174100837805796073973790831099875554110204261455326346557826917347337178202578285830454542783218419914056452837490021160415203421644352772005403651382820774463135902720309762057556397054098864844245947966068389689256845445342457890346512985877026022955110632034588430718109231339335088017489510682939116303584798032904389728906959900158281698456550805947591795247479755722044422585841153313324275833659508369344247621326922152902014936256182129924775765595343267667156866901778060254362887105843377692180512509822681859724912283149360056238333357051959664176159891187314944265973455895001503451660943116377829905220658737312293514968968847825149)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [50624433883487381462651489416987810187671652306100814286135832,76006604978775751138998901927371277439032984150681,4197792503169229502,50624433883486285336423491239799157424047115093836072336728813,34830569675983755191030,281709086321648764703548280,27831076852237057002533243201161322288205525258950068041307546666901676970,27831076852236052273936722870571560822160973081844340658039217142377456594,564481299860404957636462701143623376723761946310847189064381868635702666348191103618642307743326499742712,69453621955007495539102002939798315818159599772049005511923636964607044655020320020450270916660405244,18094078448993374447485743130878975]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2113912124833047005808401503355137243477026528482661619555443101688752178021737861742102419425560551752941426055707287512999579426098211578191338492839680208508124948345237303691008484576767297359082615547951141432326407112917110552978190450753245146291979831048240253289443839583666873317557686892023103912674086143149954829125736457074634964599583164052245103580507612709300949500543160793569717754573932110205645187174555404645160171070735824909644613082609555226727306586484387474309771797139784541647534284343225085290350851801421452613200948051597804902286640270051808649383789556651052959275736372742472434184950297725921434809088675092500629319206549958958307555877058115954691993037769959191096543601215903896351263269681286826181127700407783274889734489922911765303790037717060371886112118122321102754653779981673572525940435997406336285476505968737898460381825808840802434809080962671053524583361890850212806159955576603529426752859982379882789871105868756572783755666983878431182167018725976681182972351116218667981306757549658433465847658406401014861799527304820336069116291988877704096383908281196941171826045904676587586879441591826787182031817781783353522408772447168289212691169075842580368972937225987737115132689257459701174827488971085242390958191243608266936594365300447061228177464739342549846095677501409757602331846437959456243752357956425534000475955643579985590599717491011646042878899453117992715240760244046043050283234373965973669080759157161039374805699655117638399708082705149400883439746431665936534277544439395925308576410671432807959260773584262097775978337735874311533743674992820021058934579832076068393014222914154780760784411197204469503268489311518812685394494493529967942964207836765668464493513868594350014803678729358774027664239878578448397489442596122915454315243505769344625969586421860495882895523860915744739797096428466863059305735545673182517872408166195785756738723752421124287423052415749252108363288603662667071881425256973714310438145898176983262804863711627238110919517743678891938855178291318901584335139077988029012576226420141284930115048274896593756698894990564681886131984598530994913710776355765034555848852694091624914192983212738783583205196580125320835756906245283632897434339049584640273875207150948974852209874711728076918841528348273674464754494036507519055125679715339385646941666888200160321294159431033984587384125231671141752584094732863474951234094439360567091858664894658322118959348262149834328814173863807740665199394027687480897837560708316055419983792306343496665314940791118422674285993459554454032413939784840128901094541777154436686222309536199586456193997824503952210910766400278975073059365026476869994175022356881865832243293177167199782060684456187144219786229518294241949100454168043149959086244397)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [50624433883487746838060822142717361108879831376855728269272362,310074091119916,428829401294137,50624433739816291220031902746317128804379001276411208352605500,25680894525835591787861,227992181371321431434147452203119825350366347637456771563270655179081074550157,227305653713693356862678415,3891549906053932433,15300370416839987922195575367199521002419888460112854104631087928452440221505880532376,450837618238873,1867711949793865182765389552174062807518935124052064522543244342490559582380696999,345284501972395,262365240388335743592539565,15300296292711343658092265708304520697154006828110847239080708185734166085669581956592,4215613372061033969,15178849856841347318723811952820753532142310712462040181434920129281742730895076009471]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 136090070952243730849042858802755676895606589817123391286637057259486115156876830147724774165545489148155995927698229039945097395645484278208552207260968023028059884363934365915198776632844130961505732451381652883350913314838954608321094919605742938721619960105404139584450429012494092975997934364326247097327916516289366216227450999082276742911936135706691669625830523333322906412491677383195420347759645381190156833867163251770263565811783874570914939607380135377545141618078178947981704864462614577268346517497873019751921580853979391500397908366582308697861679458485676080155732654497052900853131132141331484849699404075739296357526761236790127609613978298293267631027875638632089002685616526754735256603690371792229878141002709316722210296284611050132351172797112214851114898871574336753518198045453441165039270293941338974276404073541553819219837725078315760510171313220631169743175117634381473614646734846298280378929209922596962345389169736280907041134317912837211339445194823246269021533346491542958081654464933288253482743166834377109600033259742999826328474400390072079136523664084731426759770489570188888709188705389633951442628942370084334419247400393971897144990085055985299261526203739607471865690719163047210787502229698434295610921076546430218445288455538811505389022268482799295247983506122496180845525366425055508900630944085299201152697797884880484277506937299203578935426175656696609075786665439263948175387609305053903933786751546191733475913575064389027708722246951863776644474143712958058111608504300017753924886114964525473374477789165652904614073648193834765631820739665051256097224935623629370791362485689403963430456524927071330294023223230052713341553053591911838213922114178089334512215675968208828913299770313985867630757909652923749954141012139974798341442492563713812593971059717728637763896152154232518424462289590865304850465046010315554090616383397269260264961685043206945946858879757864950749174524257059506711879877518202193693302989046053934937404190760279186251866366176942766227065335503714580288264862215280221714771469717463853677406809257524132395958820009208209124225522191658960551694786992783097223415494638750655171509468813369826070141251908223633802458089054555476534365686751070358127188378201679149054687668889597926520330423080511826006179462374092275170073803773470672239834187705911119521099747069594964427492395160799209410627001616759678532471791436515575130875487544696322568566866563181447638112012969297913081629073862928555363002364495519999709207610692510031513862782087219296483791181572113606308175687788044851416542941213875343934333242231208055653274651040129911066773762545629157277395915413282564377015730181213963566667327667376013358351211334045532069291827720044404886773866102410698167487571035317185991712364715589694564150465372104090299814905843502632466460130829263547040117)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4449976485819393647,229721881805248148834559600,6179740446752911131404268678441471662496372952713355273842,4197726515022276217,297430878387738195448276608,754362847503854123931053953081052346416077775932696195,16146452131893523445282882697111174,262365092760309164274361991,282919045699420643714737800,4053441998934910603,36602664199313020954255,35421856381624240055957,4486062427914544791,36601799407024127354523,278084523048631431582164640,2828597056546416289,258740529235070469672773286,4486053661887964889,50624433817625542176098195140170163968426498940034868967319379,287750321146750349220456276,414715362373639391403841006227476487472270927502716753917678397273,538822172092250,3397348244948360583354137438961390134838699326810671348555333078296414,27831076774897338398620066036634507922038953111716469566502926113003481002,304677201371010984814749612,6179740459541674878915228070171676948875483528824932476866,2476167837747407313827884541894,50624433754754662644996690996384455579533812331287350023530444,6179740459539712309888594517922223108107985562429976979407,4161697735450765264,2495973662956179328913852704721,1867711951560671810917795745211577912411657681763741386402352926836883596342175730,3397348238319594067130646335492976159690840205309444651122935481477113,6179740456982084444559514411065774650854490278032095029243,1350387993857067079813642372993533271058431]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3367945251892500095501382763175826492969620437204330810599420843805301225697830320247264888451772943984333055145443384515990727295868739580814378523652029543567677635423780267011671913729682756435369712863143453182703634013057708262628731276842881881584171750001880777548185076576521013239667805703343539395192314541853627854425472163309293194366582791260223417120774404846975774743405676649144746106509673107205118360064385098615610114951545235558234977055363945391763955286185966764211539394953792987095380967684666964221728156401416260147659154905808408553075044991520492513253125732414684786674735397096464738931858990743412225586324027533022184839509968927445836180963913008549662895712084282286954886357794301157370925307547853682699054904820749816594400468818040289277114246290991139727436278130620215550692374179070352499026937584829799316995953664652799321470330248203887167003489095806563866972280197649904461592226230710916506242412407594378029349888781871671854493495198239452205800435398810514353854602005585827805138840488588910274876606952304824205476092451698968970585634784898964481730765586081131532704107951853260296735788826057324129322247222575996087226026310301637889292296218627475185595319092075978299846425485378114866707813978463675299990576544590606848289382791514857879115153705499593602371108579116330347253498277524850260905691724683473925574450143069580117114155986836364943365117621282618572067359020472040304908032999571769309773888641198118070353196191438966137009178044865606858047765101813402724018092480957784907443328083926474182532553222284967513392185475191388781163652202335560668584785558038466267527608866385048363833031629330471314463814981034441581759462617129959257468138515255884918334310340080982536207938258600886360482553378548448098654942301733907834711393824810388366747252207930856745860452243476021870973965092627863618642070737234063251622935138928451383391187372987715040240919806746163800319880764204280431763206797477282605287857644266850534699729407684244341032116464124288219609154000730649592060393972505892150204527515270348565316916335747070211304772147353606695476660721463018999307683114945380699489258769796754417234275540760918402156888170334561148057697648277113148366588789993656531812177415250508368440718969161926532099796671177900633493027795423031267226062350879351600172439622424006903204121588051220728541456325547342411343010547040917649419226107154043710165079372032102101621245932339434813111194666436393493453127334456993004781048646874315634295205894468606308286453845773889757053401521420387725209757238170199453970982140031874173953082218473802173672688300903022466573195918759239498652152258563021778662364827391500368926767952332870069724677276349449325347230136263502430491345429491189336025312568012726317786895800783407393131334325428319151049266529022921986251985190191183975518687031219966030983520293677606101532693575581138909263756529757471363312521838882787172676010493)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1361286335411224370082240678651494384642174,354083815762137,33798524794143436548320,50624433638031104476201006110515349902637351720926255558404326,494804931455272,6179740418617175848228945134509934006250062748110734207273,6179740464289592631214029002084198814435905376311757744429,50624433793699662997818135911414881568538625922783684525271429,15201108012019792161162,389238928714123,389239465716108,212791015336635617181346192,212787030605735111827532179,169269687199667024749570454,1693489807386945946,314472674568604,212791900888450741510056351,212791901753141869965191586,212791901753179254165842342,1693525003571767722,459616800745900,3765180832162195887,2504234510223485362,1909724175038491062,3513040826754476473,314481265027515,1837640191110752700,2576124964533643711,2576195334351563202,1873655793453246918,428828327553480,1693555794192443852,193448792590643111628810704,1945788162334140883,4521851548848171478,936810301587335642,1657456611784534494,1513323831522634210,1657522594830428644,551983294261734,3513040829975701993,464018068875755,310097982401004,301285514684909,304684726237298435991972337,290175257038074121436834292,234551385770559457630300664,234551976138436207540775420,232141061573777801779915263]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 369119606900690446675070290652966785949993363059441901589143944309415341076523828369819094312364703573547889444936210917769991068362967599412131131569970932047726325802500384584356510771047944621046641924312098736974266940010797694556620477671859405164919741703530009314538957552544996612040357258622613742271899482641706840281527924989882975515738792764859424106376899990607144405162656179899009888933864902045851455832053502920235857261891922043857212845695050436098713865648732284283962394312923962564053919350892339820155426531189730802448201738458692455262865518923816364511758893599211723117151281936522048355916762649699953850569675746535589545380872464202638119967681654507416211289815610151466420177916264837401660096450041449490968980702893265109838279475231833943979669646341909165528432602461813370927599336895236533778311112665310753726580876838100582585544636832610050285465072593071077461346705834982768717651518953185782983242729067083991037404210217325581276409401178027605463019681354333372870435914947651127560659325935641070624876780844503120969676719844276003827812118179016364812234069277970907107579455382972675195955306809048331021862766270227920903098785943313731302337356969186218146232191524661639762559784894636395278349277337212043907229486972789355637672924455315825327145447695181755470851576764620160669935461221061912810134399955160988389179865427471320499262529598020642374581884186006644475508039269804426236276034340661312250938615194715812126980036010285026974441553612080146047347696711955973507456109215100623116654961147717354618405097799911174449505039832895579780573990875271301552186099935098993737186123757177929663764299584386485441025388975600635223920539890518060899897429898534726221558035316995895655753088754699035175173237813737293944072485466080718834018006369662194657448602698002230044545843797689517221843726093783486270020077621725812846953256254949194117733538487104171541492831648690122807989095338477376269885717492875585158072391654548326223650125284958171543002099143199949577035466780038371587063105268617368476200500640983243219640647371129096852783327547892702070345074087741464209776643346121253090211474962494885880509446177037687171078730932130257536365990747429638102022812077064355149427916356237989050413650583349089843914539424514062944819287217664510848875497602066975543237221121872307839677276265647989627084829592321530245630981172032677082075110489352760961269346367261173364596934035308996835326422147445296651466841025548698734501007882999994304414517085565369166805097658401268492706680371690616590099545049055137684845760167964497615204279386632146163437160189947425028268471427557080070339633377331356282291560231120138192365916421934558578048129961943704542568268083037637802650754130796276784168518654197732181367218491631068278027783720397238645833281378747406886617986311060631343120930735082698786884526341613145126024575922981872027752000556822347778015881271201914876146138259260)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [232122022498262300683446785,307095493498035492972112389,1657518199469648396,1801624588231256595,1657522597514848791,4485778765456878105,1657518199468075549,3476902071592299040,4485708388123290147,936845490254916140,538783247903277,1513323830448892465,1080987069830539829,295008892119479554495130169,295004169176465555212380733,560818309507646,4593807971708774977,560817235765829,193449088351114806923471437,16876549525176013467992515518278225,299846661415266526297893461,234551385770559459240913497,1873721764686867035,3765238010525002334,547584710814303,1873690978362272359,3765202821857880686,1585319851298794098,296878340778612,296886930713206,393664623487610,2432009775920917117,323262324812415,1116958685265603203,176522946140756499462040203,251477527980917765091601045,1837569813775592088,389239465585306,1117011467192707742,16382564418432517253792,1080987069831064228,30844667597647290149552,499222037342900,428829401361078,2540232516083526329,234551976138409819261708988,234547401057649163141196481,166847555159229929357650630,251476642429065256562240202,1657456611784731341,1080978271590296273,424428133296854,499206736521947,106394622720075201128377060,464033367665381,2648182558034701032,3476915264120892140,2900454507522239215,424428133165818,299841938472252530236369662,547622559165183,301276924226305,2468095747544525572,354050798004997,2900511680516270856,547584709765898,547580414798603,1008920676478495503,414715359308268156286114651449406462270487494337090182190497344274,2060096654779262898316081605399,76004597732018187774841964256841655519345108003618,302260233535978069862230822,36897559645603088411433,6179740418616908239286562767032235577630790967772662541099,19776765321399348046639,6179740428848177925939633235644841621066042149655393545009,297429105770671961589623604,754362844069435914194480576285854468341442881090693941,414715359970354120426009119586830474928167530814310391072231861049,28630914228809982749501,36602663920002972035904,232126744882763970105781064,304658162043014597757774669,36601799127714078436176,6179740429578928744605084694746684037719601782842868050769,23907971214810700000087,414715359308259174993044001133437114254945135668760576247213271901,3513003442285357922,1361219864193936702814815881792986973121384,304677641822777437066275692,50624433587146732720069624658876756924370883967075480176012145,50624433587137962996621792888387594286233520275811822337993586,754362844069435914194480576285854172923319521582492535,28778830490159471209337,28631760958320246303647,6179740418616819009081184880933717386063645135086185032610,36602375658840494222243,3397348233296220576240628329915795290455978960319823228927376374999973,6179740448578450029906822631394586862735916960408524499882,252679517428426320080350123,414715359308259174993044001133437033065877136400477398681747467228,68916446356290028996144101,1185834035916926020778909733117656769609311216352384853019593433417937661371034623]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 21574222023825980043977395478443488383219246024738574472551743858515224057560531452540546249482278753306768157225902640394256768455092242384913897620368113352831902181352662200936548868372002646761343393848436302531371504461572726739392889186789832209489043608755122506875381631194383814686930248167124924343512729055746338939170187442462552662896147548412509719143892469596542256435160683749931049283557880056886779530493709221225365875255280729304960607941338720428090776257684955487164554409430164199404298733557808977763194124211148277335694415498859549898182396038603293149298357335158226570483081003782860645404766027027228188661516696373229571139195410667179019808227075666714261383973893832855653810279422480426329308183585696318471037940852433602440741538358171891533386193280518762964673535180719600497629599293751783413429813158828057969600393112425743496676197617181216074548183889952896931786554258008483911987646943349695029860047900878400113508440715042516839414575093621710817586963519942064418053800462394951247558024989870603637342702181312356966534861775752744944195780846519127826945608618130644452612231414417782181171423034999533272608935897294298784857461911051062763938001519453720892095105728127552601743570594173490433601951647359308698811896379045767126377570867623596715959102990675195786212033590888471081539678421675809254170921534171194813674748656891177701116169296888074305256327274590635599535613842173426824848366303712260997301184933280070818177744081326559451031741184067030449700073087895741364109456968822049760078811717852944171235927433571682152965556873761144614462341127660700673121408300334019542241323932429418906216971021122631938097119451523517294354839517630865067348932884860254002497322148603258932159748178554400266418227254221098562989127031350605329002924023152344480942894669889483854628814227964200294518371816776290294474771199195909195693283095952235513862763705503274121157907522471502850792646781993177131656012678166078964434550947566747711059329278238500029624244514704289532375599210310777472790858803052485253220093552210911412366119868730132510468812700072832915350941727775522680242342631793405340402778432906907495919033658389666022709319405073609325448506455168352261156841661760920490161614107208060558171384828598557980014062228888709270945556795526005619573165540328758268798284010266511105967191475337186239889713549712444714537195800071092617059247383037492561639058633499595655266435390241974213177486599159047559187348662530220358419527100227906905855229482658228332794941247431966674629037165401779159846480514207092504728900768143012853439057897428325174331721894562443373673152735656183098333546463988823736246768981635995118305813822110171686159428123194365797374269138785253002350485654257634906119514114028225651237549376144102766473655896117654169805897784135321836788769043711742853018569644734553502978318587208241937526175854071360383441945434206964744569893136432641116671866958679761245100487267663574986506953624697567500982079128678716932497662097345955005162469855233881464400727658228108920914692662638572895463229417336414489713710165662094980908349588741104613876672696399595083127843913519699154307394697348596552921101021604660748357887608934098911890941)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [754362844069435914194480576285854172977364919624084540,50624433509308981367010895147823986880878326569633237106109842,754362844069446806553535494022489694535008663058197909,50624433757757683981757905895490782130633055666330474673810897,6179740427386676288608730317441156789973342826666056953298,50624433757747817998250380173027891122463460063645107412217303,6179740418616819030861250773824464688963611090729558814170,754362845318381094475052885210551955696538348346617307,754362844069435914194480576285854172923319521582591456,50624433509312635299510183993445640588730146210103286144380409,1867711948358140118772445391061932850156357488062741330496733554621585025481518591]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1557497619210701349831319844781706284057343637079374782466061086499786186257515710592990270492622130997226140090925834718835696375567722971716499098758463021256473073225286304372012620397951532113199752160174522768697361301167633992380023600509878289988778318271307933133570802944906289291853267564723217181378518820568120077789135328117858672627701842883935736809825397302428562910065372005104603375574819392111702277209028350897972767315834020723815092454157542724663007273413734218709144442431320126648074947161877293261283961747212514520637795715935603213540456307516688298324190913690882661342165170515670425568912757939849395724949945858451524430118777297130188590293984256598815443519933858957449187195146027350915317536783443392665761897259028452427251696841215839956318625501195763973605208750220924117072238000072603693717554645391748126112082715696890042108128322458959036185879796794965129775506561520739552067628697428593428645931669423353356266101218181187141475338892773291373989910278690178297514073985066163306508209076974382330884716259671894711183232288075219792079108591687901633510917130107353947741934714988043884177424458159538788346424032141962386314187797256929937314167502452607067407324089896706398818951303212188590435614705314176256845378676054066381712539846191577154406621691998705577193346235120988784810479746485595162364865072592202009321176039990186652663288086259454993688298520058482508419613532279077206674211392866452542507333855038620355185667724022070119618209623798795830036973565720940657939012095224136802526946848507870834840974931714586887282437280009355999338036005616816546511940884407829191683767553586342745398274229242830966054887409372851997645173112073182591853378551822415289359242270823356156848651342822200447609853047026591686992723442833189741670072018545156703047369708818056256032826162566313673562408441884143401848361254493965307237879010028185918076335777867506790733008767014672527071344539993992796128931708338663968619398822086523643453045043016023039737419796504062801841384255472740607812626662411555091988163244762253897653658574551291267670550498441955715242870219002751061491499530778840331296041463247467950589396258223666397085562543207022686009794650476751809674219727373441749866825833376611923985238532181631699160541514247667576725607548633315678662688749795812752382272653622980681328037754692666514276075413764345438406379525532247871962693979340401192376592473580248417738427460695232314101185941726727282933784084819331889241566132265287298326204588890800030576024415949347626926173421172702358437915984424723665011626582552987407409967072852440238038621610284966996670961021634824470976802618205438768940381116425436644068259865092437603844693144722370784232530890446244687781060444706183841091986901380998846900300285244572374256130477683784712718893327595670551830942542529568327804221795053660933638676227104381667421116)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [92085308113944813744443429722394308218178652548648]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 41 s15 11776 (Replay.Compact.unpack 41 11776 271575808775265211285811434759171276038213374789264852086461391619968725396483708781906003900369265158177563194836750174593459002269094337349688603752619917246966821718748197830017528842686702101855078319219942978405446567634544)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert333555.Roots f) : Sat f 7238772424397040598302769860543737159345204121652966154318970770093665943552 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 11816
  rw [show get s16 11816 = 7238772424397040598302769860543737159345204121652966154318970770093665943552 by decide +kernel] at h
  exact h
end Packed333555
open Q7.Orbit333555
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have bit1 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 38 = true := by
    have eq : assign z 38 = true ↔ Seen z 37 0 := cell (x:=37) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 120 = false := by
    have eq : assign z 120 = true ↔ Seen z 55 1 := cell (x:=55) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 21 = true := by
    have eq : assign z 21 = true ↔ Seen z 20 0 := cell (x:=20) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 55 = true := by
    have eq : assign z 55 = true ↔ Seen z 54 0 := cell (x:=54) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 43 = true := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 37 = false := by
    have eq : assign z 37 = true ↔ Seen z 36 0 := cell (x:=36) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (7238772424397040598302769860543737159345204121652966154318970770093665943552 : Nat).testBit i → i=30 ∨ i=43 ∨ i=44 ∨ i=59 ∨ i=74 ∨ i=77 ∨ i=84 ∨ i=87 ∨ i=92 ∨ i=111 ∨ i=240 ∨ i=252 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (7238772424397040598302769860543737159345204121652966154318970770093665943552 : Nat) < 2^k := lt_of_lt_of_le (show (7238772424397040598302769860543737159345204121652966154318970770093665943552 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (7238772424397040598302769860543737159345204121652966154318970770093665943552 : Nat).testBit i.val → i.val=30 ∨ i.val=43 ∨ i.val=44 ∨ i.val=59 ∨ i.val=74 ∨ i.val=77 ∨ i.val=84 ∨ i.val=87 ∨ i.val=92 ∨ i.val=111 ∨ i.val=240 ∨ i.val=252 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
