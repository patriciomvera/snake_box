import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit112346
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
def fstPort (b : Bool) : Nat := if b then 0 else 11
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [3,9,10,15,27,43]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,40,45,46,60]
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
    (degree : ∀ p ∈ [0,11,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112346
namespace Q7.Orbit112346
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
    (ports : Ports p a b c d e len = [0,11,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit112346
namespace Cert112346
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
end Cert112346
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
namespace Cert112346
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738238467) (leaf 1275109379)) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 4496384003) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))))))
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 22541666230281) (leaf 40133852274697))))))
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 8247209713667) (.fork (leaf 23640372502531) (leaf 23640506720259))) (.fork (.fork (leaf 23641312026627) (leaf 41234571812867)) (.fork (leaf 78624544874627) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 94017707663491) (.fork (leaf 85221748859011) (leaf 94017841881219))) (.fork (.fork (leaf 94018647187587) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559947)))) (.fork (.fork (leaf 42333143932939) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42334217707533))))))
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 80999653353768227677749252))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 81000834017453136398098436) (.fork (leaf 112710479093899) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 112710479093893)) (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028))))) (.fork (.fork (.fork (leaf 7527046280383705464964) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620))) (.fork (.fork (leaf 7527046286980976582788) (leaf 1171471)) (.fork (leaf 43431850270731) (leaf 43431850270727)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 25840603750407))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))))
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81605370723245044590043146) (.fork (leaf 81605370723245044590043142) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 113809185431691) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 6420178585566483398790)))) (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574581174410))) (.fork (.fork (leaf 7600842271574581174406) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 9346855575561))))) (.fork (.fork (.fork (leaf 18143082831885) (.fork (leaf 26939175854093) (leaf 44531361898509))) (.fork (.fork (leaf 44533509398543) (leaf 44533509398541)) (.fork (leaf 82209907356971112272592904) (leaf 79724190736521)))) (.fork (.fork (leaf 88520417992845) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (.fork (leaf 114909770817679) (leaf 114910844559503)) (.fork (leaf 97316510998665) (leaf 97317584773261))))))
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114909770817677) (.fork (leaf 114910844559501) (leaf 114910844559497))) (.fork (.fork (leaf 114910844690577) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 98416291111043)) (.fork (leaf 85222285795459) (leaf 98416425328771))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116010490421379) (leaf 7748434236364146507923))) (.fork (.fork (leaf 15944596496403) (leaf 29138736029715)) (.fork (leaf 46730922074131) (leaf 86321931657363)))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 17044108140563) (leaf 30238247673875))))))
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100615582834835) (.fork (leaf 118207768879251) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532435) (.fork (leaf 24) (leaf 152))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 10268893333)) (.fork (leaf 10805780631) (leaf 10268893321))))) (.fork (.fork (.fork (leaf 14563877015) (.fork (leaf 10805780629) (leaf 10268876937))) (.fork (.fork (leaf 12416393365) (leaf 14563877013)) (.fork (leaf 10805780617) (leaf 12416458905)))) (.fork (.fork (leaf 14563942553) (.fork (leaf 12416393353) (leaf 14563877001))) (.fork (.fork (leaf 14564139161) (leaf 65288783381669163635474568)) (.fork (leaf 1269787) (leaf 50029725442067))))))
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50029859659795) (.fork (leaf 120407194837147) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947)))) (.fork (.fork (leaf 1286173) (.fork (leaf 33537051025421) (leaf 33537319477261))) (.fork (.fork (leaf 33537050976269) (leaf 51131384569869)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))))) (.fork (.fork (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 103914386186381))) (.fork (.fork (leaf 103914654638221) (leaf 121508719730829)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (.fork (leaf 34636831121423) (leaf 34636696870927)) (.fork (leaf 34636696838159) (leaf 52231030431759))))))
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 105014166282383) (leaf 105014032031887))) (.fork (.fork (leaf 105014031999119) (leaf 122608365592719)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 18144022470681) (.fork (leaf 18144022437905) (leaf 18143888220177))) (.fork (.fork (leaf 53328528744465) (leaf 88521357631641)) (.fork (leaf 88521357598865) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 88521223381137) (leaf 106113677893785))) (.fork (.fork (leaf 123705863938201) (leaf 106113677861009)) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))))))
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))))))
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 30239724199943) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (.fork (leaf 127004935774343) (leaf 6715398561535624495238)) (.fork (leaf 8486322024707362447522) (leaf 8486285992611741450374))))) (.fork (.fork (.fork (leaf 8486322021408760414342) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 26940786663461) (leaf 57727112241189)) (.fork (leaf 57727649128487) (leaf 57728185999399)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 26940786647049) (leaf 57727649128485))) (.fork (.fork (leaf 57728185999397) (leaf 57727112224777)) (.fork (leaf 57728186064937) (leaf 57727649128457))))))
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (leaf 128104984289447) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 101716705222821) (leaf 97318121808009)) (.fork (leaf 128104984289445) (leaf 128105521160357))))) (.fork (.fork (.fork (leaf 128104447385737) (.fork (leaf 128105521225897) (leaf 128104984289417))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 58827831877675)) (.fork (leaf 58826892337163) (leaf 32438747488267))))))
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58827831894059) (.fork (leaf 90067113590792198824411146) (leaf 90068884532267570048622626))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)))) (.fork (.fork (leaf 96218878664843) (.fork (leaf 129204361732267) (leaf 129205167038635))) (.fork (.fork (leaf 129204227498123) (leaf 102816082649227)) (.fork (leaf 129205167055019) (leaf 129205167022219))))) (.fork (.fork (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913991695816810658) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 26941055131685)))) (.fork (.fork (leaf 33538393350187) (.fork (leaf 26941055131661) (leaf 59926672416811))) (.fork (.fork (leaf 33538124898341) (leaf 24741897609229)) (.fork (leaf 59926403964965) (leaf 33538124898317))))))
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 33538393350181))) (.fork (.fork (leaf 26941055082509) (leaf 59926672416805)) (.fork (leaf 33538393350157) (leaf 59927477755949)))) (.fork (.fork (leaf 59926672416781) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 97318390292645) (leaf 103915728511147))))) (.fork (.fork (.fork (leaf 97318390292621) (.fork (leaf 130304007577771) (leaf 103915460059301))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 103915460059277) (leaf 130304812884139)))) (.fork (.fork (.fork (leaf 130303739125901) (leaf 103915728511141)) (.fork (leaf 97318390243469) (leaf 130304007577765))) (.fork (.fork (leaf 103915728511117) (leaf 130304812916909)) (.fork (leaf 130304007577741) (leaf 103915460010125))))))
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 1433647) (leaf 26941189349415))) (.fork (.fork (leaf 34637904994347) (leaf 26941189349391)) (.fork (leaf 61026184060971) (leaf 34637904994343))))) (.fork (.fork (.fork (leaf 26941189316623) (.fork (leaf 61026184060967) (leaf 34637904994319))) (.fork (.fork (leaf 61027123601455) (leaf 61026184060943)) (.fork (leaf 34637770743847) (leaf 25841409253391)))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 34637770743823)) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (leaf 61027123585039))))))
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524510375) (.fork (leaf 105015240155307) (leaf 97318524510351))) (.fork (.fork (leaf 131403519221931) (leaf 105015240155303)) (.fork (leaf 97318524477583) (leaf 131403519221927)))) (.fork (.fork (leaf 105015240155279) (.fork (leaf 131404458762415) (leaf 131403519221903))) (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 131404458745999) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 35737416622121))))))
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 35737416622097))) (.fork (.fork (leaf 62125695688721) (leaf 35737416605737)) (.fork (leaf 62126769446957) (leaf 35737416572945)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929))) (.fork (.fork (leaf 91880723694654925561987088) (leaf 91882494649641645491191848)) (.fork (leaf 91882494582086001678942224) (leaf 91882494649641645491191824))))) (.fork (.fork (.fork (leaf 91882494649641645491159056) (.fork (leaf 91882494649641645356941328) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751783081)))) (.fork (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766697) (leaf 97318390276241))))))
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132503030800529)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))) (.fork (.fork (leaf 8855234388183685070992) (leaf 8855301943827497320592)) (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096))))) (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 30240126951443) (leaf 63225610018867))) (.fork (.fork (leaf 32439150206995) (leaf 63225878454323)) (.fork (leaf 63225475784723) (leaf 32439284424723)))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002451)) (.fork (leaf 63225878437907) (leaf 92484965266054652776169490))) (.fork (.fork (leaf 92487031319406406334308386) (leaf 92487031319406406334308370)) (.fork (leaf 92487031301390908245950482) (leaf 92487031319405306755432466))))))
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 102816485367955) (leaf 133603213615283)) (.fork (leaf 133602810945683) (leaf 102816619585683)))) (.fork (.fork (leaf 133603213631667) (.fork (leaf 6863008549520194945170) (leaf 8929061901273753084066))) (.fork (.fork (leaf 8929043885775664726162) (leaf 8929061900174174208146)) (.fork (leaf 8929061901273685835922) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834789) (.fork (leaf 64325524299827) (leaf 64324987412517))) (.fork (.fork (leaf 64325524332597) (leaf 33538661720085)) (.fork (leaf 64325524299813) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 101716973740197) (.fork (leaf 103915996995749) (leaf 134702859460787))) (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 103916265447589) (leaf 134702591025317))))))
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702322458773))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 65425170178103) (leaf 34638307680295)) (.fork (leaf 65425170161715) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 65425170161703) (.fork (leaf 101717107957927) (leaf 105015777091751))) (.fork (.fork (leaf 135802102669479) (leaf 105015642841255)) (.fork (leaf 135802505322675) (leaf 100617327796375)))) (.fork (.fork (.fork (leaf 135801968418983) (leaf 135802505322663)) (.fork (leaf 135801968320663) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))))
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339638497305) (.fork (leaf 101717107974297) (leaf 106115288719513))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297241)) (.fork (leaf 106115288703129) (leaf 101716973658265)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184537))) (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 34638710399027) (leaf 34638710399019))))) (.fork (.fork (.fork (leaf 33539064487979) (.fork (leaf 33539064422427) (leaf 34638576115755))) (.fork (.fork (leaf 105016045559987) (leaf 105016045559979)) (.fork (leaf 103916399648939) (leaf 103916399648923)))) (.fork (.fork (leaf 103916399583387) (.fork (leaf 138001394393259) (leaf 105015911276715))) (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610987) (leaf 102816351084699))))))
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138001260109995) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 1548349)))) (.fork (.fork (leaf 35738222026805) (.fork (leaf 35738222026781) (leaf 68723839311931))) (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 68723570860077) (leaf 68723570860061))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311901)) (.fork (leaf 68723570810925) (leaf 68723570810909)))) (.fork (.fork (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724)) (.fork (leaf 95509714830349899919687708) (leaf 95509714830349899919622172))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 95509714830349899516968988)) (.fork (leaf 106115557187765) (leaf 106115557187757))))))
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557187741) (.fork (leaf 139101174472891) (leaf 103916399665325))) (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 139100906021037) (leaf 139100906021021)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 139100905971869))))) (.fork (.fork (.fork (leaf 7084401006900703232156) (.fork (leaf 9298023808194401697964) (leaf 9298023808194401697948))) (.fork (.fork (leaf 9298023808194401632412) (leaf 9298010295745849426076)) (.fork (leaf 9298023808193998979228) (leaf 1564735)))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 69823350956063) (leaf 34638576148527))))))
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 69823216705567))) (.fork (.fork (leaf 69823216672799) (leaf 96111964126363120197550110)) (.fork (leaf 96114251527134608856891438) (leaf 96114251527134608856891422)))) (.fork (.fork (leaf 96114251527134608856825886) (.fork (leaf 96114251527134608588390430) (leaf 96114251522628260181950494))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691405471) (leaf 140200686117051))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590))))))
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (.fork (leaf 9371810785588751483038) (leaf 9371810785588483047582))) (.fork (.fork (leaf 9371806279240076607646) (leaf 1581121)) (.fork (leaf 35738356260913) (leaf 70922862583869)))) (.fork (.fork (leaf 70922862583865) (.fork (leaf 35738356162593) (leaf 70922862583857))) (.fork (.fork (leaf 70922862567473) (leaf 106115691421873)) (.fork (leaf 106115691421857) (leaf 141300197744829))))) (.fork (.fork (.fork (leaf 106115691389105) (.fork (leaf 106115691323553) (leaf 141300197744817))) (.fork (.fork (leaf 106115557171377) (leaf 106115557105825)) (.fork (leaf 141300197728433) (leaf 141300197630113)))) (.fork (.fork (leaf 7121298999747529801888) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))) (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1597507))))))
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 46734143692805))) (.fork (.fork (leaf 46734412128261) (leaf 97926681115943860034904130)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111747289221) (leaf 8412670172896167502018)))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 98531217821735768226848834) (leaf 98531217785703672605851654))))))
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768226848774) (leaf 98531217821735768159698950))) (.fork (.fork (leaf 118211393167559) (leaf 8486466157489772093634)) (.fork (leaf 7896134315035445444742) (leaf 8486430125394151096454)))) (.fork (.fork (leaf 8486466154191170060422) (.fork (leaf 8486466157489704943750) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 57729796874311))))) (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 57729796874309))) (.fork (.fork (leaf 57730333745221) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877768) (leaf 114912455614661)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 119311039013061)) (.fork (leaf 128107132035269) (leaf 128107668906181))))))
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107668971721) (leaf 128107132035209))) (.fork (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320)) (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480)))) (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 120410416455883) (leaf 129207314784459))) (.fork (.fork (leaf 120410282221707) (leaf 8634004080183119200394)) (.fork (leaf 1679437) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 42336231399437) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (.fork (leaf 59928820162573) (leaf 59929625468997)) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130305886871693) (leaf 121510062301381))) (.fork (.fork (leaf 130306155323589) (leaf 114912724033677)) (.fork (leaf 130306960662733) (leaf 121510062301325))))))
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 8707854109071898132676) (leaf 8117504253868195217548)))) (.fork (.fork (leaf 8707800064226900869260) (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212))) (.fork (.fork (leaf 1695823) (leaf 61028331806791)) (.fork (leaf 44535523106831) (leaf 61028331806735))))) (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 52232104501263) (leaf 61028197523471))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 114912858300615)) (.fork (leaf 122609573945543) (leaf 131405666967751)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 131405666967695))) (.fork (.fork (leaf 131405532717255) (leaf 131405532717199)) (.fork (leaf 131406606491847) (leaf 122609439662223))))))
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 8781650092566125297862))) (.fork (.fork (leaf 8191291231262545068174) (leaf 8781587041621250719886)) (.fork (leaf 8781650092566125297806) (leaf 8781650092016033906830)))) (.fork (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 62127843434573))) (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298487312)) (.fork (leaf 101553901350691461164236816) (leaf 114912858317001))))))
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072))) (.fork (.fork (leaf 8855446076609906966672) (leaf 8855446076609906933904)) (.fork (leaf 8855446076609772716176) (leaf 50033618231379)))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 50033483997203)) (.fork (leaf 50033618214931) (leaf 120410953392339))) (.fork (.fork (leaf 133605361361107) (leaf 120410819158163)) (.fork (leaf 133605361377491) (leaf 120410953375891))))))
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361344659) (.fork (leaf 1744981) (leaf 64327135158341))) (.fork (.fork (leaf 64327403610181) (leaf 64327672045637)) (.fork (leaf 64327135043605) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 134704470319301) (.fork (leaf 134704738771141) (leaf 134705007206597))) (.fork (.fork (leaf 134704470204565) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 65426915254343) (leaf 65427317907527))) (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151126)) (.fork (leaf 135804250415303) (leaf 135804116164807)))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 8191327264458147414166) (leaf 9076798002144061571222))) (.fork (.fork (leaf 9076798002144061472918) (leaf 1777753)) (.fork (leaf 48934106603545) (leaf 48934106505241))))))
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
def trieRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 66526426767385))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 90))))) (.fork (.fork (.fork (leaf 218) (.fork (leaf 6241869907) (leaf 856691382891383663476418887706))) (.fork (.fork (leaf 14967087323) (leaf 14832853203)) (.fork (leaf 16846135515) (leaf 14832853147)))) (.fork (.fork (leaf 14967070931) (.fork (leaf 16846151899) (leaf 14967070875))) (.fork (.fork (leaf 16846119123) (leaf 14698569883)) (.fork (leaf 16846119115) (leaf 14698504347))))))
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846119067) (.fork (leaf 75566055071195379099320474) (leaf 53332555817045))) (.fork (.fork (leaf 51133398294605) (leaf 51133398294557)) (.fork (leaf 68725718605901) (leaf 51133398229021)))) (.fork (.fork (leaf 68725718605853) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 121510733455565) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 121510733455517) (.fork (leaf 139103053766861) (leaf 121510733389981))) (.fork (.fork (leaf 139103053766813) (leaf 53332690034775)) (.fork (leaf 53332690034767) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 52232909938767)) (.fork (leaf 52232909938719) (leaf 69825364451407))) (.fork (.fork (leaf 52232909873183) (leaf 123710025195727)) (.fork (leaf 140202833862875) (leaf 123710025162911))))))
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245099727) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612367) (leaf 122610245034143)) (.fork (leaf 140202699612319) (leaf 1843297)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 141302345474257)) (.fork (leaf 141302345441489) (leaf 141302345375905))))) (.fork (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746396616225063072)) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (leaf 7718363235))))))
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (.fork (leaf 73148646198864834995962018) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (leaf 59930162520133))))))
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))))))
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 9076870068535266164902) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751456828358694338600)) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899561))))))
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144)))) (.fork (.fork (leaf 8855486620552901755048) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084387) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 59930565173323) (.fork (leaf 59930565173291) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567723) (leaf 58830516477995)))) (.fork (.fork (.fork (leaf 131407546245347) (leaf 138004616012003)) (.fork (leaf 130307900334251) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728683) (leaf 129207851638955))))))
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224444023324234301610) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712141) (leaf 62129722712109)) (.fork (leaf 68726792478797) (leaf 59930564993069)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 110016824881924623630434348) (.fork (leaf 110016824868412175078228012) (leaf 110016824881924623227781164))) (.fork (.fork (leaf 132507057873101) (leaf 132507057873069)) (.fork (leaf 139104127639757) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))))))
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929871))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897071)) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 69826438324303) (leaf 69826438324271))) (.fork (.fork (leaf 61030076637231) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361578709332567638062) (leaf 110621361578709332299202606))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090831) (leaf 132507192090799))))))
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 131407411798191) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 9372026984762366017742) (leaf 9372026984762366017710))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))) (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 70926084202601) (leaf 62129856913489)))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084202577)) (.fork (leaf 70926084202545) (leaf 62129856716849))) (.fork (.fork (leaf 70926084186217) (leaf 62129722695761)) (.fork (leaf 62129722695729) (leaf 70926084186193))))))
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926084186161) (.fork (leaf 62129722499121) (leaf 70926084153425))) (.fork (.fork (leaf 70926084153393) (leaf 62129454063665)) (.fork (leaf 70926083956785) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 141303419363561) (leaf 132507192074449))))) (.fork (.fork (.fork (leaf 132507192074417) (.fork (leaf 141303419363537) (leaf 141303419363505))) (.fork (.fork (leaf 132507191877809) (leaf 141303419347177)) (.fork (leaf 132507057856721) (leaf 132507057856689)))) (.fork (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 132507057660081))) (.fork (.fork (leaf 141303419314385) (leaf 141303419314353)) (.fork (leaf 132506789224625) (leaf 141303419117745))))))
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 1990771)))) (.fork (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 64329148555347))) (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 65428660183123) (leaf 65428660183091))))) (.fork (.fork (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716307))) (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 135805995344083) (leaf 135805995344051)))) (.fork (.fork (.fork (leaf 133605898215603) (leaf 9224480056519836713138)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415253) (leaf 68727329415221))))))
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 112434676557187076642734132))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664330421) (leaf 9298276040563618513108)))) (.fork (.fork (leaf 9298276040563618513076) (.fork (leaf 9298276040563618382004) (leaf 9150688575524852891828))) (.fork (.fork (leaf 9298262528114529304756) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283))))))
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 69826975260759) (leaf 69826975260727)))) (.fork (.fork (leaf 65428660084791) (.fork (leaf 69826975031351) (leaf 113039213253971786519593046))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246)) (.fork (leaf 113039213253971785714155574) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995245751)) (.fork (leaf 140204310192311) (leaf 9372063017957968363734))) (.fork (.fork (leaf 9372063017957968363702) (leaf 9372063017957968232630)) (.fork (leaf 9150697582724241866934) (leaf 9372063017957162926262))))))
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372058511608756486326) (.fork (leaf 2039929) (leaf 70926621139061))) (.fork (.fork (leaf 66528440393833) (leaf 70926621139049)) (.fork (leaf 70926621122665) (leaf 70926621122617)))) (.fork (.fork (leaf 141303956300021) (.fork (leaf 136905775554793) (leaf 141303956300009))) (.fork (.fork (leaf 141303956299993) (leaf 136905775456473)) (.fork (leaf 136905775456441) (leaf 141303956283625))))) (.fork (.fork (.fork (leaf 141303956283609) (.fork (leaf 136905641238745) (leaf 136905641238713))) (.fork (.fork (leaf 141303956185273) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 68727732068443))) (.fork (.fork (leaf 69827243696219) (leaf 67627683373115)) (.fork (leaf 140204713140443) (leaf 139105067229403))))))
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067163867) (.fork (leaf 139105067032763) (leaf 140204578857179))) (.fork (.fork (leaf 140204578791643) (leaf 140204578660539)) (.fork (leaf 138005018534075) (leaf 138004481663163)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889558125) (leaf 70926889558077))) (.fork (.fork (leaf 70926889492541) (leaf 68727329366077)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 139105067245805) (leaf 139105067180221))) (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (leaf 141304224653533)))) (.fork (.fork (.fork (leaf 141304224653501) (leaf 139104664527069)) (.fork (leaf 139104664527037) (leaf 139104127525053))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))))))
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 70927023792239) (leaf 70927023792191)) (.fork (leaf 70927023726687) (leaf 70927023726655)))) (.fork (.fork (leaf 69826975227967) (.fork (leaf 69826975096895) (leaf 141304358985967))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358953151) (leaf 141304358887647))))) (.fork (.fork (.fork (leaf 141304358887615) (.fork (leaf 141304358756543) (leaf 140204578889967))) (.fork (.fork (leaf 140204578824383) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140204310257855)))) (.fork (.fork (leaf 140203773386943) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9408965512754617893054) (leaf 2105473))))))
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808577)) (.fork (leaf 70927023611969) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889394241))) (.fork (.fork (leaf 70926620958785) (leaf 116061638510497148659695680)) (.fork (leaf 116061638510497148659564608) (leaf 116061638510494949099438144))))) (.fork (.fork (.fork (leaf 116061638501487749844697152) (.fork (leaf 141304359002361) (leaf 141304359002337))) (.fork (.fork (leaf 141304359002305) (leaf 141304358969569)) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224555201) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 9482770506747171700960)) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))))))
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3318163)) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178765)) (.fork (leaf 3195149) (leaf 3244301)))) (.fork (.fork (leaf 3260685) (.fork (leaf 3293453) (leaf 3326221))) (.fork (.fork (leaf 3162383) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3293455))))))
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326223) (.fork (leaf 3375377) (leaf 3457297))) (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (leaf 3473689) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3178789) (leaf 3195173))))) (.fork (.fork (.fork (leaf 3227941) (.fork (leaf 3260709) (leaf 3309861))) (.fork (.fork (leaf 3326245) (leaf 3162407)) (.fork (leaf 3211559) (leaf 3227943)))) (.fork (.fork (.fork (leaf 3260711) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3457321)) (.fork (leaf 3162411) (leaf 3195179))))))
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244331) (.fork (leaf 3260715) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3178801)) (.fork (leaf 3211569) (leaf 3244337)))) (.fork (.fork (leaf 3326257) (.fork (leaf 3162419) (leaf 3195187))) (.fork (.fork (leaf 3227955) (leaf 3277107)) (.fork (leaf 3309875) (leaf 3326259))))) (.fork (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3178813))) (.fork (.fork (leaf 3195197) (leaf 3244349)) (.fork (leaf 3277117) (leaf 3162431)))) (.fork (.fork (leaf 3211583) (.fork (leaf 3244351) (leaf 3277119))) (.fork (.fork (leaf 3326271) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973))))))
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260741) (.fork (leaf 3293509) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743)))) (.fork (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3424585))) (.fork (.fork (leaf 3408207) (leaf 3178833)) (.fork (leaf 3211601) (leaf 3244369))))) (.fork (.fork (.fork (leaf 3375445) (.fork (leaf 3359063) (leaf 3359067))) (.fork (.fork (leaf 3391835) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3473761) (leaf 3539297)) (.fork (leaf 3162467) (leaf 3195235))) (.fork (.fork (leaf 3228003) (leaf 3260771)) (.fork (leaf 3309923) (leaf 3342691))))))
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178857) (.fork (leaf 3211625) (leaf 3228009))) (.fork (.fork (leaf 3309929) (leaf 3342697)) (.fork (leaf 3178861) (leaf 3195245)))) (.fork (.fork (leaf 3244397) (.fork (leaf 3260781) (leaf 3309933))) (.fork (.fork (leaf 3342701) (leaf 3162479)) (.fork (leaf 3211631) (leaf 3244399))))) (.fork (.fork (.fork (leaf 3260783) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3342703) (leaf 3375473)) (.fork (leaf 3441009) (leaf 3178869)))) (.fork (.fork (.fork (leaf 3195253) (leaf 3228021)) (.fork (leaf 3277173) (leaf 3342709))) (.fork (.fork (leaf 3162487) (leaf 3211639)) (.fork (leaf 3228023) (leaf 3252619))))))
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277175) (.fork (leaf 3309943) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3178881) (leaf 3211649))) (.fork (.fork (leaf 3244417) (leaf 783705504496336912)) (.fork (leaf 878297594512916496) (leaf 1080971122617221136))))) (.fork (.fork (.fork (leaf 1144021518205829148) (.fork (leaf 774711499381112872) (leaf 878296496611885096))) (.fork (.fork (leaf 783718697226534947) (leaf 878297596123529256)) (.fork (leaf 918841537642201128) (leaf 1080956280485314600)))) (.fork (.fork (.fork (leaf 1080971124227833896) (leaf 783720896249823267)) (.fork (leaf 783720904101576748) (leaf 783720897659125804))) (.fork (.fork (leaf 878297596391964716) (leaf 918828887084392492)) (.fork (leaf 954870334929666092) (leaf 1080958476085461027))))))
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1080958479508570156) (.fork (leaf 1080958476085649452) (leaf 1080971124496269356))) (.fork (.fork (leaf 1135001675037114412) (leaf 1135001672419401772)) (.fork (leaf 878300895061114926) (leaf 819750800632234030)))) (.fork (.fork (leaf 878301994572759086) (.fork (leaf 878307492130979886) (leaf 900815587818102830))) (.fork (.fork (leaf 918829986596020270) (leaf 918841538044854318)) (.fork (leaf 1008901980485607470) (leaf 1080959575597105187))))) (.fork (.fork (.fork (leaf 1080959579020197934) (.fork (leaf 1080959575597277230) (leaf 1080971124630487086))) (.fork (.fork (leaf 1080963977066709046) (leaf 1080963973643788342)) (.fork (leaf 1080971125167358006) (leaf 878307492936286266)))) (.fork (.fork (leaf 1080966176089964602) (.fork (leaf 1008913531800387648) (leaf 1080971125838446656))) (.fork (.fork (leaf 1116998268757762112) (leaf 1135014321366990912)) (.fork (leaf 1144021520621748288) (leaf 1080973874818842696))))))
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1144046259834699888) (.fork (leaf 6420169578360718196752) (leaf 8855139796094808195088))) (.fork (.fork (leaf 8855148803294062952464) (leaf 6346436645261274316816)) (.fork (leaf 6420223621556246741008) (leaf 7084306408210998558736)))) (.fork (.fork (leaf 8855193839290336739344) (.fork (leaf 6420241635954756255760) (leaf 6862963493724590800912))) (.fork (.fork (leaf 7084324422609508073488) (leaf 7379472327789397770256)) (.fork (leaf 7527046280379342618640) (leaf 8855211853688846254096))))) (.fork (.fork (.fork (leaf 9150359758868735950864) (.fork (leaf 9297933711458680799248) (leaf 9371720687753653223440))) (.fork (.fork (leaf 6641611572038928285712) (leaf 6862972500923845558288)) (.fork (leaf 7084333429808762830864) (leaf 7527055287578597376016)))) (.fork (.fork (.fork (leaf 7600842263873569800208) (leaf 8855220860888101011472)) (.fork (leaf 9297942718657935556624) (leaf 8855256889685120040976))) (.fork (.fork (leaf 9371765723749927010320) (leaf 7084387473004291375120)) (.fork (leaf 7379562399781945344016) (leaf 7527136352371890192400))))))
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301925681393827856) (.fork (leaf 9150449830861283524624) (leaf 9298023783451228373008))) (.fork (.fork (leaf 9371810759746200797200) (leaf 7600959357463881646096)) (.fork (leaf 8855355968876922372112) (leaf 9298086833846011674640)))) (.fork (.fork (leaf 8855446040869469945872) (.fork (leaf 9298239956233342550032) (leaf 6420241642551826022428))) (.fork (.fork (leaf 8855211860285916020764) (leaf 7895990175650529263644)) (.fork (leaf 8855220867485170778140) (leaf 8855301932278463594524))))) (.fork (.fork (.fork (leaf 9298275991627431346204) (.fork (leaf 8855193846986918133790) (leaf 6420241643651337650206))) (.fork (.fork (leaf 7084324430306089467934) (leaf 8855211861385427648542)) (.fork (leaf 8855220868584682405918) (leaf 9297942726354516951070)))) (.fork (.fork (leaf 6420241649148895789096) (.fork (leaf 6862963506918730334248) (leaf 7084324435803647606824))) (.fork (.fork (leaf 7527046293573482151976) (leaf 7600833269868454576168)) (.fork (leaf 7822194198753371848744) (leaf 8264916056523206393896))))))
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855211866882985787432) (.fork (leaf 9297933724652820332584) (leaf 9371720700947792756776))) (.fork (.fork (leaf 6862972514117985091624) (leaf 7084333443002902364200)) (.fork (leaf 7527055300772736909352) (leaf 7600842277067709333544)))) (.fork (.fork (leaf 8855220874082240544808) (.fork (leaf 7084360464600666636328) (leaf 8855256902879259574312))) (.fork (.fork (leaf 8855274917277769089064) (leaf 9298023796645367906344)) (.fork (leaf 8855337967672552390696) (leaf 8855355982071061905448))))) (.fork (.fork (.fork (leaf 8855364989270316662824) (.fork (leaf 9298167911833444024360) (leaf 9150666016837537234984))) (.fork (.fork (leaf 9298239969427482083368) (leaf 9372026945722454507560)) (.fork (leaf 6641611587432091074604) (leaf 6862972516317008347180)))) (.fork (.fork (.fork (leaf 7084333445201925619756) (leaf 7379481350381815316524)) (.fork (leaf 7527055302971760164908) (leaf 7600842279266732589100))) (.fork (.fork (leaf 7822203208151649861676) (leaf 7895990184446622285868)) (.fork (leaf 8264925065921484406828) (leaf 8855220876281263800364))))))
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150368781461153497132) (.fork (leaf 9297942734051098345516) (leaf 9371729710346070769708))) (.fork (.fork (leaf 8855247897879028072492) (leaf 9297969755648862617644)) (.fork (leaf 6863008545114027376684) (leaf 7084369473998944649260)))) (.fork (.fork (leaf 8855256905078282829868) (.fork (leaf 9371765739143089799212) (leaf 7084387488397454164012))) (.fork (.fork (leaf 7527109346167288709164) (leaf 8264979109117012951084)) (.fork (leaf 8855274919476792344620) (leaf 7600923344060025405484))))) (.fork (.fork (.fork (leaf 8265006130714777223212) (.fork (leaf 8855301941074556616748) (leaf 9371810775139363586092))) (.fork (.fork (leaf 7527172396562072010796) (leaf 7600959372857044434988)) (.fork (leaf 8265042159511796252716) (leaf 8855337969871575646252)))) (.fork (.fork (leaf 8855355984270085161004) (.fork (leaf 9150503889449974857772) (leaf 9371864818334892130348))) (.fork (.fork (leaf 8855364991469339918380) (leaf 9298086849239174463532)) (.fork (leaf 8855392013067104190508) (leaf 8855446056262632734764))))))
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150593961442522431532) (.fork (leaf 9371954890327439704108) (leaf 9150666019036560490540))) (.fork (.fork (leaf 9298239971626505338924) (leaf 9372026947921477763116)) (.fork (leaf 9298276000423524368428) (leaf 6715425586424339398702)))) (.fork (.fork (leaf 7084360467899201519662) (.fork (leaf 7527082325669036064814) (leaf 8855247898978539700270))) (.fork (.fork (leaf 9297969756748374245422) (leaf 9371756733043346669614)) (.fork (leaf 8855256906177794457646) (leaf 9297978763947629002798))))) (.fork (.fork (.fork (leaf 7084387489496965791790) (.fork (leaf 7527109347266800336942) (leaf 8855274920576303972398))) (.fork (.fork (leaf 9150422825756193669166) (leaf 9297996778346138517550)) (.fork (leaf 7527136368864564609070) (leaf 7600923345159537033262)))) (.fork (.fork (.fork (leaf 8855301942174068244526) (leaf 9150449847353957941294)) (.fork (leaf 9298023799943902789678) (leaf 9371810776238875213870))) (.fork (.fork (leaf 7600959373956556062766) (leaf 8855337970971087274030)) (.fork (leaf 7600977388355065577518) (leaf 8855355985369596788782))))))
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298077843139431333934) (.fork (leaf 9371864819434403758126) (leaf 8855364992568851546158))) (.fork (.fork (leaf 9371873826633658515502) (leaf 8855392014166615818286)) (.fork (leaf 8855446057362144362542) (leaf 9150593962542034059310)))) (.fork (.fork (leaf 9371954891426951331886) (.fork (leaf 9150666020136072118318) (leaf 9298239972726016966702))) (.fork (.fork (leaf 9372026949020989390894) (leaf 9298276001523035996206)) (.fork (leaf 9372080992216517935150) (leaf 7084387492795500675124))))) (.fork (.fork (.fork (leaf 8855301945472603127860) (.fork (leaf 9150449850652492824628) (leaf 8855337974269622157364))) (.fork (.fork (leaf 9298239976024551850036) (leaf 9372026952319524274228)) (.fork (leaf 8855274924974350483510) (leaf 9297996782744185028662)))) (.fork (.fork (.fork (leaf 8855301946572114755638) (leaf 9371810780636921724982)) (.fork (leaf 9150666024534118629430) (leaf 9298239977124063477814))) (.fork (.fork (leaf 9372026953419035902006) (leaf 8855301948771138011194)) (.fork (leaf 8855337977568157040698) (leaf 8855364999165921312826))))))
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298239979323086733370) (.fork (leaf 8265042170506912530496) (leaf 9150503900445091135552))) (.fork (.fork (leaf 9150593972437638709312) (leaf 9298167925027583557696)) (.fork (leaf 9298239982621621616704) (leaf 9372026958916594040896)))) (.fork (.fork (leaf 9298276011418640646208) (.fork (leaf 9372062987713613070400) (leaf 9150666034429723279432))) (.fork (.fork (leaf 9298239989218691383372) (leaf 1146892)) (.fork (leaf 1163278) (leaf 1343524))))) (.fork (.fork (.fork (leaf 1359910) (.fork (leaf 1392682) (leaf 1441840))) (.fork (.fork (leaf 1458226) (leaf 1540156)) (.fork (leaf 1556542) (leaf 1605700)))) (.fork (.fork (.fork (leaf 1622086) (leaf 1704016)) (.fork (leaf 1900648) (leaf 1933420))) (.fork (.fork (leaf 1949806) (leaf 1998964)) (.fork (leaf 2015350) (leaf 2097280))))))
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
end Cert112346
namespace Cert112346
open Q7.Orbit112346
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,11,44,48]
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
  if b then [7,13,14,19,21,22,25,26,28,31,35,37,38,41,42,47,55,59,61,62]
  else [5,6,17,18,20,23,24,29,30,33,34,39,51,53,54,57,58,63]
def which (s t x : Nat) := if x = 16 ∨ x = 99 then s else t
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
end Cert112346
namespace Q7.Orbit112346
open Cert112346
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
end Q7.Orbit112346
namespace Q7.Orbit112346
open Cert112346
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
end Q7.Orbit112346
namespace Q7.Orbit112346
open Cert112346
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 11 44 48 = [1,1,2,3,4,6] := by decide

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
end Q7.Orbit112346
namespace Cert112346
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩, ⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), ⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [16, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.upC 3 0 [7, 11, 19] (by decide)), (m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 6, 0] (by decide)), ⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [6, 0, 20] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 20, 36] (by decide))⟩, ⟨(m.upC 4 1 [5, 6, 0] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [5, 0, 20] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.upC 4 1 [0, 20, 36] (by decide))⟩, ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [4, 7, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [4, 13, 37] (by decide)), ⟨(m.upC 5 0 [7, 1, 13] (by decide)), (m.upC 5 0 [7, 1, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 1, 37] (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩, ⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 0 [7, 1, 13, 21, 37] (by decide)), ⟨(m.upC 5 1 [4, 13, 37] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [7, 4, 38] (by decide)), (m.upC 6 0 [7, 2, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)), (m.upC 6 0 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 22, 38] (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 2, 14, 22, 38] (by decide)), (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 4, 38] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 1 [7, 2, 14, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 5, 15] (by decide)), ⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 23, 39] (by decide)), (m.upC 7 0 [5, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 15] (by decide)), ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [5, 3, 23] (by decide)), (m.upC 7 1 [5, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 7 1 [5, 15, 39] (by decide)), ⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩, ⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [0, 24, 40] (by decide)), (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 11, 25] (by decide))⟩, ⟨(m.upC 9 0 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)), (m.upC 9 1 [8, 11, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 14] (by decide)), (m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)), ⟨(m.upC 10 1 [11, 8, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)), ⟨(m.pinC 11 0 (by decide)), (m.pinC 11 1 (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9] (by decide))⟩, ⟨(m.upC 11 1 [10, 15] (by decide)), (m.upC 11 1 [10, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 43] (by decide)), ⟨(m.upC 11 1 [9, 15] (by decide)), (m.upC 11 1 [9, 3] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [9, 27] (by decide)), (m.upC 11 1 [9, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 3] (by decide)), (m.upC 11 1 [15, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [15, 43] (by decide)), ⟨(m.upC 11 1 [3, 27] (by decide)), (m.upC 11 1 [3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.sepC 12 (by decide)), (m.upC 12 0 [13, 8, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 12 0 [14, 8, 44] (by decide)), ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 5, 29] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [9, 5, 29] (by decide)), (m.upC 13 0 [5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)), ⟨(m.upC 13 1 [12, 15, 29] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 30] (by decide)), (m.upC 14 0 [6, 30, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), ⟨(m.upC 14 1 [15, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)), (m.upC 14 1 [6, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)), ⟨(m.upC 15 0 [14, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩, ⟨(m.upC 15 1 [14, 11, 7] (by decide)), (m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)), ⟨(m.upC 15 1 [13, 11, 7] (by decide)), (m.upC 15 1 [13, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 23, 51] (by decide)), (m.upC 19 0 [18, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), ⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), ⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 23, 3] (by decide))⟩, ⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)), ⟨(m.upC 19 1 [23, 27, 51] (by decide)), (m.upC 19 1 [23, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩, ⟨(m.upC 20 0 [21, 4, 52] (by decide)), (m.upC 20 0 [22, 28, 4] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)), ⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 4] (by decide)), ⟨(m.upC 20 1 [21, 22, 52] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 4, 52] (by decide)), (m.upC 20 1 [22, 28, 4] (by decide))⟩, ⟨(m.upC 20 1 [22, 28, 52] (by decide)), (m.upC 20 1 [28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), ⟨(m.lowC 20 1 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 23, 29] (by decide)), ⟨(m.upC 21 0 [20, 23, 5] (by decide)), (m.upC 21 0 [20, 23, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)), ⟨(m.upC 21 0 [20, 5, 53] (by decide)), (m.upC 21 0 [23, 17, 29] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 5] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 29, 5] (by decide)), (m.upC 21 0 [23, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [23, 5, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.upC 21 0 [29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 17] (by decide)), (m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)), ⟨(m.upC 21 1 [20, 23, 53] (by decide)), (m.upC 21 1 [20, 17, 29] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [23, 17, 29] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 5] (by decide)), (m.upC 21 1 [23, 17, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [23, 29, 5] (by decide)), (m.upC 21 1 [23, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [23, 20, 30] (by decide)), (m.upC 22 0 [23, 20, 6] (by decide))⟩, ⟨(m.upC 22 0 [23, 20, 54] (by decide)), (m.upC 22 0 [23, 18, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 18, 6] (by decide)), ⟨(m.upC 22 0 [23, 18, 54] (by decide)), (m.upC 22 0 [23, 30, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [23, 30, 54] (by decide)), (m.upC 22 0 [23, 6, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.upC 22 0 [20, 18, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)), (m.upC 22 0 [20, 30, 6] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [18, 30, 6] (by decide)), (m.upC 22 0 [18, 30, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 6, 54] (by decide)), (m.upC 22 0 [30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)), ⟨(m.upC 22 1 [23, 20, 30] (by decide)), (m.upC 22 1 [23, 20, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)), (m.upC 22 1 [23, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 6] (by decide)), (m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 30, 6] (by decide)), ⟨(m.upC 22 1 [23, 30, 54] (by decide)), (m.upC 22 1 [23, 6, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 19] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)), ⟨(m.upC 23 0 [22, 19, 55] (by decide)), (m.upC 23 0 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 31, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)), ⟨(m.upC 23 0 [19, 7, 55] (by decide)), (m.upC 23 0 [31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), ⟨(m.lowC 23 0 [21, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 19] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)), (m.upC 23 1 [22, 21, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 55] (by decide)), (m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)), ⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 31] (by decide)), (m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 24 (by decide)), ⟨(m.upC 24 0 [25, 26, 8] (by decide)), (m.upC 24 0 [25, 26, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [25, 28, 8] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 0 [25, 8, 56] (by decide)), (m.upC 24 0 [26, 28, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)), (m.upC 24 0 [26, 8, 56] (by decide))⟩, ⟨(m.upC 24 0 [28, 8, 56] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))⟩⟩, ⟨⟨(m.lowC 24 0 [25, 26, 28, 16, 56] (by decide)), (m.lowC 24 0 [25, 26, 28, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [25, 26, 16, 8, 56] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.upC 24 1 [25, 26, 28] (by decide)), (m.upC 24 1 [25, 26, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 28, 8] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 8, 56] (by decide)), (m.upC 24 1 [26, 28, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)), ⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 29, 17] (by decide)), ⟨(m.upC 25 0 [24, 29, 57] (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [27, 29, 57] (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 29, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 1 [27, 29, 17] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 30, 58] (by decide)), (m.upC 26 0 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 0 [24, 30, 58] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [30, 18, 58] (by decide)), ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 18, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 18, 58] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)), ⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩, ⟨(m.upC 28 0 [29, 30, 24] (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [29, 24, 20] (by decide)), ⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 0 [30, 24, 20] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [29, 30, 24] (by decide)), (m.upC 28 1 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 1 [29, 24, 20] (by decide)), (m.upC 28 1 [29, 24, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)), ⟨(m.upC 28 1 [29, 20, 60] (by decide)), (m.upC 28 1 [30, 24, 20] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 24, 12] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [30, 20, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 28 1 [24, 20, 60] (by decide)), ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)), ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)), (m.upC 29 0 [28, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [28, 21, 61] (by decide)), (m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)), ⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 21, 61] (by decide)), (m.upC 29 1 [28, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), ⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)), ⟨(m.upC 30 0 [28, 26, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)), ⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 26, 22] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 23] (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 27, 63] (by decide)), ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 23, 63] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 15] (by decide)), (m.upC 31 1 [30, 29, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 27, 23] (by decide)), ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)), (m.upC 31 1 [29, 23, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [35, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 37, 41] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 0 [35, 38, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)), ⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)), (m.upC 35 1 [33, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 51] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 35 1 [33, 51, 3] (by decide)), ⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 36 1 [37, 38, 44] (by decide)), (m.upC 36 1 [37, 44, 52] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 44, 4] (by decide)), (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 53, 5] (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩, ⟨(m.upC 37 0 [33, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.upC 37 1 [39, 33, 45] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [39, 33, 53] (by decide)), (m.upC 37 1 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [39, 45, 53] (by decide)), (m.upC 37 1 [39, 45, 5] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 37 1 [39, 53, 5] (by decide)), ⟨(m.upC 37 1 [33, 45, 53] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.upC 37 1 [45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 34, 54] (by decide))⟩, ⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [39, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [34, 46, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 1 [39, 34, 46] (by decide)), (m.upC 38 1 [39, 34, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [39, 34, 6] (by decide)), ⟨(m.upC 38 1 [39, 46, 6] (by decide)), (m.upC 38 1 [39, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 0 [38, 37, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 7] (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), (m.upC 39 0 [38, 35, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 47, 55] (by decide)), ⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 0 [38, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)), (m.upC 39 0 [37, 35, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [38, 37, 47] (by decide)), ⟨(m.upC 39 1 [38, 37, 55] (by decide)), (m.upC 39 1 [38, 37, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)), (m.upC 40 0 [41, 42, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [41, 44, 8] (by decide))⟩, ⟨(m.upC 40 0 [42, 44, 8] (by decide)), (m.upC 40 1 [41, 42, 44] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 44, 8] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 56] (by decide)), (m.upC 40 1 [42, 44, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [43, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [33, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 33, 57] (by decide)), ⟨(m.upC 41 1 [43, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 57] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [43, 34, 58] (by decide)), (m.upC 42 0 [46, 34, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), ⟨(m.upC 43 0 [47, 35, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.pinC 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 44 1 (by decide)), ⟨(m.upC 44 0 [45, 40] (by decide)), (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [45, 46] (by decide)), (m.upC 44 1 [45, 40] (by decide))⟩, ⟨(m.upC 44 1 [45, 60] (by decide)), (m.upC 44 1 [45, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 40] (by decide)), ⟨(m.upC 44 1 [46, 60] (by decide)), (m.upC 44 1 [46, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [40, 60] (by decide)), (m.upC 44 1 [40, 12] (by decide))⟩, ⟨(m.upC 44 1 [36, 60] (by decide)), (m.upC 44 1 [36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 44 1 [60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide)), (m.upC 45 0 [44, 47, 41] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 37] (by decide)), (m.upC 45 0 [44, 41, 13] (by decide))⟩, ⟨(m.upC 45 0 [44, 37, 61] (by decide)), (m.upC 45 0 [44, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)), ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 37] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)), (m.upC 45 1 [44, 47, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 41, 37] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)), ⟨(m.upC 45 1 [44, 37, 61] (by decide)), (m.upC 45 1 [44, 37, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 38] (by decide)), (m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [44, 42, 38] (by decide))⟩, ⟨(m.upC 46 0 [44, 42, 14] (by decide)), (m.upC 46 0 [44, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [44, 38, 14] (by decide)), (m.upC 46 1 [47, 44, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 42, 38] (by decide)), ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 38, 62] (by decide)), (m.upC 46 1 [44, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.sepC 47 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [52, 16] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩, ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 55, 59] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 54, 48] (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [53, 48, 36] (by decide)), ⟨(m.upC 52 0 [53, 48, 20] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 36] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [53, 54, 48] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 20] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 60, 36, 20] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [52, 55, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 37] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 61, 37] (by decide)), (m.upC 53 0 [52, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)), ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 37] (by decide)), (m.upC 53 1 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 61, 37] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [52, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [55, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [55, 52, 62] (by decide)), (m.upC 54 0 [55, 52, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)), (m.upC 54 0 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [55, 38, 22] (by decide)), ⟨(m.upC 54 0 [52, 62, 38] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [52, 62, 38] (by decide)), (m.upC 54 1 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [52, 38, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [62, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 55 (by decide)), ⟨(m.upC 55 0 [54, 53, 51] (by decide)), (m.upC 55 0 [54, 53, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 63] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 63, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 63, 23] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [53, 51, 63] (by decide)), (m.upC 55 0 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 0 [53, 51, 23] (by decide)), (m.upC 55 0 [53, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 55 0 [53, 63, 23] (by decide)), ⟨(m.upC 55 0 [53, 39, 23] (by decide)), (m.upC 55 0 [51, 63, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [51, 63, 23] (by decide)), (m.upC 55 0 [51, 39, 23] (by decide))⟩, ⟨(m.upC 55 0 [63, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 51, 23] (by decide)), ⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [51, 39, 23] (by decide)), (m.upC 55 1 [63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 58, 48] (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [57, 48, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [57, 48, 24] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 48, 40] (by decide)), (m.upC 56 0 [58, 48, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [57, 58, 48] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [57, 48, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 48, 24] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 48, 40] (by decide)), (m.upC 56 1 [58, 48, 24] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [48, 40, 24] (by decide)), (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [56, 59, 61] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)), (m.upC 57 0 [56, 59, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)), ⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)), ⟨(m.upC 58 0 [59, 56, 26] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 42] (by decide)), (m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)), (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)), ⟨(m.upC 58 1 [59, 56, 42] (by decide)), (m.upC 58 1 [59, 56, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)), (m.upC 58 1 [56, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 63] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 63, 51] (by decide))⟩, ⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.upC 59 0 [57, 63, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 57, 63] (by decide)), ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 63, 51] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [57, 63, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)), ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.sepC 60 (by decide)), (m.upC 60 0 [61, 56, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)), (m.upC 60 0 [56, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62, 44] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 52, 44] (by decide)), ⟨(m.upC 60 1 [61, 44, 28] (by decide)), (m.upC 60 1 [62, 56, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [62, 52, 44] (by decide)), (m.upC 60 1 [62, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44, 28] (by decide)), (m.upC 60 1 [52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [63, 57, 53] (by decide)), (m.upC 61 0 [63, 57, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 53, 29] (by decide)), (m.upC 61 0 [57, 53, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 58, 54] (by decide)), (m.upC 62 0 [63, 58, 30] (by decide))⟩, ⟨(m.upC 62 0 [63, 54, 46] (by decide)), (m.upC 62 0 [63, 54, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [58, 54, 30] (by decide)), ⟨(m.upC 62 0 [58, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)), ⟨(m.upC 62 1 [63, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), ⟨(m.upC 63 0 [62, 61, 55] (by decide)), (m.upC 63 0 [62, 61, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩, ⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)), ⟨(m.upC 63 1 [62, 61, 59] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.conC 5 (by decide)), (m.conC 7 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 8 (by decide)), ⟨(m.conC 9 (by decide)), (m.conC 11 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 5 0 (by decide))⟩, ⟨(m.bitC 5 1 (by decide)), (m.bitC 5 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 3 (by decide)), ⟨(m.bitC 5 4 (by decide)), (m.bitC 5 5 (by decide))⟩⟩, ⟨⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩, ⟨(m.bitC 6 2 (by decide)), (m.bitC 6 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.bitC 6 5 (by decide)), ⟨(m.bitC 7 0 (by decide)), (m.bitC 7 3 (by decide))⟩⟩, ⟨⟨(m.bitC 7 5 (by decide)), (m.bitC 8 0 (by decide))⟩, ⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 3 (by decide)), ⟨(m.bitC 13 0 (by decide)), (m.bitC 13 1 (by decide))⟩⟩, ⟨⟨(m.bitC 14 0 (by decide)), (m.bitC 14 1 (by decide))⟩, ⟨(m.bitC 17 0 (by decide)), (m.bitC 17 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 2 (by decide)), ⟨(m.bitC 17 3 (by decide)), (m.bitC 17 4 (by decide))⟩⟩, ⟨⟨(m.bitC 17 5 (by decide)), (m.bitC 18 0 (by decide))⟩, ⟨(m.bitC 18 1 (by decide)), (m.bitC 18 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 18 3 (by decide)), (m.bitC 18 4 (by decide))⟩, ⟨(m.bitC 18 5 (by decide)), (m.bitC 19 0 (by decide))⟩⟩, ⟨⟨(m.bitC 19 1 (by decide)), (m.bitC 19 3 (by decide))⟩, ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 20 2 (by decide)), ⟨(m.bitC 20 3 (by decide)), (m.bitC 20 4 (by decide))⟩⟩, ⟨⟨(m.bitC 20 5 (by decide)), (m.bitC 23 0 (by decide))⟩, ⟨(m.bitC 23 1 (by decide)), (m.bitC 23 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 23 5 (by decide)), ⟨(m.bitC 24 0 (by decide)), (m.bitC 24 1 (by decide))⟩⟩, ⟨⟨(m.bitC 24 2 (by decide)), (m.bitC 24 3 (by decide))⟩, ⟨(m.bitC 24 4 (by decide)), (m.bitC 24 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 1 (by decide)), ⟨(m.bitC 25 2 (by decide)), (m.bitC 29 0 (by decide))⟩⟩, ⟨⟨(m.bitC 29 1 (by decide)), (m.bitC 29 2 (by decide))⟩, ⟨(m.bitC 29 3 (by decide)), (m.bitC 30 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 (by decide)), ⟨(m.bitC 30 2 (by decide)), (m.bitC 30 3 (by decide))⟩⟩, ⟨⟨(m.bitC 30 5 (by decide)), (m.bitC 33 0 (by decide))⟩, ⟨(m.bitC 33 1 (by decide)), (m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.bitC 33 3 (by decide)), ⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩⟩, ⟨⟨(m.bitC 34 0 (by decide)), (m.bitC 34 1 (by decide))⟩, ⟨(m.bitC 34 2 (by decide)), (m.bitC 34 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 4 (by decide)), ⟨(m.bitC 34 5 (by decide)), (m.bitC 35 2 (by decide))⟩⟩, ⟨⟨(m.bitC 38 1 (by decide)), (m.bitC 39 0 (by decide))⟩, ⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 0 (by decide)), ⟨(m.bitC 42 0 (by decide)), (m.bitC 44 0 (by decide))⟩⟩, ⟨⟨(m.bitC 44 1 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 5 (by decide))⟩, ⟨(m.bitC 48 0 (by decide)), (m.bitC 48 1 (by decide))⟩⟩, ⟨⟨(m.bitC 48 2 (by decide)), (m.bitC 48 3 (by decide))⟩, ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.bitC 51 0 (by decide)), ⟨(m.bitC 51 1 (by decide)), (m.bitC 51 2 (by decide))⟩⟩, ⟨⟨(m.bitC 51 4 (by decide)), (m.bitC 51 5 (by decide))⟩, ⟨(m.bitC 53 0 (by decide)), (m.bitC 53 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 2 (by decide)), ⟨(m.bitC 53 3 (by decide)), (m.bitC 53 4 (by decide))⟩⟩, ⟨⟨(m.bitC 53 5 (by decide)), (m.bitC 54 0 (by decide))⟩, ⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 54 4 (by decide))⟩⟩, ⟨⟨(m.bitC 54 5 (by decide)), (m.bitC 55 0 (by decide))⟩, ⟨(m.bitC 55 2 (by decide)), (m.bitC 57 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 (by decide)), (m.bitC 57 2 (by decide))⟩, ⟨(m.bitC 57 3 (by decide)), (m.bitC 57 5 (by decide))⟩⟩, ⟨⟨(m.bitC 58 0 (by decide)), (m.bitC 58 1 (by decide))⟩, ⟨(m.bitC 58 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 58 3 (by decide)), ⟨(m.bitC 58 4 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), ⟨(m.bitC 63 0 (by decide)), (m.bitC 63 1 (by decide))⟩⟩, ⟨⟨(m.bitC 63 2 (by decide)), (m.poolC true [7, 22] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22] [32] 0 1 (by decide)), (m.poolC true [7, 55] [32] 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 62] [32] 0 1 (by decide)), ⟨(m.poolC true [19, 21] [32] 0 0 (by decide)), (m.poolC true [19, 21] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 22] [16] 0 0 (by decide)), (m.poolC true [19, 22] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [19, 37] [32] 0 1 (by decide)), (m.poolC true [19, 55] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [19, 55] [32] 0 1 (by decide)), (m.poolC true [21, 22] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22] [16] 1 0 (by decide)), (m.poolC true [21, 22] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 22] [32] 0 1 (by decide)), (m.poolC true [21, 37] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 41] [32] 0 1 (by decide)), (m.poolC true [21, 55] [16] 0 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.poolC true [21, 55] [16] 1 0 (by decide)), ⟨(m.poolC true [21, 55] [32] 0 0 (by decide)), (m.poolC true [21, 55] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 61] [16] 1 0 (by decide)), (m.poolC true [21, 61] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 25] [32] 0 1 (by decide)), (m.poolC true [22, 26] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 26] [32] 0 1 (by decide)), ⟨(m.poolC true [22, 31] [32] 0 1 (by decide)), (m.poolC true [22, 35] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 37] [32] 0 0 (by decide)), (m.poolC true [22, 37] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [22, 47] [32] 0 0 (by decide)), (m.poolC true [22, 55] [16] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 55] [16] 1 0 (by decide)), ⟨(m.poolC true [22, 55] [32] 0 0 (by decide)), (m.poolC true [22, 55] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 55] [16] 1 0 (by decide)), (m.poolC true [26, 55] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 55] [32] 0 1 (by decide)), (m.poolC true [28, 31] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [28, 55] [16] 1 0 (by decide)), ⟨(m.poolC true [31, 47] [32] 0 1 (by decide)), (m.poolC true [31, 55] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 59] [32] 0 0 (by decide)), (m.poolC true [31, 61] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [31, 62] [32] 0 1 (by decide)), (m.poolC true [35, 55] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [55, 62] [32] 0 1 (by decide)), ⟨(m.poolC true [7, 13, 22] [] 0 0 (by decide)), (m.poolC true [7, 13, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 14, 55] [] 0 0 (by decide)), (m.poolC true [7, 19, 21] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 19, 22] [] 0 0 (by decide)), (m.poolC true [7, 19, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 19, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 22] [] 0 0 (by decide)), (m.poolC true [7, 21, 28] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 21, 31] [] 0 0 (by decide)), (m.poolC true [7, 21, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 37] [] 0 0 (by decide)), (m.poolC true [7, 21, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 21, 59] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 61] [] 0 0 (by decide)), (m.poolC true [7, 21, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 22, 25] [] 0 0 (by decide)), (m.poolC true [7, 22, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 31] [] 0 0 (by decide)), (m.poolC true [7, 22, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 22, 38] [] 0 0 (by decide)), (m.poolC true [7, 22, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 61] [] 0 0 (by decide)), (m.poolC true [7, 26, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 26, 62] [] 0 0 (by decide)), (m.poolC true [7, 28, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 35] [] 0 0 (by decide)), (m.poolC true [7, 31, 37] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 31, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 59] [] 0 0 (by decide)), (m.poolC true [7, 31, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 31, 62] [] 0 0 (by decide)), (m.poolC true [7, 35, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 37, 55] [] 0 0 (by decide)), (m.poolC true [7, 38, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 55, 61] [] 0 0 (by decide)), (m.poolC true [13, 21, 22] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 21, 55] [] 0 0 (by decide)), (m.poolC true [13, 22, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 22, 55] [] 0 0 (by decide)), (m.poolC true [13, 31, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 59, 61] [] 0 0 (by decide)), ⟨(m.poolC true [14, 19, 55] [] 0 0 (by decide)), (m.poolC true [14, 21, 22] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 21, 31] [] 0 0 (by decide)), (m.poolC true [14, 21, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 22, 55] [] 0 0 (by decide)), (m.poolC true [14, 22, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 21, 22] [] 0 0 (by decide)), ⟨(m.poolC true [19, 21, 28] [] 0 0 (by decide)), (m.poolC true [19, 21, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 21, 37] [] 0 0 (by decide)), (m.poolC true [19, 21, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 21, 41] [] 0 0 (by decide)), (m.poolC true [19, 21, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [19, 21, 55] [] 0 0 (by decide)), ⟨(m.poolC true [19, 21, 61] [] 0 0 (by decide)), (m.poolC true [19, 21, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 22, 28] [] 0 0 (by decide)), (m.poolC true [19, 22, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 22, 37] [] 0 0 (by decide)), (m.poolC true [19, 22, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 22, 55] [] 0 0 (by decide)), ⟨(m.poolC true [19, 25, 31] [] 0 0 (by decide)), (m.poolC true [19, 26, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 28, 55] [] 0 0 (by decide)), (m.poolC true [19, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 35, 55] [] 0 0 (by decide)), (m.poolC true [19, 37, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [19, 38, 55] [] 0 0 (by decide)), ⟨(m.poolC true [19, 47, 61] [] 0 0 (by decide)), (m.poolC true [19, 55, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 55, 61] [] 0 0 (by decide)), (m.poolC true [19, 55, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 25] [] 0 0 (by decide)), (m.poolC true [21, 22, 28] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 22, 31] [] 0 0 (by decide)), (m.poolC true [21, 22, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 37] [] 0 0 (by decide)), (m.poolC true [21, 22, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 22, 41] [] 0 0 (by decide)), (m.poolC true [21, 22, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 47] [] 0 0 (by decide)), (m.poolC true [21, 22, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.poolC true [21, 22, 59] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 61] [] 0 0 (by decide)), (m.poolC true [21, 22, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 25, 55] [] 0 0 (by decide)), (m.poolC true [21, 25, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 26, 28] [] 0 0 (by decide)), (m.poolC true [21, 26, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 26, 55] [] 0 0 (by decide)), ⟨(m.poolC true [21, 26, 62] [] 0 0 (by decide)), (m.poolC true [21, 28, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 28, 37] [] 0 0 (by decide)), (m.poolC true [21, 28, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 28, 55] [] 0 0 (by decide)), (m.poolC true [21, 31, 38] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 55] [] 0 0 (by decide)), (m.poolC true [21, 31, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 35, 37] [] 0 0 (by decide)), (m.poolC true [21, 35, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 35, 47] [] 0 0 (by decide)), (m.poolC true [21, 35, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [21, 37, 59] [] 0 0 (by decide)), (m.poolC true [21, 37, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 38, 55] [] 0 0 (by decide)), (m.poolC true [21, 38, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 41, 55] [] 0 0 (by decide)), (m.poolC true [21, 47, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [21, 47, 59] [] 0 0 (by decide)), ⟨(m.poolC true [21, 47, 62] [] 0 0 (by decide)), (m.poolC true [21, 55, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 55, 61] [] 0 0 (by decide)), (m.poolC true [21, 55, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 59, 61] [] 0 0 (by decide)), (m.poolC true [22, 25, 26] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 25, 31] [] 0 0 (by decide)), ⟨(m.poolC true [22, 25, 37] [] 0 0 (by decide)), (m.poolC true [22, 25, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 25, 61] [] 0 0 (by decide)), (m.poolC true [22, 25, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 26, 55] [] 0 0 (by decide)), (m.poolC true [22, 26, 61] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 28, 31] [] 0 0 (by decide)), ⟨(m.poolC true [22, 28, 37] [] 0 0 (by decide)), (m.poolC true [22, 28, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 28, 59] [] 0 0 (by decide)), (m.poolC true [22, 28, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 37] [] 0 0 (by decide)), (m.poolC true [22, 31, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 31, 55] [] 0 0 (by decide)), (m.poolC true [22, 31, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 61] [] 0 0 (by decide)), (m.poolC true [22, 31, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 35, 38] [] 0 0 (by decide)), (m.poolC true [22, 35, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 37, 38] [] 0 0 (by decide)), (m.poolC true [22, 37, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 37, 61] [] 0 0 (by decide)), ⟨(m.poolC true [22, 37, 62] [] 0 0 (by decide)), (m.poolC true [22, 38, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 38, 62] [] 0 0 (by decide)), (m.poolC true [22, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 47, 55] [] 0 0 (by decide)), (m.poolC true [22, 47, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 47, 62] [] 0 0 (by decide)), ⟨(m.poolC true [22, 55, 59] [] 0 0 (by decide)), (m.poolC true [22, 55, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 55, 62] [] 0 0 (by decide)), (m.poolC true [22, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 61, 62] [] 0 0 (by decide)), (m.poolC true [25, 28, 31] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 31, 55] [] 0 0 (by decide)), ⟨(m.poolC true [25, 31, 59] [] 0 0 (by decide)), (m.poolC true [25, 35, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 55, 61] [] 0 0 (by decide)), (m.poolC true [25, 55, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 28, 55] [] 0 0 (by decide)), (m.poolC true [26, 28, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 31, 55] [] 0 0 (by decide)), (m.poolC true [26, 31, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 55, 59] [] 0 0 (by decide)), (m.poolC true [26, 55, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 55, 62] [] 0 0 (by decide)), (m.poolC true [28, 31, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 35, 55] [] 0 0 (by decide)), (m.poolC true [28, 38, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [28, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [31, 35, 47] [] 0 0 (by decide)), (m.poolC true [31, 37, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 47, 59] [] 0 0 (by decide)), (m.poolC true [31, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 55, 61] [] 0 0 (by decide)), (m.poolC true [31, 55, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 59, 61] [] 0 0 (by decide)), ⟨(m.poolC true [31, 59, 62] [] 0 0 (by decide)), (m.poolC true [35, 55, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [37, 55, 61] [] 0 0 (by decide)), (m.poolC false [5] [] 0 0 (by decide))⟩, ⟨(m.poolC false [6] [] 0 0 (by decide)), (m.poolC false [17] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [18] [] 0 0 (by decide)), ⟨(m.poolC false [20] [] 0 0 (by decide)), (m.poolC false [23] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [24] [] 0 0 (by decide)), (m.poolC false [29] [] 0 0 (by decide))⟩, ⟨(m.poolC false [30] [] 0 0 (by decide)), (m.poolC false [33] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC false [34] [] 0 0 (by decide)), (m.poolC false [39] [] 0 0 (by decide))⟩, ⟨(m.poolC false [51] [] 0 0 (by decide)), (m.poolC false [53] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [54] [] 0 0 (by decide)), (m.poolC false [57] [] 0 0 (by decide))⟩, ⟨(m.poolC false [58] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
end Cert112346
namespace Q7.Orbit112346
open Cert112346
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 11, 44, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit112346
namespace Packed112346
open Replay
def s0 := Cert112346.trie
theorem start {f : Nat → Bool} (c : Cert112346.Roots f) : Good f s0 := init c
end Packed112346
namespace Packed112346
open Replay
def a0 : List Nat := [1879216128,2952957953,9395408898,17985343491,2953023492,9395474437,17985409030,17985540103,2555188035206958122131335024648,36243148809,37316890634,39464374283,52349276172,37316956173,39464439822,52349341711,39464570896,52349472785,52349734930,234555518615963271040208915,81367350284308,151736094461973,151742536912918,362875617185815,362876690927640,433245435105305,433247582588954,433251877556251,85765933731868,156134677909533,156141120360478,367273663762463,367275274375200,437644018552865,367277421858850,437650461003811,32988838858788,94561490014245,94562026885158,314498179502119,376070830657576,340886995439657,376071367528490,376074588753963,446447627898924,393666775060525,2773092081736095757299475550254,49665052720,261155133526670056934871089,72576089493554,354085430530099,424454711644212,354084893265973,424454711578678,494823455756343,424454711185464,494832045822009,499222576205882,499223113076795,499224186818620,547606457192509,547608604741694,217721826545727,499231167189056,499231704059969,195735889154114,494838490042435,477245229797444,547615048110149,547615047716934,3426765531565534634112317198407,59868352584,67384545353,59329318986,59866189899,302264220284761723038928972,494839563456589,494839561883726,486041322950735,556412214874192,486041321377873,556412214612050,208930564182099,494840100393044,560811335454805,490439904825430,560810798059607,490437757341784,560810796486745,28725907546,30873391195,27114180700,30873587805,28724793438,28723744863,3505984024444309669313946652768,63089905761,65237389410,62014984291,62013935716,65237520485,63088726118,63087677543,292594584795459331124433000,239721723891817,257313909936234,230924556079211,230924555030636,257314983678061,239720649101422,239720648052847,257312835145840,257312834097265,222119872073842,525629111111795,543221297156212,512434433658997,512434432610422,543222907768951,525628573192312,525628572143737,543220759236730,543220758188155,508027796164732,244120844341373,239722258862206,270509660278911,244120306421888,244120305373313,525630184984706,521231599505539,552019000922244,525629646016645,552017925083270,516824963059847,261715178131592,538825934344329,538825933295754,543223979806859,534419296850060,560818852565133,556420268920974,556420268658831,556420267085968,560818315432081,560818313597074,4269656555241574558,34979242522277552033954,3208861485626584720714412495011,215354408777781021729365785292040474795,20528195457360912330743274997354668,2911758289621937579575088746669,2911835669138642349454229213358,34978215626779613565105,23691013249843507026472080642216115,29207769246965556232466556389691572,2377131425383591417018923258065,104431194322,17217476687908117191997851426041917708699013349,362874539479270,2674189863680302089873295479016,769333376470385717470407928037492553817331235311358349,100672967055,309522645737439282723754384,37782409059734381924754,18499340400146930690436150448132500,6204260391852539478499448547490897099065019577305010573753,2990750805542605243,2317705461743416059209805173187,376070289691076,18986593616535208299434119370183110,19230042003677864501925362351018439,2515784337298990780204526703049,18986593602028098464058569273709003,19230042003676093614494286234063308,20690375497559374335491564578771410,1377628530060513235544684797722088359137749,282916831819871849322549721,28272963879486191688230927230291519685840792144938290408760171283835163135]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 24034839005619302874006654373364923538460795142641253419413914401576991299075475105589263340241095568732938814650479096934652761625378287311534431021761222079174104155350599706200770611395304902336681017169063453989853339157922367211965428416759704792611622989780792897460737463073529705932359923703168183400915742252442342483610667797027716703963112222752588018514587627510893379590511817436338291271600346260843231598934794430816612479205187578904123418280126782745409362466271408963276685035443803387500652965434330963364217015921178344994581178056188193142222216328390359278517833630270021193940678046427948701023464504102161407747758509058322171489266052703038529530848303693881652464967804105106157668870447173459553964421759640198658331243277822357399028120329681161592217102848457549134284854488740092677338431988323244992398248852370509595506035379663899044281452031522568669955180953307430331121049442785452965668017595631822227484475300890853192271397564029251191279853690188600645626424334856127846660082116189539660114559809680794176396771873084638309392366741807677148368216658636736802814161536757723299384999428551343122124969917408834989284276258579102322491061243527358737076149544908660129390226307244364807570311474756854784600373096798192936967221114298906274522558655474701347272531504993172661083031112143656015068903584359323563216341256661193581903494133345657447608562384001891750924016263161076950589420998148931880332751706118591822864047635412378498627163298233979484803585621938843769491224934827540896579410311197920803475422355677773146016562481686898833534351641296159033836340658230305302735498363367554447057522410962380649911288272684711009477930445284911420636604028737311159089100695157104307481581166624042554781976359517729563729171805613627250055316719465207922859104052316598815922934890304172606715668732187118218663968037357402225898213533893788265300020986087858728614876486238911520626092074077217789396749230141291192324011319704997083743183664778139612858635515669125282721588614816305553139097098734847171663195083426152063251300665631188439303981763846377377361038351694167537921012584482405460718732409992648992305919126114464903039191965877462264181655016466529716712231325377490137567628366292385306628462695009900919436065772132552282721739944841069968721175910565077430594505903200856898618689206806402459713099162487535521622059449759897299597682544425211705053208647617233251673027518044476562051079675756892213323986909727561881402656420451898413944626113119260174190036705331302152597824612124885801982713622261388712814633425045174031332178279121433149085847617869608637780442018314535988902802866506385179580537584687160624056703762072608287396775171054210656205507267747860541427134133213009461685532300163526632617392635594173664364951426700624149075363752284902348344110417081910677086778615445047787907432674090599394760472059676252043026087330616595709693710103169845641324678086199721866592001529684851593845577130384360184345319454624793429820892177214843895247652721119890114988482464440068891844280671750645834437923025776675841569861475938413837924286858959786744538965904725536072269684002201015262224153151447076146314169954215876346280091690313890733478993237024729249484019420747105067531846832903097811593956336364227156860676099158417588704386508610881787996067932037122926291380081213097976948868233258161875256102229428625644055319801402844922614331227182239577027729346919902920694637508165634)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [6204260391852539478504765459899902643919213320151779021545,358453945340652,4197796909267751673,216683068509422795756713332116247745275,2961275895916295804570337252095,106578547606,79197344663,2495977296375276779626302706584,275660325044810118420927386,718442427421379870176694035065149887689522349329388465,2050271725121960331562876933042,1306843150708513443695877634346462190048187,909324215984344623564147311856934508106692,688487121766447387839489260019364322788090664926548936,4197796909268079561,754362849556187005104272774163196418200805981722022911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6320598896853817972251914671883242449115730000271350152205361688665174738883195815055519804153070452015368418238691522658040128287287481988944260348443941039773913826356487420376017829983440467509735045233170256927541753384201634091495074203057886778968337801790050337688823674743271012426630194841985011967092907526667345022363300289645577607993222709003485458331634732686365192963305003579715509549662534713703204832495311552089272926397005907672300566648016888357631576075027740587283742657384590237383241051334120400157358193528554548019623794430974526569405256944656399707668387962702171595623366611253634388771264042967262171998656921921650174035378385432579935329218602863544903808052220047642544272736840181537497470940428541426991923155533595533107945696041541958309916286390745733246416652932118478519758765116958386406237523158355194361297976389982217066582585046466722609331617495610067112709116395650082705723060505269435235322355924190597988056831068982054670719053383759158351937287746603937159881391329895593345061000498409297251424722970405237000046781938728956932286070141242871057783996630597002024872941148742315971229188254696575853906592856653097467648599170652588017887790563980842194312314531447916117907540267611261247448011071927858382745722732640411371523174441625041736512610740192100502195658326671434198309696039687666165173311636455386782772300746512252135607498736392033991370105457757987037033572401891444984879567254812380134423336646150484050425612211114988921726376812293665832179024595678149540485585370626503135997517767055133546855179104450448913873392257569791401016809773492242910117467905222930668228342783087410003927298375523385904147673728832001751641194395592570789325728154173158999494842064865740666223756862059693960855074908853255370401959963313706533798215507420356519865614440352189346989835705178021244737120998900857755115061294213107811643354731161048096010367561548093320485050789819380330666587014236018739131078599489242427982722298150174113937004444925561140554775955431910897120325751924242906488801921095172333744645333362224416078146841975928227101277127619237622343506209185309262398558798808147774602549429914114359850924784827112399078958776574144313370444616694015786898595011273217365753623087856127211382517226566435052301733149037408297163788342673079426510927972820278840529693761778222367927917758057611219724337040903847136752919795568884451109809286398912028013211732252442860225680206848790607678706669732373403373332325373166439525868920697322297124094407964691414487858479495894678036820944600529187320130899330033428701585290868292170082490469742834809606779827814691363691783710184910494139156686096419073554793998218126492200269839942200581615403393954424073353803425843979541116632733154019325)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4630230444090430528,97988940866,702417250936701974988209596621947532743750,4341982441927709797,26449272380167453095670386950083688,4341982469310223598,19230041938393656471125609018856692,278078619405901543846155509,281705396864745431370274038,309522350535468908751492361,86601688968114580131137636087935479881846007076248,4341929665369576860,3386814684002162077,3872370745887289523449387750842,104970098107,97990776252,1241469719571073368648312269839786577270225,2258213009544543333983670605266,18661540254645332536149021199668695,2278020050173055139873857770970,2307795899161452429661767341531,278078619405901543843272156,4611965324179248605,243268277779151964737862000715972941280,103894128097,523413172360675,3152887014432806373,157532016840907841723791278501931619816,2258205755546849496736717968875,435410631366124,275660472618762708097340909,286549069136639392548820462,179465171484630738680352294095171163631,3441134982770562545,158861732089903101687927846160299005426,83314023989678707182496591080804185884898111034869,288958951782433206418216438,288958951782422203782600183,48011908898537643197211459432626363012370045705479719217501695]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4463178010557097176716296041964046538030300285033916567332126072218297230852889963142703284916253618864648518547191009743031884725556493120663636497770020114426593139188329818313902212367808502039463527737644158420288425318698047813912402992449731272171006445292057141375676387389642920554216485401107241239502023022710411854936296043658763972805881100901152450517409257160305390971283495493919486726769999153748276500795517561452820688065480561587194342662426931709734965832168712317158980191062597731501939055684830187015044974018033245890115312694497143240615888563003377177246662444985460305447691867850159759643172220102569331893736115322767918804740012330031584887993831518662412026833834261531623952508279291320061670404258089448710549970849965047116607331168216827257250245868716467145047262045348943003228185079279883719067415833202531127580364187165874673225678104854645453378932952219478971876029860813809354822714109069846699164557370735073197292393641440623126387143203253422292804195493624837492267279475933833666266129050409767770160987593253064711828349054192098333468010252951371285673688613509229749514107048471769018340479053953028369058479962915331448636144290872121300378167695550934019123625024328828076648546140723462058072356798153253028619998117676548096046393255238661420966806806594080857259411850790012632855143430245727929515700269166585315615254273998867780418438438312503762359131797697982353604528584752673412189346390914930041191961818470126752592951020128161886876311589676598377951423757529725867963043181878178858510860526082065433659865617586716177731167889752759129185052710536421375649179303512182595125904282296504420611145545263405872528199055563957191542772786789770947744456260927919628603531364730245212031563053050804971065091972457255172841053672881528838936177667399568407602616512095674063827644816069118599652689012372124001886296437843919234734650499895305086730607840387195980332708896202503045138223608454676496580402940655597519308908567986777679030579744688164456342470740133222051706050206185341468979393367002751260888579792850383316849106718292347943549125176299520257642597771102806565725115689435059458666929866825460719219484478700726678971906649245867678773037344387358907682241672030241153596868780986883735853818087461295422222289018797253132633833347663910871359353249855650110594617070229234426286991860573578712975149021081125842224340747465507049801049053284520080036454388181068213965102887655731158840093828549718122700814089872918198902905808034929427410877483479227097734608595055350392767053937833673733323794700142956035936295016070621562491012676386277446929191033408173510892670931330480449363495390126838684196262821507509702793916515115289953199234399318319327796539487445368444332999062515171736104771320559843625102080439574592483505554004788313784417179398453966299507239007747719117156270580)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [159526751795442604761529551231509894691,3188933410080265816,3822882163258920475900126631518,307873188058760,18986593605655171070807636150654601,26449361537237723854957392355858058,534410704852670,35863695190779212502719,2367172286364065868152963143412,2377131425383591417020265436917,2377131425383591373002214905593,442042602002263,186922614495064,468434102687577,68175895566170,402461794342747,402463941957468,472832686135133,68176969307998,345288263440223,411259498239840,9933264739,10470135653,11543877479,44297197416,44834068329,45907810154,48055293804,18524247917,19061118831,52888180592,53425051505,455252849825650,516825500981107,186939257493364,472847183615861,534419834771318,472846644647799,151546596627328292071327181376926816120,19472866352979562490955593259587454,2522255496943146879,5811911600008321470222735281232895890652593500853423019928,24664519406513628829868399090112410,250275686593873725241366427,155534523954084314767434090511585187746,3567081821917321123,4594082886392420260,3386805885761656741,106699789645098639261904959762403296066108150683562,2278051486080783607559612766125,81882421167,2901866861222343975264251549616,47611130643739039310230295568665561123363104958195453237368789,275661653282434414420301782,5811905596159550697049596626568896336917098966259476961247,2545511824531678258706755098592,2545511824531678252102169139169,2347409980418512540864501389282,2347409978203678070578088220647,104432113640,609855794268313999237845117273763951613931,47611204347196823338253690120189681443295154161730947861944311,390030382576792205434577362281868540846984675337204855000202188796,2426649026955006584034422691839]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 14652061997051300984786826965392974125327805201393740217587324896736084838027361110603813863104580853530031969942870266733122271404145292523303337989478337620748840727376899085811716785190191758461981993353365137063755771906907910381535101060486153945781179834463284134259044805267970393671546612654626937188495173293157434098001667064940999585957694616172935997260596306052243144579293564302941633700057010597612920114699635431418537080223791761143259180564666926202776453970053343554071115882181429807359485629709147434920138520617593354116068956033184342707260063948066234726483704841905920800520928750575611618399867275462044761832448297204205612765957530577056063350274818890885040691991573790729244303123284619188717320286992535763612011225703690763981136101388615310342514487050609022629049117947731430917051198849149102261955101921722869412894745941923103823713312995305863736056940631795399496737071251935570250247107127983261724209106108005636405477321090367470660375364012515251372317845410960691621011350367362895304213020022076266333999318848441709296928712596109926683627378340811427014376266612740540153519740926524400220636293709997479127084714448209347715566906691806901092442596260038433315228171937511461747851547632651621566401235614515263485163791010566106906728311424226918944867239471641800558368870756482478713430542654806709965650347457491225606149297067825957350350524763183335471893437014539007499737296881978662243331782935202553089335403306471426735258456608422489913275868537593981419902827117989562988479626530077553289289219176441017076866515961546165059130147148110716927637028436670649143674559386072531791376538208650021936286843794654233834905322061648854426743517539070602899074372899794611136413340757259820341506128318877380660721863844914534033053046992146132352470995167900368438674376421919116906306272331691097274896470084961583919958707820451549729095233105690763573948308206879134208917143611256046394231692493873488903846121806135160986100824779673619058387116575127317328011503332426164371247555050564315954068248489898741515013597618859731050600757755697710529316523409255730879622905737862950024773866344677094231649849133505928889606948185893577904954200147010568879894407384928652359744556759437432936742167851821334186674323242778791365219758954827863083661946141252435795493767157440284031567933410060789158716933668258078155272885717186424957242559805548315138951582887503192329515794850986757694578696666460220938555739999115941720693158196954533526937038632280248489872602339373783955314668836311787914378881762740533934198566424545004114722161831773777225807944425547154639292488455936358362992337941014267233320623654735268137385147512239251325352337926125336785982355379142653603250794371091399025048723895929619122724329306977688591691332367319677636586126718118263966829016521777241520343240814499151699410601284538079974113334332637317080505761754478552453357333195428938889435632539241221010779273563192558832)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [103895177240,87789049881,3238572046569433847311991183386,555407290543625369102217239186142711126043,86969517541131450353418332011769542406635752495334,2911835669138642349454228920551,3152887004767197416,278082456887174595336444137,278082309223018056953141482,104431065331,3020697013079051043766211385589,2357255467865785015643573819638,3747425926718462200,609853796125914654684709537496210761521401,375213409300807152648491128729583482587954320997559326424227551492,3747430324764973318,2545491270726403160798047639816,4269863284366645513,19230042003675797926036190818507020,326421482892980178360178958,286549069713170507958982928,290177471097986838151272722,2317654684792650665954164939083,2070084810527720861452074162508,718444620075526983083089624133532956559673298127657419,106700191319849736115400646340887289634900017912268,19473460636742380437746900469586385,4594197220837759443,391726944347363722351876571,275659882268785977150773728,1167418288528176305625213856280876585815672092405864937,2377133834822506478569727105515,2377133834822434414351771605488,288958951782433206418512369,214005255602195453924481523,2377126589090017152548277066228,27451980080101277276663,29694547082289489932958753247173113,5308214436298524294645810433796646794081409535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 332821795745657638277815299554246234481982407862177374150537407281776437975852532723633007009296161578336887632510797994643654620758356639508204820426700710611631755574408652804131541445073432050720986791716323959123006529376733168556183219163751563196759072660500585913523100903829748047948137293842743768923022453905851260965772586882121116190025268414300965506917698724466649385729411967398604068113923115496435279038533649388504589800781349816831416154615803521936696042040135184534576223989358375657097221929313443232904076071197518847130548217530336993448838731972464355640396389502231345180764544705000109836960119812673081544509217895162322356347768521781550873849856575500398282141720537886146550322442472579110196309885687947628386853014231432099821033879645615089253373623896589753572431542376095578530189608524170834407248069334767274782548302783565188157724461689826735040907599112709691044128985889956712273039448474803303459724917022288113416965116045930823266171993423511533176248343020242371355749012076872186275670141333499652318564813423190245322326317112828555865170600581633663073057394937443447524739623788608819439618723641718963585228458999757155328961781190404476120055476060690195771649004390699070082702528849549852469068936919773387720245225660151236987888937015458736021338509699368496137551667656424455502572422285015692247519267558771860369725937518488768445380412624133916846505493029574540511997929399656199314414667855352729091381489689301598814207211207432775205434956450115918154572848653074613710099019756198439305419968945272252002037473741744531526045883799536237159588726857375838749644465407618309330018126183013702201107037138000608334522846145160837239293623607577760635670344508207573884087646398276098799526800044902605554528769558405830378899712030161272849153569322754449333097345542934459348645376353477967370789947991832445068845865264129820651512731409462037760904318712902751440362866990128522702190135733074128686409514727006972577715948386932546302193890080691759635032897331949228985190270781278858573617153055542692481610297548089948427882892175626333157801485116416664867358325682393117461755793502572680449741680795188008816419190841653610715809231826514780035435816804128311091490918570986508351019439531112821928562018823138440819430906706166300255670995919993932513390019680203509350523162289258967958932364275931123288753277643869207513587082579726753490926138380470859932451826383500773372442017158448481958038089557804802262886255635917345397691830348907694290352120970831861037398252034850059514171604183594268504622152023726287556211004610323711452959879498399539717068634807096560959177679838919514046389157581831347882927845626589726781744667138263021289618743725731681430782285427755634396575072059393270437831247777572655472084640213571614793646682801614909452532478121981)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1268726199370357560950938387813147733989892,3228787004822503899091632855557,26450569896090166683227839615146503,33945594343604110989833,33945143970420923505163,217135900131117782977651427899182806384039152110363956419650449802743213627948,217135568820254202528929836230433160711721524833044949592953157275265930795647,4486097635643103873,36750111824589304535683,3614905818512189450881324948102,141042892464183272057042657454501232150277494479500,2522255505534130829,275664162039641641921354382,3614922747901423133505069587089,29207858387111308275096892048906898,249064399356797492318771859,136925575451531962354390578492117588628,3224685097954548385,3624976175902854167255290682036,1241469054469772750663893137114543483427573,275664457061316265708526333,98525616895,609859782276839714680386546416454539221762,2258237184075844306140561382152,104433425161,18499251263627513042694284537797387,2020532149369072577114119084813,216682824853192305689905087688026069779,394126199740733561737026326,10259399152088188513406534793015339731176790819,7984630574399708255320646981783944372896897852,2387001091789419600209000930110,3441161378564283199,682515426656225295016125525651478813244193704242518889,246646253002008618307033962,246646253002008615887182699,288958951854499596549299052,2367194048947334371534910790509,249064399717085462508411758,2040335559088055042522603821938,3711405942435421046,14452472824792808953736239370817725399116618621,304685909243114665285393278,3852592719478826588498422864769,355453560615434433665964936,106578484105,97988549514,609858453048824120306033383259144164875148,34978161647371866676110,609855794268313996819993442015708583173008,9087559495391336529457253513862036,249068089192000993985108888,394139039395270574194563994,10259290249102295932750965157961294840300968863,73780429979631086464286838059188755363,2327608987223111764994933660615,521231595281352,4233491413948603339,256549603938375400917295714581443845071,7185027594025237745043353578778150421359145156939903802331,1600805904872586861978586115903563202894816,2495979712897777409545335380963,1279536144666468447167608929266485353946094,47209445247359387065666818623332106447134645897956191234071543,156200922804018260189172092473487629308,226182709323382219756021356120734011279766964642756750877945627338953947519999]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8765824412667153630266422757173578686857393840794989491942670809981016749349189538185221930599959640876021937416118482082301336395853567696646373785316269163512255923418199104381069884117723033780836748036689509410437559732397938985443207343507100309090246130568653905068033423036488910250920072680048923622889066375909028348863405763906869830118831299103597263888848685952469557983833318083390959285546442356491018811389408152698985897575369256649753372764524465461256935209089140310343527689693761879683015170930151827923604599457218848829597003234244532075078804947812337458201739203300573124919855966101196054246796238868976964987343289250014952704673800977188557705624467209907837203355436470406604232841455874094847880353954406089117568441252048932971205306977670670026959991524728183868244767313983119182120650704565230985726286883186044167546400645156863732456783549477461804173480182829181637050485940165414690948292395542020184714972093958385034268711639500099758049377707226204183960967211954961836928387304133347668190800667329321020143878171846657094886318277724735019412469856494076975741471653750835235094027294643341570903778457144356495436909339574621239177437615125836619688231367462952603372073754921076890100824763651947316289150569869427226883124475591244888499338462262846519799999814249969518610585858975357365975493321090225256827558873923009889413380601911129370020828362314835192954560022254041958882696183509434987927478854320688629531072290339695598085932327017034064145679676495617241347360093430917585264858312702363771306788869321372801731440004501354798684229343463744865468540565225919477424982867359041663739715267110496066300407698135858418657545702703200504279746923260409541337646320778412024239445198245270810021067134484768753466699298839579114631058566151651143296800595336484206222466846439771523177300729885951935049857561051873401592919729647873319915565512085842023037271887867670535459573465336765707769208797834652285452209329742629136378419798713706960409680777447862884321025562027910647312448213851069346431099645313193992616264869117833831137964913852389843128254358392721822905326100190674717324511268724805178469077420119190623775953131771230343099288226325328509900155123530848080470946883560871067052372955114191624904668695103964222705633215512676338719771572564015138345717081189031675070861029681090734718657342978371961945014193974641103109682211592225457734472646913547051937225367688514791595773020838738318556676881283507482858446140270220642391129562226628533343340982198777354333500003060542305587583500427712336396601731336548730495205247680785361523781153079080584234884715311057261721265918020234491528698870870539772712282320017482620408099407175018721260100771941691433575782370571765576933293727831972751066137946550697636675695937193817372624559936035203313297460626808251054335704309721226068779370434926390122076109369283179633404453391351015955900)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [386739373731869008542663792204438217856209969989619131598773591125,1285062420688432366747093426460490619690076,74445774203715785483445623341852367965,86239079194252916569044236965959890446543072959653,2134407205845529389337304742842809827204268,284127085985065208052686002,275661653282441019546574003,2891911354146176302836537760948,2278062367299774973199473908917,2347418446441529126164428528824,108189097145,80271875259,577186688658095838698851144396364826483901,8600751886637446860951947336391872,196071271692399347427997306682967596234,2327602934329133450788622146769,47611302441894754700761157550698151962883869680723360782490937,278078619405901543841930554,278078619405890515439656251,34682905521627749260608,284131217713598311087381855,29694626314079519598006960788020576,5811926567614105798432758490134938365041933443123947871678,602314532233636624602685440277656695976289321894815956550508781018,2712583504583686599048181527664589664420073118562341307685180141664162409585122815]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 14192030761089684385599997221026700872734319623338482256226056267851419372266906644001849845550742180286800700462420410698085837276348214138979882095982192082816561896967435580805005226713890687974076623227283146324573517966652926953381734232195887469805052398727334232070221763403603556036937756789336968501148508709007361919840328223348259142738886440395335204846663527335526646637089536553415721029766705548012756111260991779380469900647394844817662235045263635699180164969484886364421077382936708949014032867401551271269613525281674368125936963232609637486233317414925150905746479299407770669077368293500107520322081532968004466003590760390800453107675985390252921973117600429309262680385078459158594152087836388433060883468784711578754319301066983382003855828903479441762919342418898617938636622745477988270037291632768518728560325502962447584424140120054049204641078679534654120564783866383225148150215203368456492605916313243116173771694911483293338552160475842639699803556440722382488721383734529622630261246357011068570735888411739953861123046865585997658672161247001537223754057189822444535751797222142811621507480054888306593780000086542429006415508467876921327936244109785723667442691841147604038553027817953633880819272292674652634194732290909371970100248217269658952901639493864021987760971430397616079218514433650926740161356762335781532211227974235624547194398486168031718966732137120084943889260087346875505445112058841835285952756539038356904084909488943224489904905121422493855120215274063420459796758296218628863446866345893406852697576454066106785446000431496979929632705510584532814505809534256340742532151946283702293700635876479220588781942108583143103330002889925799766932939428953473830973594422623290006741415203486183029073255390137763114698387587842140643560247219742981570999372861475001846743588216244630636233565479307287678370301149096240245670909162549383466857226834989344503629015628112153076207980276314363764088854842195027348405340164673584278206516896429484662381142700743232500622079350651012151878151627382848283295407218196660135540177461592223776759185539620159088771075039437111749566583682901179006273342685501573977441619327890119970489142051726631331248916642185552985378472631249912171430773684878503994086461963340194312423083889471365829105108139529334639539648901156498356876934091984994903953715035136502962594933944218076896997055519327294098982159495417131880221859850707194808557953668633314944341772095592696029463392598058393590071734571169599250074838935058480855375126077780474221030265643745231559711508316129173749667440729604963655472765486091749768805199583396804643229242623077541493297794296103074364649990356948187439077848476713111983200412284569169396841430005589530359505066769575399603543938087223221199232476321559747214233308157)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2901859605011005062282725367323,86604454603585642298704164599951324811235637436024,9087559495390598587636711092788858,98525486715,9006429856976729847761464507637373,2911835675042609272553567493758,259218526901306290442585320904798314116,109265198728,97988746889,3614913067639384100624620920458,609858453048824120306328603235111695359627,2258216636322002177879248608908,284131217659546318659821198,85873391449246884952787038303994665203675281334025,2367219438898717858919283367691,1600847115403477742498282738662646989725452,13114139572700570309386418431814512145394310931,85873391449246884952787038302665905124427833712561,198074039095185653178039909077661949903,284131217875719100773605330,90989182561160574540746432735254767222872811610092,6106180678333561318592804104247673510394646918870798278655]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2939624990340183606398149032978239130362636328152930871604240153810599286783308885648847879235829201929492836505877501368974527676163985015945696476785270160047025736670983372621693886487407020926525580545515365730718824235972253944824419268441365221253992796030026152742642982534063355096916190409450462290446261260382333651503087468968996065350279917010316835441101367649522293089536923427966117251037744218053766043285747254483850130230285142431496047771263619675343264491106682525579486923518718337511682788307889112731868995045655291464088026454017306602315446147798309128917268677138680018633963496706278001556392810182282074817936925343794149528650137845757608324494451055409852156484019777019967454686690136110930147857400083946808869922364190000219019936197691802420488636948348183762359216992522728687389733403983707139864431670785396463704862232662262557679428446714356237541620616485814377949377588327469671616812257198488464825056137949778079199560346798220916276012843691746585630896124578766034233892931070497090180037586441120016362201383803352833173478878294768943344178957576749938884752157095705373284425639962463819264215191510323314890057215003455485633933105533402477239294866455369435533385466102813463805306949734503250769061037317863455523911453349652942873073764331741357355738114069934472790546405240786978457916763263786827962870135684337924528850704174731386289957830287738148441573753786952793234250355479250171621425030647598178790448341945547193106337898528800280673850847127371578870671453511784867167216230484156072182077004907998362875974000235385396046144355819619387378490085386393685869508917078441264050379304783601854084233228712282895794868645010619891782798116940124317502213173590683762918857714138025043408366791641159425708117738625686737082079533114714797254469070462010043065528713687794589469455664385149251614955324010189164861024476085228954567890257172296915915923962747966347782817326338762683239186394494810234077394399318126147234774661609486385727208511891615556982231231086107173259656463826328313685243200021873228017521431390720767049573730395986255398597364057675130604866555639020541330527114414589777024558076750668963633176385222036434790844486267398058374364058377549010557493321703925688775017053624768884948859310335280557768279801531037287482488753607838170702835444368627094810918353998380631952940532070697470470385920935229011219042179030559301503725881662259370620262952240009313639437876462473621917661873466595366966278460938339331376598860723755731429556884392472992111703016352627786642265878666706372542636781140172936612116903670502970219374869163800872456074852479293747250492281213859212806067068029389852895203974591542867772875790245702014307734509736145166606676840983349366270830456351285255020746340)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [278083342348915543128907846,288967216500309357935173703,2456362005897159076624104431689,1600847115403329074831298776423901470924887,288967216482246573935534208,2377097569261617413733030011060,20852694170120965149886244079476919,3170782656559620280,10482591729644395135838261511555896621634265439,2951538012755684812585000345956,198069819868714380597589480699578360168,2367219437570534260204879683945,227303882537972505465168236,10482591729644395135838268300264033089177887093,360275537876862102648889718,3422839082438599051,5762865747986272104720231774485765234897809951832669397454,3423047990721749468,5762865747986272104720231774525384152301789137834639467004,3228719305419759702983657595391]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 62507489490939624565792754510626321445261409320680891223609111207143468612802422921321059634786688665400118665201889926234412023940777925194555018877774761177509832551657742542652596410356818118003448498649702958051566516753969233730901582498348713524666539610868331088478278466347241553502706027398321604707105487452906226887698793161021129935938813222091772692434903676114111065329503265583585730298671466684723799253135622011932407964608496832642941451849530973216419482730602888387795419273001012544389948035588286399089141995410276221179900291611220019764491491985836288111072790656156797528690355510069581706770198557837846936683742045309744891370982148157377795293315125569626050229455857622270213848163381894529401874767944426518001208585791991276743626847531643140034934843086670971504025573565903001726278557516242359067563333034221159064314242897133924717780008604142399478906668795728023134287982926520039818618546874943795594125330120232146353849390728694878681352090926808997521747159931546442354668486027446198906489639531832470663468138042794320463238693959058381657537915413645395859233747727179493684361071784937630876812635312192848440960232065507127604813962643714737267574956207565719582095920243714061246999328396714552047967838723729334017330177170198442202203380102526902061058038613226271146326032297794397410525694373601309214395707312800988452536636339993278484675041840256511130164650228309378101817008110478991956108418404784256967907736064734639644772099880019963968010887659802492931262343075477430407466940123850519683613590718666262753844739599106400275451673444003314987973538598073309400021543317845617243834281592160931538681575087692672213849509451767167566101220754577641992946472439729634737000968301482418414129473299286272446236643134751965776191883745528723100175162732740021873682608721927229945311311683175663936456378677345331683055983946000953483676088763709098901056647985068896925523386999983242799209874064415864696664060085194030697088809496305658642728722729226220172324904509796549810285886115747249670610792779821367831098956141734120763296485461141049417775491999843217288431109084783060300207612223542946860727427057220719004688893958734020874244644538451111386904744358591684649064584680383888596343723984950498501794793910391982578267135275755792553378975133404283843122188471530036167898498259986339515571633137612755313998448877106817022323073488984866328236149095801001649799026416227067326834759611354467801191147486143377586405988881127432691251765476181984188266040282304611506868489048801725000908601745377517996923188765414906271762633923618310634552264555795470624831352066939750993954790490951023202505448400005614842353008750161627061747411025844946097161398858845662177525841793904706865671678713093648560124878760165212970738818910029501579704)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [216683555624060030024806377226223788550,4030870601101310905871175328332,24664519370245854277467123671802445,275660472618756102971073102,19067723238024262508014627598869072,85873391449246884952787038303109221457347944489626,360669076693670,256550253015164507137975257141448090344,194741151211165919047948228838412067562,225277862756841095203869537593480729984694434891504178931470832499425633608446,74445611944407519181185792568124154631,35274408492440465416969,4341995669892899594,31317090324508715932287074533876491,31317139846954254767301609076794124,5762865747986272104722894205928648951800218305420663694224,288967954964547457935451025,9465395935210481819702684471098084955057878636781366387660,106044040143,4995971336411870972404928971052314113631003602,10615748237405846534041098705050405627526063061,480534540134020629072235480086858341442746699112565303558378955736,3671996124638984895969852503227012715209815067582151923447393287248458662740019762362388291455882542136548357924207141887]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 100934345970672212156036345219882491113766526281018740388470728012501322102041916176355170997937548750510892345997542207339920716336879865168706796651900910785567551051484145132785687234311174807552143958447229329958560675546772425486578520422664116553276916240763821694985224913881562942625339019193613404162730316075575340174412429094489029517992847734093240239923883057937916099630450531225400007296652791123061891991750644282070618406645259557435708763638665446472288926479929853862721187044201851545979044368994732718879906383887957725672736398155496659845127107530122082012504875321183998161673091693984341696184132864444505969409756188989550185847202033693078375887887728430676938309596736577857135122782776901091435414336910670324114504755856893342580696694340508611248432216366995065951155325385901542657979535404752444915428527957196889440962444617242086724402864549257260422054414163977678885221176335836586302951213491264029859288170013624488832050215046929336290840358566104677116299132689639674764460004448245279837112182250041849446889712126143877694971841942709854639134857904123080080401519840677012376959198194835494867421562889663355559722468443542852350837610734724252605012773232959584253941129873781198015743299070170268872305401663509384138569407346730456084290576700054485693122356048495186656237663231540008181461435733464629245454210206237161375839885317615489848043413270360372164975149457545730573785773432150452884373273254526557512875971453213008743052187601704113883509396257420146931615364715865670719627456744795482148549007497256974879389786760012550570482297274845523404542572665379813600455724752284253998125158547204264696687850256547912979040300135280513624891596605488330234701947267036670873045603601205465871340588930027715133860157151847401795326345209843270003175233568667428045197230537555100037807616765596546866545936202033363316162770357951228254709670706863082862643882580985087358715392492546713720542136488480853639226826603260123029980246018982316135736222125822293589993627956979312360261878569692172694591349921978256853235465497652261259113693565604226183500625724192371368727796918414267944396907518538459144612657840221464268864632841592886535710049201882756661562605148448958729466282735883314707796966480677396457102428252950731429717414854572827370465990339675967724842634325802413421426463411512824811635111897582612808318994445184056086410059114345208345888135881640753709478173202711817487148567289556266781063219606526650512169764143996891500676344564911315013279059826164867707709723704634473649053620617528166084469065870791989460743756940207532863448585527277140911411338840839735268705037348053121207519787500394483156705580362686576551179384346728759359798582376784057122491487122137997355658794220810998236737524934303370745933226574845)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [34683481982389180671026,35274408492397511287903,2327608982943250771373361439982,243267791001425445308680648020628808947,87788201205,2961275895916295804570336175350,85873391449246884952787038302665652898659445220755,620745494623781922526609556615109063943638,703474822752230481533231417775440865666750488774026746,47209518875998518665937177809832618362986717335090684459591167]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 43937836408547789767848894287638708662586996882688671558560531947714369944642173298738960451840893829748174339537452304332831036974700177257470946439572312229246891212403194860339377380395386502444009899457451895786573758691417435295330105649212845133245991832231864765722274263504365000016441085907968936887391983627872032652612677138750195267710508302268062008761220765646541712582293475691189240956757952266105914361341075625891143673140882981533597319780550509432282035939320450639653573970637584948346182843868636734099819616891798426366793265911372654998687759437606016916379258410596025407107029955243438206174732464747886233250108353859687401241602306013177355579425415460441295694415243613186035977294640287944384283957872119906518027232544328538128389452973842053319582485195835687117766800506585012138438398334828767579729557571105668614601212642149684879905056496643027837722529182791101308950589013631405004495400691402772684140751362040783529426851120264759392885093526590371973797927652534389953287441517754422413170041371966087189911442264624682807277034422715358143064692673708608915106512880477310112442042076282692187386070596006730212065445930843689584501862661231757020685476220768114216111366844964297867320091688832276797117549813144727511371163167623835314094277627265512634038477126600711120180956192190836141868984138636112700264722578269183966024333974006123490750484530042777979940968447246213354899881551363402851322751595660678635037332025587418948376579104444790031306237104788374005207127005160285045676927221404883018427565138411534968859746988630657097452166581641227010501980915979281897948138198791402338080856416811818044372561753351673315337650942585316712940999871126872773342500624466374213896658987579045828447733349907075785867620176390746150711927483278097010750122052769577426404251652109866986093873250246824096548529080123788729567549030735300545722093445454955687770004763508145340444413945130695601650330575263481408014067606418968337265505557796089672173215967326620690823425026919244359933819065673258778718352302935388543472603638709209663134924374577526837397381275526348891116737802990124714135713305868921195650983656006242000406852399659453322440959758641716967704103222800389830167186801238662783350198196075311568987146101693774474378253107675217431707857324620178126744194844895619533959706402570424584628836717189980584494569571856446818416372234375141954649996408513472109327248590077291285382843501243706601837889661464293540306944505905713301491274360685101541842692210944650193944062090447912711629582506986827663388311659651185987323565159997482476639377093336622229552711892765971516783496566793561268458280612251473888969112508986830949920474811639342705885965192560)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1279613248247606828105256532172346903340580,288961460611693621048321573,24664489688699131099089427262613031,288968250022391634489386547,33649960036470056166964,288958656688571222593971765,288958656688560222377420342,29694547078662564900162276046644792,3567095017665701433,3565399101553335854992918324796,4341929684162848317,9087599107054003576115916377138752,29207709822216597585184125604865602,2367227905069308401208009336388,24664450045603654296171729320912454,1077622530421386514909478313697509060387090780969510474,33649960036470052005452,3386849873207273037,2545494898241839900205036021326,24665470142045948398727863091045968,2367194046733634997501735380564,593522240656108942107876108265273675654750,275664605211916539431134815,141775829033565871700028924657019377839635348858469,16057788918978948000787057574524731579545429607,4728329710302628919810732862632814526316488299,286546265303549398585845358,249064399302752097230071407,8844140801881119278041329586841201,246646990889779365709031078,246646252515617659527767719,246646252515613259061470888,2367227904183306168947412739753,19392241821906425182971517419562669,83313622570815963462104149971167689129850378037123,281713366596841577845499781,715447443050202532465851119894644120216131839677605794,4558164025772222372,288967215923778228297639845,1268724209503636932886816500128738084825036,288968250112516410842687438,210802967666349238913978858712763999295047061170344749769115201518981343258588,47410386131527969313039408017777774075399283060092262869706732,1756545212519278401423839546645204840248993811125900017133855030172634309619558399]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 883518159147240831232602552266764869720239166823039738213293441187140614163247708721993239234106793377204219945095530366395473305012350823258248776877993661115949569756393652212078878554175205821218058690469462429884590725632739128454022454517132067646977827554130178579184685696785487243372933020433772138534023269377863970231875761809558884806220400749705833696563076552698626624568923462470404010263963508504469346650469806252644994004436926876137260874357682553156511999417540695314153030345385851256317846657412824827542593066898058535712652768207001404141235945844331730527752731284940762776816760952747677278777137328295111610813329617827223308470261731291412052093880207457602425742874781535504899778593285961731559344991500805710237749671364370906897260325190405422382915898298740424054607807619066479118069471042161081550128735963264844888367529918281220581844527934005289334874445852641770024842612829487521151257156876277689565315773546851725385747707848480767207816962824560283412189892449677282344260350146311686661842324945200464887610001967845827391548632250169536294358437946337366710257943903485150816863942062764502354564148366421784522898492351996598079008526368018305452540442111334345811789504177167879251151555765964749354181055951873011981128235585790432782568063835354150752816797484209784286922934890424218483737187847108327087398194875036112492486777948435948503818975990361165034369355107906901480909682049616226483355836583151937971989941911004418140369011892530433867100387640776951408003793076387356300000217854008497758900388172026665602009082022190138780544921093944011735761405791891246358681549714364132751488752952432787179391569192039160234112151336931483907407746149942798656028884417082153867889639011650564798097382783144376572420442771208186798294607319012431348133542978400974722197114333309595643788800199888545854911151391937081650316023155348334491610952495009944764625394007406209246457538508759449484221431322318720019296060850526688252668188497897450904036741859799290929634649383418496227931585226148346411670827293114796288704297747971634771500446657947996921634407861109740953828111366152617767423072460591533713762724692151703600101747505010032427346271265801913979217419629057726833681537166870006450096066304176984470404885045519108397753170189514933602956004588290512945552599887235662513061999171601008779377788248646586258971963017331773546135957003119681592068959921790946118133882605739272387117192161330334554685746453337709579878540797165788914163532398025532170362299942757293563481249235381660056835958319036334168136382352041365874534992167933639796380420827003529656633940909077519629868438427215888812612782497744676056263656980647545259258253982730656103149356898331861015317204652694591179501743440496033380217755457061219349079912592756926552255453021691101071877406730901720536766704596481582537807848)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10170119942726558039807635050958751510992955445,2456363214527776742884304398390,2020526100165019718735083644984,35273363595746747951162,3614920323850723013606147106875,10170207055677671745088962989979204269623126082,3369086192340314179,4030868183102097724024760314150,3020709111045227419707074947367,24664519331559785291903621229095208,106042009897,10348787241837780250714541983959396226995235121,682514330529997298832778836795424611586324619432470916,288967658717702389069228426,133010209118849951121995421750840037128726502615450,2307798316570279729158540470683,107796139141897619683285734256348171631652209174961,215326648709773756700962649144256450212168488440045176374283498169013750639080,500281398413544761905152796096274314667343754699451802062694820336,1238652165639111450688847000698352284922984044442776640613949703900677598322728533792779348479]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 813669780229991186098311860520212563973167852538312130218188999325693619353854822933234050725875262016199690546101466827772049932661534067023629606934298961090827959271721774758184940276395259140386397590784184923441124067602515642605968727221733625382455500134419075186616094669382764632776845894934207310958320622943717417466863236566081553431696293147046475083102826810454171952233261253882495154354433331590089475012809343632223277606739915074162454321366526402474636417574286799867570215203325127231229616284132541943219184173297248312865178206307377511159738940986578533683587080970377265848191511497010482225716553061448280777347191471655788426711638452342682331271627781664782306607478483580961632902573651664591647935808342245014168138970502963026741742560648572898854484900479264128020343793696620747004859843459992572241693431609887554396226008474568680027556087643649455840395647522698288520070541724634560770436716561099263655882936909267915760230637216049790042498645450882853213212706241847605216890974231933529984972774472391957457858446590460263990489825708692402948353922558055172788178304094213722667446810754048320291766076243853802973821780568118056195357109592406629878516818280820192079493902499298135746154023552689488742952269910102465106742915111430174138283384207459229427158621360888950810838003080121272508282543992764845556308829514366365809845525356014842947893172547106016998469499445263997840021060777204942734172347317913214085595934411492068215785944884496340270531290979960806681267330993332532533047768027681767873782366806181775693409174635648948040296131318176842981913605972842793359372712228185435826488438796724822410515126894196514162262302306574255096123465417094420879016204887273317163789069493817265917905436814962847239319286801839254634264381079668203781624655752414612122336400578470253409247641627352826232392570802578191517624983359326771497749816098536608770440730025165773428216350898698835051302205514675036276755510331379307053355536797990901121671230093819628716305077892426387874178058209800527153221015690068076768564541808380691791556790302091904268089434436409847214430375376480957699064259017776909373407518761124355012613718490750221310900129493313605813609074028297854143661006843005858343258519247088351116586220897380949042511469945360061889054124643189746842053693476751229487708652199823590309329362282845185907081525811708094516598250007045863253279263529763010133642363653826407128857155213470785051573474846106030021475270149484947691997120958579424652158513733709284208708628796871870709794292440227020295971720409631635262106413181176784147013568349043810594890133641845583921105011954407244867683859339114253552748179053214765373745051876169125645096731670456293980044019796586592052199424)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2307798316570279729158540175934,21906101760628469554414594262510143,4305819521673308748,3624822641880969147807547468366,1241469719571113041968705450556488220322438,5591157401913164443071233789618280997594414991537825032861,25532834059112305371823,5591154402546384569327679903840836010867353652688402426579,239270694807296447239606329554761394901,141770654781540969401703752341576461965195694123816,216230721620164205330883988238050730961917431130675285950544341138016699591486,1655292289323218420657315315126426575219569,3506139975875039956477483756402,715426613618566275924775452287906987301542942432734067,3747234604177075060,10661019484590245012558741452105709551328865259,33650536567599693704172,4853326880375538622126398667548604248635068978612682404992879364844536,1077619241864078766774614925635681721588280745047272447]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6614817542140726436304409081873420183381557514025837793112723717476168790736871855599946247576258919035828225486093048153544318686602237152135154198104297333019025870886442708092748325607920615217840682920520944166181620825194800908518289602273762886192626636366271256337765002556586889188407171062506846980493577602378241791628028626711374499006181557457035714351010157443545469753980432411465423933807080323691924283707237447678049414537004694099731420029453920577578666390804386135758659129893197249955304873140640230456983279823570824693070818083038343991812810188348804195131842205301787207338431345566278929799267501051421373055828490597654493691484542987497260203258349430664312786383249231535589498857510777543442945354650406812150672307943027545060854996456066073185714359681373454263447902654406609241035987537844945843573352285216854037208684198594967359766314399120828760310936565198902585182126769961793036052173828704849102041841121950161848239865080901164967533599273810746215008704868794560132273956004152216812634602486518529381030075176254171282513024683100712455904444530409221674119170855342016155580306837531594168734503140012529969130934761080431754042531890838889160684375983993754449453687338436947820742478532508615993307118616224074578282812167643126375203187181794612585334746653110705722186952314187957142832259319294458093407424022358549346609092187729669463514954634894744107783687276168371331387438687354762367640594940593962659888443310730770699490234100006970941348760752812322602527385717318460374426905751850656601015188128484323104866876125835843174086406478709631487000771240894786296321412041738636451826816069199384613398871780936949558299091582338118472106807442239569334344856259363921184195560270584013859616730466310422963390077693723526982110567974016055405018629469189332634677350447618093924589895371260530063914165549154180694880492192811362909628374192801866621289784581693325074157606368901400499436574928532019050127460966790136622470765273831424436016277855520390993804413396780543836562677348626844293171307417112187941809858090757011100728838270754139166020765638560670624765243296475135111247644816167455703698021629504748852600035746826525721894106978865885626829563642898718317521379887569510636938241596972139486650927061362490334058640804106104254527306022182143501224178221266467166592812972570007710335445740863694575288427537802208294907289718325267176686780524777953507673800210939645369091524697301019174263386391072552787431960096393615910542819826095036384174940713436904493687159320451163700924332261656625306425398969550350792759471394755004627615117452123224743993547469827789399186683053899036907531315511111893817002877368047975531198447199881929650188832613056870610454626832106189998509107274930102140797584048)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8828084327430834079245962234272906315578525367223668092020,1317726204436868046496269720624173534391424,609859782276839714684519121562500809829507,1263279692607150904668117779792751470226625,281709381883755343238311106,2367223068479505178507815595206,2307795897389267768347510353098,2377126589090017174538509626571,2347416028147168047940930645196,19230032102581600432495534665084116,19230032100159173478239274734693595,28721070659148130573905698938236124,33650104151658127863006,1089593691224837328055812381435522435377563146910870756,10170119942726395780530807314181582351707057596,3235568814672752734241536331269316165291322721905845190643958589763032,83313622570814634234108369890998063781305991212543]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 13177185175023185570219763283940491207507464539367072203713415877224821879195240818884303025597252495333665831354421405237781600506916336717958392304304106370249716421195064892487525207650143535947975856259295589593517018204660827909331988565668913747929113963129126042514512370672775140379335853846033011379301624652633560500113389475661938219706274833596678095688657742785395034891435160656259761438855664558591072507188797251610611508249929781580014575041338536717868760097205686198186234677914046064285668268831093198334119506420598938479530802066394333627194378610720790747002682417829982370715078103905212455336146092265413008223921651139872156193060179291038980650351174981734851248748998152919624445711039576933742990123814097612314997925132094005749109653973385548182586349793375883302050269925522555061862470592881430794897598231160215241667638409203051011199451533690350486893912010512686236392469426839700527322538573287294947832578585309522674451749040047567978743257451134468427980294085519591769730132601400871085192159833027313605197171890475767472305960460495295831252538064073849536321225244210549885607289028790088934551390721028082902089692586317970459358196584966634852847029457610513956939269609324056637970340266332308896249091033702996473875143300187138697666750885071978646689438298280174198054239544454702277254289945979104709816249127137301346381897204705514044310871266487187923412630573055741570702537016360734501123407003608679892067298297884651153883420435267311013526827025792513649025476598557032150787678771888721068144230229421315955454633785382084500769164160511321277085135603823946593761691811453418541872404693056080500491260902538397527158110964881121435462431154804311433097986481121707702311668750339985181407251662699565665878562070085168896639602769394420044594854094788733515700058273099099958712215456754221258160980512125291693955726381274550198909880690916212005810996160642036440810258985438465259522810616992374296098810999827365470241116936705196310487715544151694724271574515760139428696269834244519914472809286758105398826978652880715599226172123856934417246975911207966381598206719379388915238201720344122936835789159836891365955519384648695127362168478465019751327040432314949138537926168208438777136906328214522125137032554515232073866908200117087164507321255508748193702625636738480702386089153145219089934538911700400240434879512034214162370163223053996047831692827448157521098284481954390259043141210533864339510708347392757451131034348722721974777493700598304474776913335006431351041797047617249541058912463839983090023262586610592830027004822588296229377922043642490746698413647088786345924105802887803294135596912794174605672965629483921780912840419206672912701196679258578685)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2396940884306554685417334058515,95304199785,1323136817094983447838175259776955139141231,292595322719265475035246194,4269792923673079612,3747381948402020158,151546596627328292071237006027869302622,35274318350070583897951,282914322756426450675871584,95304396645,235283010730797926205661470639776673638,17306619755073958947757437091921310756407357287,715447443050202526483919431249327773042274525302140786,727420065221442596009886562250662623039719894731206530,2367194046290408681591074402179,2367151733444414436225977855882,15497533877704463636048496493277070,2367194048947334371534910762895,37488107939041946054545,2545494898241389454475827589011,33650104151658127863701,35716247605095012347798,35273309552551219605399,34978161647371866779545,34978161647363810471834,682505196100124372681557265892081622929766092546158544,2901881375416810070985812619217,160853302037763058972478033979142123482,209164976666304395184615389,1772940514882111430701169749992,1689816398838693592594933348167159202772510806437610785083101379546439186703888383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 117796933611136685152859943648408108794812597886310463980604422543979412939973335524513474994611516997638932952741736740868919598547267213855867916797061214870266107029228910657993071752918714846687562941041322297081789938032009593756932756781059310913362629496470458120910154945545429528900013160007131202178192678112878025537217444030238574463470330395209791544301060204889147894262907224730715197081764589410145665648217170839280228469744967700275953939624285444897307077323157989652971238469026468106217699946874643055916485356229499707570153597720559741928854427022708928163832907048069793307993095693005850673785500154707442151014793077997296220887599362235664097106068458173178551281633972189471869370898197017706825401020914125820776270951536853865327730540163907120318826791418804316711027997838458531206562742764177079202224478044035536944203456742308397545807270246417939600421369001396158661662978059807701601669241650453527254434739482065413805778956986602821629091129874510788798339959834112732988446290727620879236397445200524840470543078229367544823649610924459364692770894185618616002401168926894238681151575070216583782012990034472626636210506420489946327245176934674112331214497799301453765124130926841181275003636846565541132610910777151926162999028016090582123325806554136210564568241817508939628579831703861253682624496893665960499518113713789486819245268705808830132350412788023927698533201045579911689248495920598212755183061267227407017173438347318497465829720044820531511075129122303162605337122371259737554134944616397808866993020527364910481349345715194252278228346965730301797618710655532382904190311190204703014012151970043210781625323357009487552713280522320790166361097055595265164596991029132928473015031924443803113547527869960620548204517904907958273359710947807984668979152059404896078734037693366864356833686024852014638144684270966762862997951956712039125040559664658134081791256252656703527989459737482874656533904010464989783207159262804083355319546981791808789282935282363885048799678547277069541978672146393249897538685227489169442897165934931750028892356280920913722387377191172432352493462536359362255191605776395506243970330358048449537148795076064990585342957690571386888583813524271097535365631911018092906270321185497202162037616771715820984369304037028327747628341826203269337912546350849231553382558152811684490466123639859611171857236625817368318855667610249926856862291476204791983963098217105955525890442766873288277394794982085715490829770595626793607016752330111932451909979662476377641850218471309952031528558896172682918351366184224693837741680339835121677494836188515663226411636333038594945523224427720731393042275683593674903920327413489594300557285650837146927124965242311508506757372993162316289696028511749254079559226252389707048565628608022816556063882127517428528993)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [268409574302426528945614870,2545494898241389137781310337156,35273363600144794562695,154208946851458850667494846166106026337,33650104151658127864163,288967659204148316717920715,10660997674617208935022722384465519533206188506,288968250022376241325584859,287758732934109927358968289,159526751755793464654637577123776541161,3464748114630325108209714136498007357209621855681279419461305433797110,6302340104638938441791164982904656697606374398097661014527]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2363435570007423323870003845411083447872013310907008171725324406945646664694417010853639547557622444674193736002608873449432164349888589992376665279224753152767450436240865961046154277914306071468562326700605093767191582067904731527715767162007712578742791934979359994436236488885233510527117188226804869884981180977834784704875066453383292748194824775313191608808059315897381659866035748369636902990350680796827649464532848476531743647025394607643088431959128972312893174970267393813190602941472299303292860206784769227551223902179573520818346767545195925547385779750900961566386528706964040481103661786030141122049143145018440686560232155876498671615528394219556058314310284211230785601075976709278775395867312236401008134930499670588977906483887944933345350438613719044189789369314092487078736402024910912560759644522332117863092037753700468064867938885619615280153662370225114415217961424759719446866706049274837261679737044676775610434167810087437526700135238234881815068926560402834132583143993895031711706691970004347543096492459737182405605661886626188760339417597913221575393161445282635145928351005193074247245777036205007449472525375447914885033179085940381183157778492302894083449764295659487005131904854960449080114882410024599119536138507068316537621537990689713836971560696583491406359652869023235925876896479203652781503316894375275849289092143738085426616952907618777569098132328297859486748239870656180129430210692820635740393790848960132013687767720979963942603222875899053919200139915221054013694921365025869748770505414958039505582968096714002587946202707130223490836898474704264804640906834835429428221838501205363753371183303199195889254435374547512964147058960074423506574517832594373735719472006961988502547605404037905299328527016099513825181943974470410039224464185029681939947769901121876042992000818062813911039153498556528891602669204780194315265742450515538350709691668968447869974320200587250131958949990846053816935501880314870390425533302559183818422025121525998241699083505181923753170085352814944909831985474968950824443886735590948447911850419553636340651494988329084109404857259898964897590791181227578047624491418469225590924694989668073018672730433513711545738499364573676008110506353917615234860096086252709781697798280931396933955033920949627001403704008192438368763511222589113463635409952673718888118364086676882919617241699794653915106342336477131164746755998907047036149702788149871040985454769126979862833501854580884997382300553412968373716257435913060092185147999896260734826106605589372533302932169301285740735051666933254375027547133724006632077474323210670698768996454351856982790806885951654909007879376734995118492715664339584051941169730571130175234785688040576265318376199333044506283496818504602036255459012780778191930395248)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3423047991258755655,18499340408609410653227173586055830,8600751886637446860951947336725161,83312953183635434167552272631690228166591972291270,33649960036470056170237,2972668253419516672,239277347477264153464890318905669301024,24664519348486960465882469293634339,35273327428377437713255,288962789263706260326527848,48012865154803786522004377209037497366278226912242777571111803,87334892950464176164098891635145626696494465397637,8926023363745139356151385252445374851602186790199809422217,15902508546970060092092381541839754,275659882268785977150780303,45802148384378404098912190421838039715179246092593093137380254,375211199564827886378154843130952425402852923438905580883763508151,682502272472102135031257519938757241832053002390975419,1161407127922398206490100093919308874410978648148685758,9465374965583829729927386409151252682041090769624199574471,17306619711872426462265191220977624480094630856,141775828679658917578876446482248861870521693156297,3073718626093334558177975359544852582335896033229564337628006231127039]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 8353962585269048528743242560619342807334811914310192528949923386884940379014269104663699377722942652573712116387187818926469573958398570838767993651713177582650802103704373275209528431719533934444746543335748651755159568857593839821001806630093897734505782483940065260699489529952297476930339604858445757065970117523794685074705891746121968748902689402192853815357006684051935088487517905871953573684513715801532646130622457833854592311353162349402993952948452746653935423777248233324170653641746193591242856743498247670787870466800581305006857656626894901153614454331647975286514905025854748478871977339680754559391826792618221420628845894705932745565124051327287888210806888985631213133645079515187367597852540416899627241966115397309810816420157459042498028868427396924614779228921536796563194946780209478057585792927168366826287390632260229343814520612239389194244855520343324056597277956116585634943293863881110854148392355932198013131926567955325335698779121088381741441868938675593979054454486629195029804916696074247724084202271998521572346101672000942042606367283985890885870383634297014039956042132795639169679651426013464270304061122989886321655610912399753333808608353318166724640307894420971801318052215049254101535863973371719137237949283153390922637444498246532162017529766328959467238972633673999102759045827013276444231617558876168805085642826127520173740589683736104727236063295559368016444931211408064350279414455830013588490687978155124552995749913337335115843095917325143084326455903626593563991617545869971135888102154243657409663119837995947425193709691444430522255101814811249726903630358227375669332639214591730932545531798282487520738442561916989598902668041822963723435121442505099175684201928154791897905973053019409525132370896337685942288759900744445417868473221465700549966676757397943417408195004852748979724111412731098391251850771763848307088867162682282202498830784804822210057243994093012035269163589593913788504652454746512598655351411038219595564373489995138464574642094943093668905439369353940402107973009433920967609628441411283993804675209314338416141363607875674356759341441728020163505911788434100466031252327816731385586256996797039217450422960798000865913623485176586421908291628452228999111321456738981953754519446350758816280343947396171410841822917023981122220116131170840381780393727670846303197718883232960059919543384415939481973724505130498782622656071876758046936213640887458941569347912645501516524883337531352665480995074030200128079344379334562298418736451015973425978548361522231248052025306719246559007976041167261410759924330699172603458790199060658276687374542211143541902993169488548812281035289256610201899230027308918229988694831518826177195259160703153698711464734873049694883202471904474892590492647422694334492026022499268906363872298699210832)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [45801976711948730918436875336459369455624621979702185719739393,3152895810524361730,13559805984992078756228663832663057252594660358,118391802743745862607534432379209728622384182441003,83312953183635434492120411591829434506152941892669,1089014573772270044910210194326611741357121,275659438538051529556276298,275660472618762693868172434,108725187731,97987769492,4728313389376439265997693596067172914160612502,45802148384375113222207132339409526523574673119981128440263833,3073730146835020984400081866593467285927835006014296253383745421358305,10348787241837780280425102926988785571958863238,715450733569747175691386968476029621746478252995884444,286546265916164301897774495,159526589536193586007483950116000544161,390030382233510210394692787649777217181586874858541194318601008554,310731128582974769842238892,3188933403636348333,33650536567582243304880,33650104151658129175991,5230611456286671024344854094004879887743762310203929822411227716236780,4305826089479386606,2118076308660282658834975537218719574996467,3195135482916699619178233669781503013407985382420842389103628350928379,131545719051045857311529631561061191404798008866303]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 37713396947529195612850048240274523560508368028365279101359962249635082881936544227361997611229707658325101450681347585331026335843206685310595510844283910468065272453919553644272778017712691651104537730309434037662685742548896655075551819315661222647986285642440033743731056564565243169261254439306800981747859834429229332003491255769730073160496522818685854304248522978601409807935385203328626541931617947403109647945426987444581802754189410385967306880061344334159376679135448910694276058754924914693963466482133726638985981820077617798907687650149098633221115546272443977732021684695103400383011461497680213940337319795489513500137660714508058571677031911537090155927328418359966518119310047161502984785496478566434448458895547579083823388079627802511210830673803136715893429932147039706537319964925727032019251648707208980812235568564402600246280492123896185362767490259640009704878770204412655008941181910424834871259337413803101343476129503074918099707569588797041646350032149074351904453122293956402808790749923171778958531796835670622592347099423666627169253634340381081425846035591872096130421666559738474490049453167478260825734671380039908934225735110055178227973465154559985446068512344092926251384844675220248449480768156758009361536824195897472765816697188059232024299990091675783310459387874790283207480841386513993780266073245828923077081977600970194458733148863387211834810310796220588128656918091530088423060725188437558857345200955778923164424238972399757958704171858885039222374366573078805516836281830993268263929737473149269412263677184187653399496402336119886488922580621279167028228866741262998477299655866041824236265113227814200611383559563959881742884631659803826223722348312572010930949315029652070399450969109955158706717477014566633627970877776301414620381110875533414128044340009591482804107905675631134566014735213557282491701662796363878631300291981308557187656072533032029272730028297814459971541925658195581386865898043358749337079664094948557627612915664814939430303643551613591866547877309726212138728045648746669163295485897865112107858179200909816513467122067021133526007092980658764510042354596182523398929445937039270282081767070318158171441245406014445156288109423196290318612470892472359120567184200320333916609377655124378716055638501029480983687660942613896681170337580503712151138986332388012427000616339653926563258628030691600662195557676872928859804502959058180681592001898983491807768009539069283094823259321395165595275226136158705164290529785975053741300437278212474848202368355811785805180680678680923974097864860343244997955153185718523133487515901609469612366764913896647786273350714605776573421642012305450179070308242176449260787057032613216730737213104268027044020024884767055434609335037231504578761436910177438092471372076978001472189875122593855399741206448927238799860)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [286549069352825369607452291,4389594088330358141017875616069777863827089740530620741284,33649942022071546984133,10348787241837780280425109715516712083709998850,34979134486471009285895,34979134486455974508296,45802148384375113222190796127178624961372701706482899385235220,77942307052157187914454984495944792441180883371888700220946317,84777265085135096057242499998438725013190081230796,157532504094156873950116996433445173197,30108185147923906344911,2347409980418314338493452957654,7945166344982226579589557182675951056836240905305847478236,286549068650118669651982301,51157865493798634702276351192813196106794503845885,26174495877176652951976842119568874799578669632047581308505705117934663679]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 809678512217569242968744806061256268836668897471954701519142000835178555316240209076411187683879855846654511080973665364758076160082476708676819767745804559908734191093502351247369122852055957151399920132914283989187767935156875456585312845119427429563840319130862498986446686050138580183260077402331171119105568977782115500889084066983546237466833378961662790488141894968681570143254675753840226056880778540110189735332903585121002257664965894822727899580992104391024648447162538401795426589693576330154576823014661640319741575008785199153563470751959706904673908026866337264047983373295910298909951329445762819641754593289776547275453538543704975325028914374660388706245353242476408942730703325838788640326152121498132625874964607160353637009935132420575371814138626969043177057356821424909607314353895034229692439215983429448031566465188095165052092307977079996611184177211341045205626091424992811666410263490886459237912135693747038063874160063504995575244029211857313484193340834850984810728847608951116654439396077711980062679111583423136967852100222266548992804373254714596289950505941314962974829310048584168191616990007795413671196312776330533755723337615712775290472406274336621761836695875590926492995899941757103840956697722410219107351431214812666036349615741502272859995218576476714904926162763644204736750126978136265194750619485594876617251546615083154535318674101823842642214233955026995955653526298941008755363102201414205133853355271756449383012375990307180642185825892312045561559052949651793189225762058156581920767721988974660336013218501966541952434531498322532531285865796134570842458179208274618852313602703552839468620499052959719639860365199087330652649115662796540307159170369457420026942686409033271989932824356417243554438365104976220956319585367014511728563059162108494527845941736969230234663277412265328511274591712011600028432666360620274535132533967170964937151146315626851703958721813641542483386384267162901659445086159058970970481713597779300288580060569772605956556502744264291375569810879937042254099342171113551514100449107182130009341369162193365614834915608439771114909444638637427012421369734478650971981787222454695780057604106877952345888628124414286338250697654239203847388426986067452562086523549836604588696630791659631556336097710757264701609988996007920420674296252850879271756203957027772725191274300440833451954509531113036074391556369406207314584267665291562888839431524961521672621170920962594269807611263570194736530575090144241292419449751594651005971595681729107507361276388376214984370468447699119179516350161611442457102674946042854958528286137333897928089375087552801431997538374393253003200685971159584134490605282714602096126890270428165719604986002293035448921743358966088528672916665538863651050145484906819620971660402619598248313)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2951538012755684812586342332463,682505196100102562043339322664392151243275849621059632,874084676772648052833525380816110792269196893470406705,874084676772648052833525380853587492677250397886298162,874084676772648052833525380853587492821374382055176243,874084676772648052833525380799185388072734315995281460,874084676772648052833525380853587492821365585962154037,772317394762022620833166398540783795405478740258666550,5591082566452040188259035487857978218536340647917573617719,969865648076766106480922070050486096802513631363971128,375211199564800927516454648931846255921560527397958285483117197369,682505196100102562043420452302806019983151096206211130,969865648076766106480922070050484916210892913952667707,802248948294559512597977863926902530024318118339622972,802248948294559512597977863901513464210702043078539325,802248948294559512597977863926902530024344507424094270,286541542991030532247369856,1263279692607150913137829947142183858190654,33650050108462603876672,2307798317013127692115182303553,281713661690637574595623237,281713365804014512198039895,74445611944436538123331126123158747481,298640837387165952776616300,3188933394511018352,10393388722260195218840229720490824664686705009,375211199564821897509686415499853577299894699546150535892658731379,10170119942726963757383596947821722485525297532,492051664787424981717558036277118428350786521043621348001187019143,98527787400,5713673216368488254196888784526008257869882743600557046166,394957254252676371474995976350889931662818962345492199723320392101,10393399612625164704463017345060030322269731238,1268690314757681601838771735962794350164396,3181648917923340323657085934860994897319371309036792082991386624965119]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2569305496289834094015276793129766700186951661555739224366249691695927447660972988908810059508045861806572865688988696662683254697059994105828556152849962177896056566244820198669095114528476615467300276367655996926373917712662491432127022935506822233590233100141220730779346237475123304325745658854189877653651001839088575262661840944769656540572062983411773589956359817854391319218221256416385718459993991222483888271571928485155371743485696835744609439977120530451304495577310435901585331337265199727440626048778134684119255793727802275248153662448681768876836250193248553820534289546867699670628691916962313342714931196300531450826677089275275394843917453390057926613936882518257768804959698565852019672753680686566086510950448945730430471442601783819879268306862691878445340663769327680760851750064741436282482111561679366584683002173201011793126671973154614134750910747043949246605895403115036824471357215998784030975852255725526509664331277785853559146242823583699901386428953521677074401727427309666870613939303893533600162643125395424930605938496085071789373489733472780523835991498814761732876098886091618127953879938975782169466148428746172032758651882094675039834692899984089614094913636794659136991059297375221722963901290807579454358217704847584674697661706959150850042556912231412918382536793820670996196374403327853253394006082488655659355674893316411616096524507834052890153809242005917482489351937350084978102350216736261174089719334765901395795991731037345491789633926715638946066720513677041660505544242725109597379531794775237188505376937533397286128676728917410640793247228760704270997408070345106995373771674767210556415738509372822804145236863203546453638062901751349574193899620495882470541014604552819699843105644918081942624541369489206234009069470912077278495114702380852763516973676651881762454677158260064328742814269390298104128193621679954654654323588073631602964642925065184888405938176471652535667516864828160861752962800353126053271083284906095808219876040576038388997164435742891675175248245299367461448786421262297586325835941642579527095606350101317832442000061127975845911660614217046638879062820447106450795920367286083636802056552745148145130552972774572554675223455775745773320435244559149975025902563084222996252363622415903784515202476200452431626068732216982285376953431730075022180870471358157371872852881996594191358006895950048640958279168424397369259164571822207061430706608232716490131415157161048863629351525510573132356560751472395355014029177811817060035121641661244505608164068900655313978392197267518421516930611185791259549143665439658552083441083617594579064688297852258030149883271037966671695570781793898089596782753171259802559980789655446448709017270238686861806212188534457382596328957999521968180155770814170883119935721766366075189811108924138334605127707833126022644087292394737149)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [9514450760122948876877112462801212703038221989956181277197,92085308800044460506766068194019158322681562380842,2377126588793788189912628443792,79198075622,5591082566452040188253053799171968536625561718384532601577,1334061751890928128078686547686725965232880,282922587906628366620015347,15790201772614994215312129098065057541669337846,292586614883139991762483960,4558181647217736441,733410762217188396236059565210263179712441538957196028,161520674383936863838815753871943711498,2396940884306608728612862507787,686083697486815658124695211184991497173776,119123044489179094396678330129956923011505249827611,1393964742209898920824963568952982367517468,119645043529530880797283656100383734646,1241469719571162568039989033116916573256621,281713366506773998376991667,682505196100140706238901503638505486924067917327481834,393321391348152621748073234571249004017593259900803152190370986996,5203644921374749460218202089115759887351450464074930593321362014682111]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 36073887763310604856123231295250663125155914507969319423881128739672818394142004125214184417152251036578029353183868994097708702727388916866782918780253690054751390507092151609889289389302546330030601116143492664267971663338812754743636533465976121728268010123204340628332549182851107754939316149515299563491029730550368121898626559916228355745811362440673995278144097416672342386616656912767321433345408430711729834831766083197155969534993919167160075104682494324280634719280590521827913648853247722408799445022908578468415233206865666808898045815103976242680704496964305353230018412368025046924164946108110851109810683561051196289109826793296637064397214975312122580297811051034947013395941106020766661306212366106600262753805334719414388789425813962433027104290258019043915009973835213990081358307816401089641453982636808407748266925421575385816046405823515118349355272659178744094012153262848742887758342550655346112935364852475173610708180983335771316832060797521493760455039045946550351712589801461134762052787462174327003437916090069726983566706745089753750846101016782039471611072564582320919844287462346931918549224426323153972982761529000589734725637810281184533984979900908820477804215614273218459477630275667384899423540060431475402533069491608125672014963033636746323096633217905376673110636147215029169485783938343256005796039982514252653664353459604309173885386525985412616410768808468954699329902522752671297374229233132172613998430501393816708243927851807369299357131938375690449091883711103361962052082014219254155723577941164560359001974467384374048349323835812706260864128538297654873066520084808905957789357234760204090592778853963819019646216886342800367448442459408841228897526422961071416600264758124618620756890938954075630581709289486188599478099502101357432618506517037082811762119428641251133345765032815810046749910950226175801107665113104928335093138971629320992692606104958585117835998119464639709003250833293838763318049786672451982247602347864106229224794830806464874033602909635073034931272483726232978825768048162275020683387504726224787076881835461034047659953924683363378711638844990333744264233192633338413888005030806902538328120425286380576016925340877443795752298707419614610505804628971353472218051946993830759898434785179990988916012735442423428088463880472380899779995525609512559972502063619567125114903456709855966095953543928247363712292586818680324609910031642527197906332888858701685895619959820715161665787372225285123600024293502927026765639665586982409336115735001797410388265460658317163496965918151934069138616879706348251656900237774574950105431021672272839821930130078785985270287785415180891639645957329029676854064419279359029016003590012551600319151097051266937270885802679001494356197403508709003886781891896123853537546413256592936838509544376699287674038430654694197093342205)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [635210561691211691677542842119537198577162405720510472961366506496,7160501675044580784886706860960411206755554786251457510507,2278040605011366124837571640440,1268683663506525553618871987050585357008085,10527193203426025265557388673169965866936941862,2377126589090017084344461573416,2545504568762881039713123417386,275659882268654035755449643,2377131425383591443413914238254,74445774203715785926653876469318794544,969865648790395404666502243056663079601264871201291569,29694725349282662428428952717966642,1241469719571142752529648479930427404369217,3515877864496553678632690990402,7359970114161000975850354306037402381637991753,34388496400327104478541,83313622549036562751633841386469164526958806449518,3505987652402432195911771831663,98525822321,286549069352825370413546867,686083697486815658125580708948123398454645,49218338577842809709161977959927296548703443155490073023462783,4611965326328315264,6008100964083207341965800283206332354622329349571192667522,202063426606808986057456325711746219398,1334066404919605066836070012975012957896087,609853798722092796931508153953072018079171,2911806654918971598355379076548,83313622570817957304563365337807308848250125794763,390031387746747441534543044175055002425369088028682277523209502170,83313622570817957304563309726186480811980587646457,3852592719478826588498423168506,19472856447040953810918525342465534,1655249754027353363797444315506227984907775]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 53916261176688349805893198511648264345537090992705090112606689868341853761076202771305714760814694737880734355030537414699757485929499906322895190055445951481353309916407157823132355744775226803365934558818686658576920621196115702266041039125680911278940671068944980013651747426032094013384869676050092838685596878180410008857242238613952936929174924479606781061310736798736696605340673967200068197749298116235685934569620986784779035912723241564193405343746820984884135501842394108064430134729735584797364064087243731667890685422392172846901985678013267180443455857850724758113462786049506489939036659283452716321435092328537356167341408559247445107582411307519412684020004142185290769914067402545046784916641099888349838110446347286607909623925738838367030794582090105262848737701774951467199396134852783534204727381781088895109507529639984672707253562749451598672371839266276165971413186505080919297809952353342425624617522313809691612274329778534270159643005302825766872740536446156795540692575786277447575947958433488423870796310619005293272850413505945520537900103114879937292285460501308689772321217154017136938841397927444650964278118123705894059563188804927869880124574885440453583958462991271970600534735309740720606083333777739254414144791538941099052898660827801453378430836022145884539906101656123682500356485257352364520853600866396031644927481425871867607720284552376293991763358333347070867802215151673170181001966427172882682787649880520351608286161855785147469971713971143526051516767086979088987642316258169990992036052134764616466051544852835233277317459277691456800466906665064538695118513853872251049992760017235634958050933438256900439907768222195009723806126053526454466769172346829810502588268990455903967183482760887087858161843797566781255416019361548650115910896556577491755742574092412455872939893307945476808191050321353819270029204239131312378112614598218687127801288362644194089357984155271405933080841350775884311793543455150813787155939012260962325493811506926384633838371920640398745728442664567873816911008735710367399503790852111771843717380844722209433477785046490225447366336453852439204020377521897160568472359338880251134791587312477530823366907884431069547596552259296315141372825359547775019006084062199755784216411153726021885943448409458053796255850104527840475405287933980820297079774470216145321996309985928671712374577485308310092344509849931998599790301891204099507599210886845834455937482764514974706291110656382198612009322129467069842751579617254036159600896111734981430140963611679852299762326487499298729992269450418312925473064950209215145200682915836391107648762225133619638640598227411198910890007664859371318587977346114967245332694830228322631310650484111285772040842383499327211571609961488038656948433101763687670639640622660690766947268954041904658157496492394065025022971633088)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1161427590685002213775715448444273564163235304225619541,1158434435331748524599234301906870616538979954377604694,304684728561435153759911710,5811905596159550691601087096424911961072989310759464222719]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 17932398983439461233287421842269386158946089956615895521108445868034269984732612850583859438715253469076842277637404629114896230586980680825042760023693565050639812901732536415377736593888393921147529589456856598504728899629550388008332908458163798613054261128513596160894008003808031215087844429619621034067043757442938427132407476816172894781032926490707960737329560627301552021619938874968741886771239431995640466954314553138210564189937085924169367897302897369133422120163235554100215639516271089293156767821379213399195305932553261272150766490893729629024593571630858778393950779908862728028517569986419760321121558018541116982566273230092132633141172152650330815241687925274447091283184901371885149218113673098401713660562957656568765075536363532141716666485936904783018931011244712297421875717974041577004014941593521185455355110961110014221599398078809569341000490149082769147570177138670909221170284966156804941493974204142331600846651611536646748824891388418785158663807292450424872818039457193604325247557889693858802298198350920337068329728358102951250674999093791781148035250371892140492021151855722221497277831720415297112147778378934283994496190315931800602236128745929969259722406683060582966211021217114596988693993767634141813787492118583452282053508191621184010072672659339085885697132095156212791107872451886403367526705302723562908726361188289241759169544452598658964244675091141913309348237519325200485404296801084433567558019757112219175422585119244137176474037716293154588277538869765037187224568080047521859020996711908484500857528176685564562051746433730393932282761722088017127837842427380500441725949579884335006484293484103082872975305478679377080395839499047864477884750613555827509396351860853587118006347567978372207235768185337481185586624336443071428559467813793274764367279400387572949201007146927049815106443242821601049349479851984338352521273481523881720454256558545348896977753008015108234276522855834748476148280399315862777666985483765204491663298309469158399784338522052806852908321819038831455561942396292393105433789612406533055860806263062247948648866268350433253317426652026033823342078235403440536894882170824657012657486708491531804687981316384489046625293546902886968986375835029746115685998695127702750892019077240337620215535254147297529950275485405103623969853533831174053958030226361425005010272883702489447088476378688516451532064269675330827523480058519666019618511662251221138614971025017927763285201576645649334158289585820875581238146682025365663713283313120152732368688490423316605999739810712872066777893285588166316166422762284497979178159929608064311087502838758252027369972248665636017337616575125922215423990743486294146703341585183427191054819760111141181759731922792618493)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [290176585582277476116381701,912995696364946012127780285839825811792569945910493191,37340479560588304367625,874084676772648052837176382944514628830541263689302026,7160501672121532848812241136917026403911736864426872094731,7160501675044580784886710511813965038868049977896109948940,19473460636742381014084492436488205,2951377206582420273278690443278,33650103889942149447722,158861975538301123053211411543847649365,4269863267989864573,34978719823204457103487,3441134989213024590,151546596627336761783404355460257268136,33650050108462599651753,275661210488402479766946220,275661653210383425505509805,2990651853254672814,25385800446120547303858,275661210488402484061979060,290177471097931834648379830,290177471097931826326651320,278078619405901543845839296,19067723240442705091708963727163842,18499399823687258486111469137117636,18499310692004429938731676937142726,83313622570819286532093620724364550332149600272853,10705599165014270181305793821010816257024606683,275659882304709221053481441,275664162183765626090242530,10571794693158310244772495581009975741471080939,87700268359796901325257062981720750912526068597238,892046899411731166004277725764577923841409118448468475,131545317436160534664950735116119031023968285114879]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 21175059283041101671712739025324424330332004711123386922436527148670705507003016526269745378469832171612305493413101246249254635718921613970300087998729798037588342482484232151541376080024130178051170471728649495348929081894780164117990471274568620667793088461572862291352122094886910342514331861100641278562087957129446290784211500570900513387477207187684220673055280645832557815499436869407340021973792781827072832814915600541792373815820247035696123089398633193036960112957354046175832377660200122685006787130760774273455322628048615531124389409869579163873636016565944320409239600659807912319556289366115951961618491966331805716730311682506052371630748032893337207551157990359995122438447315596665894464724846517285742508282557868621570870330152582743908387254491920080302568725644083464532301599081500409161766646953175966511329541766427252185867041784589461631421899300505008423285834983248875349710946777050984052167322365307061226083605883573604134365713295151361067357898014324664137277238933033760988245710470622674214091434707166154614738841671561790890299382722667650076606269846989976170958335200936241913717410142892663338822865734723782190071276371154096481675123067894580770151143896283153539390857487159515403653937096432796352072097614108026263255295073762926212664207220774560475717239911248094611612751474856860345647781723722075695755181178227178490547498000010924614280240958535252574270511904763617607261781095071732735634655225686181715474917255241888748701485496403400058874138390355864049871722778865817983315000135096558770197774766959775411040767692629354279225709096272843763490614279736145092163221921745334215579482957988961805709067403979879816963185751528790498581692849119415841705987015271036545335787510146332115108799338621303615871495160891248603182722258683080159194490508843547986540966548794929661860845187732043306128214822284795800147158765189244904178326768307446232098770143356098749641068677420876031991738270206057533818703015603096316912397165049681942885541438691305166543127229946327485608527532376985119064478974806722221229733099022367882479783120042109589735855020382088851053560600631360335605321998504992049471046578878688942186466623599558863244931857542876142795041788874323323842194485845819230014971357187560005457190146654442998146352186313806091879432268016597270547349863597716536368507516420080765024008886531779392013870979311079819349852043580018594467900254129755322239462717978370876539753912465089176402480388668536569998089511512211622206994781417787403952125886070915759641578678807341207200379786535055549471188157286364586849276279056964042993893889555537141831796544854634611681608981204449279526388107079897377414228651931548807288309196869516694001899764126970930757603083560666361009106061279746915463016716478470387321685948143677336279599714072860443363912707845793359101353397940072644486537824869484157984180848)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [157529096144221609527958121845584282218,390030382527752348127270560932954643768088617747652378295050453692,3585247978536026814,33649887717160035664686,709462961361711334192799969018907131581427018106127155,15578613962243524334339688568996660,151546596627328292071417253369474368332,214005255367933490402607957,5591082566452218861007317122227550370011498864714680877923,239280430641204768841335005815197942636,802248948294559512597977863926902530024377492772930413,393321391642394760211580488406373118600060012108316964555188454268,2367223060952783201278617895829,5591109505216085813011965146681416056700958308869902418896,682508484211161275986465363593706323354820259366585298,5591109505216085791230566618330281520067584872284203238363,288967659168000770025145308,275664162183756829997220829,3073730146835045522289496902895141452968542644028969196477106996986861,93055047304058422204201699406278378479,28272802093468071033112887470299792663573963645162315288023322395157971967]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 153798370794160963439351840809187692306326982271963532394610255987288620572433557407930982687920955419903815335116430544092308803599079659120597550728204765148375907234403497059732324620270561288449296656403197367788265988900677638334858961130112784402806314972150710745462137537830704765369888370847756201788359221589796473901039026297826579092430054236148699375612479243809890336578264385824662659756291059257666500393053976685648183317534398549536928074463267310844122127075977333437755868795326322980345671297716681010271387803656344331492510867308875485554274819884478534370923258786354322172784523419575981848761319550382767086717832083463816342411419431910419113691080225799030607194727559227401802948686706703861277936453644269512363971974257860229791030754650056410622993169828050530350719226219377399378405402012346698210056836729106660260774337317680768705097652335872111759771855512587569812332541823514130959159421990790886147306025888331219709096606155208104724136168925930409504275798950032371291459758779086352867983938444123764348281213584583666671739054623465405341314401740140822342875711095435245291842163088726568860063902633568552429896663548798356355178134320933628909625529993913482834080660064467147095689863223740655662495330296419264069322253076173910738712641910175947987914005778765734599691239524682714536119191845854001458753582048759978689506905336062068415789249811068880582359757983510225698127586676507274625976770897896091000371174278236771376651952292807834593020825039899587346944873030535092684482922977377442667292719275109858180042353727780864646601378732597903695835030695865349161852676825335267646439734143780384180811232384940637285088172850430452322590783140042784747399395939184226235025147959625427276936100852545510656103021277667712388619298990778375542281048888361039470362581497966045515971738927876922637176244990363342121014006386410272711182756637887115209162991167030949236390247399454153122915490344507965275766288136992962738680590165904971914101967743757816985479730358405122405806807593776918268368680548380596734083830103693894517426005899221581214495758575145280843033553438722252334380732613323316358284977171991972213483432617192744711350737912219323846377220683326293120499059062654601795937736463670227908166176624434174252045750081341686995506640222599794110811727986196883698516966795619608988408793071055464014690250559178626602205147199399586413638915400442914359028119111447085503425846512927160375091605772718192339931355955304979194750648925520896321717397896520442948863991489733593461402669340436688286733376823007398783977802869658499769994296096331806641982001777794344582772037070051492873609902378163996462816993499685455412364480509032238057570792904116081883003911403047991803935431258881090705615329681886987685514338754647186533897395891122540699508)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [16227888790322041605967730433213540,35569520102706621432970,288964117519364763228292374,4611952132188587287,10749569041486028668210990685920369925790614816,1772940514144710042114301871406,5713825881544133788332599274482241084440010491599522350388,35274372338281670100279,5713825881544133788332603168774221723955029226857633695036,18905077726321234689671585510835528,8975203870119734264509720684386988556573159728680099136877,3423015024702506385,281713365209539361385137599,2377133839545449485963616273865,3531053024898434506,210377888045492857877153237,10527193209407632415842005965050953415265732065,802248949409602224357109253509734300146244713980544482,390030382454192562165574058589463918431528851450648613888902546943]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1253016977910740502229926674294426010007841288640700808179054090581850941193651485621461521429225931740407715781033698749881885931378558988269796477608368827605308841748698191640292962935972810077687113008330701977219633432931110202633444383659633149587933191242173298620884035177276076265347841884207243355686859207710262731124570550855816507648913852836634424127175717081719099157419222110173248686105622246908879168041862988209118549079675251658597612829526553385731597230242443162642654243056056422617839872464339571908631639914779616120074537681934523988644740889598496047969970136802085152265122560640809569012688586654962433031429612333947048647031131741933825073357059025981064555983840086201836953607793905397539171121524178851311504508095174319518436298770456505681593955104035017757204172583193804632874396389856462286033274663062264889478713464556923031263259868806699831674426725200527788740938840625985594768692295766115860365271267289422523240013240322698004163026059620823839029337879390153578289414278908014145087401690921368130905676514035126501973876231345536144928935050191945811243768075131220333226003481181679747497402750176135502590522840611810854421802531048560179037349943855596845868800128086527949147757928136045763406312676383326361980332048945410143983877747590729274220962994492645475705676239256652987117502075481745301671198989333348860668731264120096333440285762045506112966051894456477514807632327461494369986319108109318919944166213579879856280240071412144813321630745185903788805622150702117584323243354015909024341634010795752429186334892460860245830781303650893764619076124625414112054295825301222340876212069430471923735620354352941330875068641813315353451005259939152849258682701991517336539569936429240577177913537013288033001009889389914324983372356026789182434715463309539909298681706331297606809360757325988750496046008454513581714048233682589403336496166094910441250903508577298269465674679277724996545090546990568021655844268128479098922498755792960226458413128006865678116948769160624516576758852202504177739071013558610365526558962048854996445377718138882273456724971291225970070744688937603445003313115563453245401773486226902918825635872163505191590297842346376060835936393059494761579278227214291907811735771701725180272735869854117955602251272632379746810122575029849476858679323964570149162669647850673848954850428168302398218752525930813389284516243970466552178898587259010269529001596251037816668037242598364525982329491919929086092674616313726984013812895323833700721084703253450497433607249526301387125453740226589559537724765570283223215226409932759960931790637402831359208541168351124377815636145669706583360060170889112288268353724599101055917755444699695786814193628511743346121473247543478596823921969947014392349625302722167386803913541541326542079788366567252)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [10170119942726558039807636527544973929718498820,2377133843235266701463107651132,290177175878039457922238057,278079800105608652314363579,2545509406679948955244755404476,360671224186575,1241475701178293037146940360926784442976113,375211199564800931170520969027430758891867443456425291369214658421,87331101453506682169762317318164876327456712443769,33650410405229692635003,70457603190878464576761914232861607828,8926164058117193774188306727890291485112476423603147065238,4611960925595813784,86238766722465998732057212766788243133628933228504,83313622570815963462569632352377052940438814869475,87334892950464175920709976391325455398370882635761,10170119942726558039807636527544973929718499315,1756540685304729547230702911066710150998073522367025870148784368625972947694209021,15659912007658223079962948187375615]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 14426069119537185436279214019250244310613472870631262340522451949034054891791142869920124758072414213549047915628862195973018640948783618130437578471310048481058299336141366486222105927412976413236545712155270557383916912705703573832304906603660282783145078455686848997622804655839541126025016633654594339832649610166448921314847558659629563673577234183348331114435121473740453292892412815215065838749877526040391306503452575317054250481047434187556578864228446133567674672140767653179462457102072057052944859789522637876978083800496810086796385400754594311706039175438934350801698931508391687945898081702678843110753960261263922941259376862638230739211428779294988402891202212129853610951653509093488279853321753787044329278616426547003591241656621933181351580928063987115173476899640510767516823097453538025539622966634289796272441957589028461763133122530229193293170122020669465307736767900210806331893782399291982499451976055911562622067824854375728645600644686053469103238015461604578176474731025912151347540684377100385277595960801685773063868270499132118758286713597315072772365752585701362384787633285827669073364883252112680189063831252981306369403822220443325219090578462298940023436719932689928937708935340551527972520275671380146992215279620625034474945512431949632325769152922697723663190672214993922820705477204286184622606850967859658745914951690212597252804964399238480819604104065134625240530191491119808863866185194303384316126753736671032990334761505442636474795762586272747471999219865468844764188694156889774139565822611028308006889693376290826003467660307153151215993563480047523057940525137947146484066558964719004358167993602839239845359628691761501974048046080617085431063225917117853372079100497714737178132109515638462222951102142314611340889980953912232708585466743938652747652578930929342914394817959444276830652521036074363859365773084296267405338665881911904197328215870474570594875325647286556710704096018174245494327930054753514979320531978640125935709296270223295510735181842222317571126159835468999069499423495272412691920709958122145780337226461675713134827120875168532446201653030394024118140801907731158593021050518388158744550277905247098915142896976895551295236435346684748853935293601713278288064818732633557209424973230491712024029491163039452850563811803704903421630801696802066157772041941981897381344857848950207269939659485844129715042155536291120092315169935716051730247760598705444626110556411631458635745854164221084038820464841391176295280976509633895834873698372266325251306526965779129642335344846237475018480006795089535163796242604680865649626183338905865783074993381438913724350672214487062987689366772863919238150970699529387551052141970715990922762196453653568740237103015583752622456713920451265494654873682529257353198732527194368810129447132262475006272519874328659578937421331365456863020280121588205260450482590283663008)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [10170119942726558039807636527544973928913193022,154873560700717497152581337042534189153,84046514266469644030223228338972808778790894684504,310731128745108744542144858,10527193203426025196173508074829629364171458928,83313622570813304762723673358082573730767026014647,682505196100102562043420462206323234744757372316797398,682505196100102562043420462206329875734760092215822844,712456116804042798199794678385998588473209043823970815]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 25067688298207724348760838270244300336342452479634696864883034312007874274610403768102033218838552950087781255624811188456013711509087057055282257516588409539404137418470713963683474656999817203066003204245530447397694006546859592888672266093178862629277809469374414895830107965398010239958017924171223284040093007084791849681444591361317694316993095457435197780889200479472965526188816737905566457121862934850156901583404566122639497228733311894786675807168650143471751236241688029433675727582725721565481674778206324661695144661521564371230321661292519539242263186790330861956580062228433309645588760510655403013817263818141695983299557574418481789105288002476801273116902198779120869726863076728055187790272143016147442114573704028626765669453727360348956555955354285194129754002426110430350982498605530988409502965107116058782386318956544582920929222183956338526003785526342310050974811816354050147741896903970555260081744962997318884083778156711978794649844303848625031944815193650729440227735254989536053853960833369159136880567804617985590272971159562124419577487449001448196043400530331716543403437728571494771124589356492004999669983387123384570569495719167069062681191736373839078375909810677817156845956674375347857531035636471543635491672956481561651166171703241183587705061261532488595823321775432719857715733754529459077322568355085971453187885986406809398730239676507482001717105826487775585862440642091837993351497102861937375842122044227489660075063371287729196756956032680253433893634232691658782665179192250136603058850485758600832430452367824089763512610209379170117701086123984133628571044816639608627088010791148083824250414146278734480251475253492955314187565414654388926136628449007736414592691757947983998637825402803953635211421072861791651664247076890788508345467616965566345539385766657459385011924775324216696246194596667792769770467716172913128873969022652922738092964876610830896633562376675384478188598772993298571068408620420661484554660483223792322923584124520868696302987353300025681032576029097709121704599326381989552960696612624035043821133288141932180601424716168966202039966637856074397355284023168847367106554777832049193666399875910102175257048759879088963474903081671531292618677823297533878840769669701878368364259700156513804293694429329347367624532329511708873591346171753975967215874567073053472207618206981852970334659603164215302474304623646399811075914981695941017175644477671803392371966519169381247905055252735552554839505673970363221392791695054154639540750775429900271332115313071831095546490630229430515678832421270181397904841374940285144782835806803918409195146368299896688307815290709849071325144327623287815613854455048073900701819811397608434089330790766023612953937553719706769619619736072689772520846259255869833864)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [35716247605094742837828,375211199564800927516187001873848188198719415881553940830230891090,5811905596159550686159896271100967002194459108787799444125,308311357617415601285024415,1241469719571073368649050139602733348702996,1268724210234388062488444264647831978363727,19392291376990158287607255616736084,87335250023724875387866342262872740053806946306990,3936537307675466469152211739357444525163915359016965629749234754472880,87334892950464175595706141773542346690357204732907,2347409978647210714843208305644,2347409975695569526865216556013,35273309543723984702449,393322396346534193897926304640823449457330584858792299778076265471]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 62557025692092352773446360993409659502592083209749475035101909192178300160480510152446940187253436140645403098808348364779211103100574241889359458998428664826729782107844564391532887576046146132944251231545919325646475044351556115197704236404942053465407193721365322472661847977883160526493054280589104195174399471151807534268959987710083564734855180281000749871538001902308286200329418051885406666496495739272815327181877355579790671375076274796724552410421182711635645820120077946960923477743065348020120932556394331063535260278506517177821830491768419537080441273980136655604303541338914992849115743691738740727928939878738560342034534140656039856114315150281325092910359505025258461468770313220721022735544094224034418004276017880525710294896625555963716894555792319810535915365906562960518354491775852117498407172710924348864471917522902454844127751901311022161534546486886489100251913802386967311253262996270655552389532622743075032652337704935160775490880614206569808129948775550146565938790038209475950954276241267017613857998942867672794109428126067612265966371160501400422225183251011236787470185973611424328788925305402142127185113528616313958103672281984911468237455722002921077719837951144713190656458068004623871166237611636085126289119636763196033638138997711120116555282557230509842288693636542604114327855871149134912616696880853032888881645876353510964254333819525729181311050214486273161020293930816532250816224022021665012515900466473742593210083984028586842886803195409360319166071745185828508425568309367237048339904542466381604699754817860366235042391628544652184305081426904775060736824159600659941197206325471388599721372177178714651467872147216907896173248592661014557581243515506321158095543957247277226093813727864783512900040672364538520197280960817272597475954334827602850933997398994860210335125461583035088318993418590132953446859439122742075537909629373802648902605759499676626474531194757910232556846082954341966202523843007812742993687566209749309000399495200991743646198207591204530689107493066470875541932735045804948756604975340568332598374505655629660699735999384627571946070378448715653983664180291437410071951174351948966196575972314987122391910615899115852459607871481319455803447804552905155303417913711914499311934703145019267884660160595043224134401474575559238499488449648877599335985782476762958096027628223853326760165451656040105131704999920472788832618163609022958815983995137085620757358317203256545353594280902672629843231182366620708822935766004807274457125196830349356988846500388641042969149790971739916903913444220018162651518702207825548496781988669004294539426896113640316751379446866673436027397227373800798373781947984910981699145333237675738526333365965246018498322265263355989130356481113465684702)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [34979134416093675179296,61069555694110170699651191942351000467078801789918513126100261,1241469719571073368649050139602734154108409,275659881836431615756324349,35274372338264490233343]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 808958580248267095881425048647256453235363772579951830437018942084068996563324929267040140496615007521321923462342553917721986786041684118587651685798269048444222249007933810912186574930569561439363799053159055799765385563158400734255289831507044867714903846337648679401910887957054724133010684903263902576967795146849305563754045444076891271220786712195679961697665883934295271839376025256518330579923542322271168147239487283935797284642025981983460714277178017226864391799549535418707352958010172826937474890018803414671293321677454539735411497595856765616981877060174844418383052535299897057317081775091287596912256229039308313545696954635925477313173934989501928785910789169357196018440233919367181443369135391573947345428130689579761633858625068229926444658245604162478185510902822639520518726534703300287776113183283003277475737130453861264556256244060499617126186732227779580664751457970566311834969004017593135668244070114039338762742373660654945826858988103996682096949226123944912189073397722494131330577166700963779981727273122094858619977873149563138625083764741756499364373013516313213132255914063756145263547259250705300764442166381131809022701146312319954010348453729793119091641811695220081974419933939299788154549877616491195818993720205735325047883030272537940031097093211658484074502313817406449023665228436567595141603398179597584152846698985340342655262967533925306141812392929727271050018095165744432548200512111666198418743371764027306591721156554298510661136164115791305236044398160359249636660271493947634442148503532104351233120423322065965454864936406005827021839436680601073760740295576616277263027515663226219678508522137774509582951340590750469177826439776085989214940617365836666645175917811669847260989624540369270179927010372606525700385774909091877097663990898463131796828450974024899433965512218093190394400392280899604729136924616020066194405353187088406725333049791542074628357849424846634418844764779031024595199796457482462502108616537988960201839598396066137408627533029128002742562507161822924051667983421602636122629629641399821502652944333859108114886348104825131808616492029136170029755565974589577016395222129326838097188425745904487898018653341574520319177282389561345815814116196363218975094767177716905577469812450545283175585730441970544999614290674241307920241984524897261022538160569325376396199805079630167249080663080863580261897195954499514538653357149708469989415242197206203688409561909690583566569913471431856590629473635456493141516732439392747541061018039565568734984702699684563656266100719470078149096526928266396015197354973243078772613310395893442970630255759057314731014860537954520330266758647507963385378448462275364440896946076630560334114761383113765330711765814307661173308211348433528506743374480952)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [4305953654573223424,151546596627328292071417253369474305550,4341859302263770639,2040339190292822595489413746197,4305896479969005078,3505984024444309669315288845992,3506085575393820980883244535465,86604142131798724461608133974967313888543990075080,1393962747556093796456393091766547576540997,5860969418442542768808515855360979764227484289594387844959,10348787241837780211041222328648541431391309778,5860960436782089674759061382065580640904794686024578453473,3141208997922614351989906237600358305342488172284086059202275599405034,1771369314481799358316047430198229548698237304193626340460312546202599260297449471]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 26999146029818334348461655068590763389365798807872606131656971057396088442322999485473788566066110395933600866095842126947850960077302516653867575697112531290448825007095816121232605404197834267897034948187733519116013632544621815795880307552002623282543444748784624513072629971672497690198972616398511597477208949553894083119653289492143446117967832252130562386733409095268635991975617574143169878241932799100815364452123692538150537518643356443748974174965569849660715763411158910977759252052226789142668860457321830290095668436255499124344750802639514958065070118068552860957508036212832481531372774660428288353581520437982339510196260661960759467242944577712616528196822497526987847476471801035851865475364360728992588785529578409487490531125847459524478070623415491350669671487034209702985464060416253536282639098735524942772576527495553685305159627896624212786705422767161798116286410152511476239835387420411998283852482243052082713812875821724642464998119350501833271018806146843791358901216562175686665880618837215376351341294586214791650389423714796043772659008167778729225284782708196207884835390496032686413245579077819914937610636575005780838151369058649239742951179509741944437926057756634410032704444836641085871316471935683126013506071784831938749877350410345982578955999285405571880163954363781969425726690728320268886431087040104751157134077286821323113573471568054539990490775132073067095064728890658666190227632248253672639336632850977388412796678616516798409769244219732145592510083881951321051940142851875958497859954389763002410158656537926572175096241466130232196594867125498863488444508497555579509758109707607729490101703055603473210043926072462998512150392640066694298664028636138082247029774637149436728300760865077146147129333407017405083512498853138182761488094654144605966571315241243543851280865103901444331616357825356139463285604485413481577792782195781959851281902843461335174434246996638009062538596844801815614743819592699646290690859092001472963404709519293323869467452801792310283433890586985675380485894824682377581690669418441781335396562737803489677827262224856114664485029814880224658104050420244784424493674151302536238069695800415327162046756975375541356601164952594018268966998051951572753371249672681489226198938046282964992077660629567741890807571215230697390170367501798281339229403620871675666487528442005460588521426638419549231038382522902715174003334577580671515418584710161849666937735742877527334053794014569268003351641005719656694905647938201935410235235055488284669844650504132667354775968502197734426584009288286597202550559002530550506215855033968997074493260149779785758657286419401259750290424994089482702468375117579119829247432147634370633022196332222109469936706652358294371231030700266991930700187832314380498153790908)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2317654684792650663752724828168,1241477030974206207790789585207174434115616,86604365400588232745114841553431869065901580439778,34979242522277547823331,10170119942726233035973018744436265913624547582,706467976990441461613012686985529288561362543674904931,706467976990441464936082676447818970820880194375766491,5885498327293430839070055586976132033557816577214817718763,3249066895788513485110994394242670929375641646052606145331353882153455,1778780008082492174423419261198510624160639595264698325707643076142204675884831231]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2049980718654934184655195958777584698900072868983878817587048685471386094967590192225640851916957220846466528706114382835711279941219540060887710876911736422081893263753485629069907971735683621991615533333398496368643285817777218934275197602059739036347875435450307104833430736229739522606234950679489823303485434920864514144994800746921807529906646419570836313413432460682864620008090095405481162855954243498549242767466539897514589684093364265597283304677399695786915156597504582941847633514232383985847148516401420719945657026095867396321227169792266825226403916578176582231317991013523201305096231711773319282171906673774404767860681629092915170099944273975157629837935756840233645447736534347539468716103387954268829141422624753974206482701737452143417610270725543201154133632210561311730226979178299547653016150305849744876915831599846085816048462528067409746550506109205964189264967393741791455177442640882242448632151523982601491287752789349758911765841248364911216880405886750615857231151657853115555657639406892893591189883958029453461641454218480499767395589668423681606015221356911687343564402790654957767877054565518837940639459329422276376972550016612727991813448345468312549114453753375387511307437784000717299965996302082171801754610780599235683602679553582521148572337887306676667396304385920062477908938619219675131046458733668518307863996403411942443189092204583300632660823397306040581446882577485359223359717866301482251461759925876691389554215684667345436065639627191121442778227211918805599667317233495638317676508432253598356468303487930867097313869947842602813471167455427875903535444990718772933366585490728306640380339721048780836243760737196499022101694287388581354555191768733994142670257720551089224606701691852335655901299646521666372090955482707150333315669146287290144863339754337583043839182891760464429796445841728269824465840551025229645683491782509070430362004092354280825838083403175555523954205079341779202635704808513928796879830889192925802963909746921470792337957892061364166185659731478716863169178045352286303717547812832113323787386549570420758493422099122923532711216884139952906459507071867401273654006382805929049004732242123453657172859912315962044089762418501901648915731778675310837090603275887988477204532861172044257196285659047141703688043497321610454905712705696768654277224309528926931179296541617239527266295713644362920141844176423733123721226490687575411732447150604750484553002972031746873687669272513081152104456546521931935025484064188299637030208374830973237528376127603649729733879678617242109615012623863832771613083389469071240922930296926631145062938759364033849826865813744173895550317198026878129613940021137702261809822281805495678542243642881552133881093822763845647593399212176618626948336944)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1290502281960825981751976456576552062931584,1241469719571073368649050139701692616397451,10660997674617208974696049123632567726567576209,682505196100151597933342829556029439327440046208275109,2258249282040903655223216820902,1301391317702296012576015916072463194903240,599012073464584867878901352518209789796083772576666420773468426966,1723419285647847844222572155610,706467976990441464936082676447819413578865718886617916,275664604040793704572048190,706469440632955780745364436355029711284475496400114508,1470178684639528806322689103208159428236113,239280431275067546098651682033739518803,74445774203715784450518033798634328923,48213732410336160663553086831609599750137140073511796879086475,375211199564800931170520969027430758891867443456425291369213875088,3208608864590490951476571723556785666698801029445637619328252793738160,14632496456646534450540496816710664866726166328851025055990714852016905213034699838463]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 166991193081227943216268098370068761769930961561054516864485235337835785680486487400544936507814632112407631015551511045005221576522325162851397263342006877162118166753190685346879517478658510966106435002517180311936425367922827544746375568587852676055910533158088079228294885526150519275307300340895798725295340091222853542834687387095935627073248312497742701545031327711409841221045555829069790486007670405128660835753009391734946258483651195428918040353274633022606091621898769187422534939881634224132231464284304553608346048887621675058761317778022150656328785062645464839103561418978851483614210397461536127008886936565003172688901476826670332232047231180063004627448069463714004215724100453176290885304674366822230740279458613280816910351911502879097308244778209121942330512002576821093436740881765748726875164856462815098228067011103831978693386429585374137900905067490881429664474419888167448294259479112106749332717797118675811718421781785012136115078588613399552824155484894813459532542567884919480881377213214749202039664279156407930780124534093285780616208978126230894700415751234558474103292323005450033726603622896844345490831295080464526722745604620298229623899457618712806041371229789917912420903517839420192370921348807998735754703476336888986237467914551943335253545038593015206084731165843578299409074953459608828987876758312689633167148803364621176275981725969687243047807509624999724090878737720229908142598344130468849067179298034847153556186956526259324368692449437189199552467045221384331376417239247351482781400612616987550510861221359745268109962966167459773843214367484967361000158036731466667129938056645705015778006069748461670417934927745161421211689195516996635480092173344051838009134453288137482569416746930910039543185472838559253960017009954781931124276989165746627759347738576474777480511895160034603546303888821384435856197444800883561008358045170674678952931285198300744951748087268635859570208922634325072286688014790789352785716539292091614317719938361282226047131211513075558111212133995341685614072224788996625064100000738972299112318620749501096666461008191327661216736696011598019384568984784360870139234813412230391996506245295521322692642614013297007028505496908881459895184600298503856870996381549723735181282908395937522316297952210435318130311451841160350367462862057575870540041435167481933811410837338955568532833595428380386324867658392448144035009007758223816188259270295552451062139832862226779210007639082375131539074470615534374980620667080385789762729398470795317051009786371352010306840532894272161039366906412173469160842080899022713351769480914836210806802092225378209244398951988822078502736673353445432806877354647514883090329331451506471013266072140248292954418499460216745260342911716968)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [10527193203426025196173508074829728323439383737,6572023384429031527202634661338728516596659029690265457850,6572023384429031527202635229454177390072472859542227866811,10527193203426025235846827730320830472728073461,87787230499,84046514266469644029747850901258911597193925743979,86238766722465999137705404839821705759138881721843,161147239661600367062350985060098429844608164735125899039494134396813978673963877768975871]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 4983671199555334486762878081315637385143754542202678393559815459458711035706353921320945011217938858841142459985181057126031490991423104581910960996138561748313347028525274485091728879776731174353418044529591200010930759108364065283992797326389356716705953341804981447214170314209544014028529826051362201161624094445975055175746641273072110541144838800105549449449309748469458605315299948929670157201954210510077456984746928730250440411196730492475313813560156903656301824142862302089319050910734254640247040864637903474209000623579472337226586152578499443247076355102872547852508931643353673429179539803482663253216562504463312978589601677647975368283591751495230757988346286987592268157455410843282384794084438891319227236948014255031258295166635342773498030981282074785009011369783172846461491742200846681781169358178602738541048874282421259682187681745768548738287447197444557478083673848446712575436258087666764509456719003714808479272266449939771149041999300261553957519763180719783119598191504912216991405770318979232423339023692081888867355317041147276768180397148255102516937671576862233056984385035224320941617594198394168333748482874009222242663073350998131105537805199928476044201256523285763650041278170669600634878530955094097900745356671122507389584804601799269723512521459979717090678496795951552668283176718371521349051055616660734593776092854353606738959974461127749077308047006265992834350339009797159518905690354103916966004531134451970887733564346747907291441315520819268905290277431858511172536499274578275006350696098604852165860043926401081844713994606936008038403599558772163695781843006599410601221162401198472077507730704034280046330949591580595493186377745001197404353971745424429161366809404687035943721025712776640377746697653221183447406280836437901329563988698679039055085262052463929887458729868560061810467434471120880591828159793560542274519593032205511769637283931147015240800985632880100718233744025081975589659017498611465349609270545250583412263634668337498272356162226248940323786608733517093890513458546444028226456405485553688811592016324165986523543202721889915447559303269389001796029571082654919720385130917694831096729708989770653319525495682392121894972421351605760167427207656679941176358597018411539472965401092044030247453037558511378203970482189970893230432805849726872239637604186750935406799529434418082974569836749330404144842457143289115210994216737398748000000566859778874393804351212782310093074519082697873456305759378699870203014440226150189267726154409670708260945638842222816178271854342892095324694624403681811498978158587140716297195786902591732423890357944187484777761219268518759683271321867007967266499677235286154676267498975866937897289371999803847280172456127211168646306006688)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2545500943018565977942140540466,1764194615145645359965059906140765766866487,141775828941040309298793396957258570652321431770858,10170119942726233035973019630006192209055700755,393323200330411983114258656503457447752747317588489812360585533235,198060083083921819650912288443528992564,59060858624845551209146714849983311172148508583314226469394240,59060834071971359885296730929868294253860178487965920032708430,107431076002911968630141204710248497763273369802580,86969517541131449866155215730397957415223961409380,290177471098008828379387778,36003526460739339099001501850478339931220038789117550938347406382991497193,59060809552042706031042297522518725677892658977167806066415602,2178972847896652741216506615156427036634206766672795098848072702068470630338549759]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 10866264951470393566485370075907712781545021818644291104533797936957105128324703677891510286536008162495357975605194507458174318960759273321202835603561016544461644319868196562727379314664098134396519825180108656488779995123617392124678961508276062178042434473071872739043983650581995834192279728589361445848699450796773269826965637580607675550411602775840110251663502697153700412081219879818374270439044925502591799022235397677488265829924781038695005262708401546788608799514640162193083560375970486191991882201015848036917210188706589362119182219134500616546730415967097697192835578670483720721379330698846595150219080644756989666280737874443868131213353354702858408602928094303893190687911587192470596519816325563614429170441441736145222616919607579664276324183589818982124186004132891590358975471227817792266807743872682351207654544245153059541902397206371516680451982554148800785037688729776085750596519389610935033853907189889136691051079685649023901289390518222091502195348499978956558120038154046167232343639466384618932943467630720266991245417136552805667909218089887022392467424659007264589787903017017335869314039880608685946905035956015802305571457001368434317519647561461662655267275182059521316902056566632568915391120363315643926120363015062150316198937713466040954029291478703103543727510760509566567390104654221583851260310737386511116952549286311597141073375956569015500278987198637351419087868322474901060118761679529568429897413136269843557735184380038160564222594704256813329410157305736785662459664286597885264052980292887122448739486209996132250588457799399064061676949933742928628703851081237517033694014325294343536617002849330972466181119197744190651954952990861397495912019159225099139770936083915328179663433697696049407064333126233882126270521468957411525840122377211936687227754875717445173511590769247980772201033708822701065455624080789922902757606089071224696733213845221493386858777067512562153980346403782178241570243530422845588711743704157077497245030443897418967982525523129874402576801360085294138995761116303584537533775487845541725690636230231819197645218912801025717043890401864064703869047446573726378520550026629783203284923076597931619045398002845737143893399211162441665623890625934642564316661317797486808092249991336116284562610217622608496932861777598654228107379485098732272950733629428689632930111959589746663072478421348547682791988418461940333668899553275675694631064203915480103659740389734920808637050146639602300597345500917477615526218162197967357153331768363627671674035579224589690933855866847736042543645859106667754510909980960630228682140270202012608776304828802415373470072023433098334814457970771803407297167431438740671048034454975965300776666014615933451284445570422149057177525738269021027024326246552)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [10170119942726233035968183779117745695975102637,10750249691300685402224977927874652214920992973,19230002324312547075230335212017898,2674044787859041417347840825604,86604365400588232745025708661677484068088892348761,86604365400588232745025669976051256399955301751189,709462961361618802647980782032311272599299667200301491,34388496257362671425975,5811905596159550680714049172370166670907561580619129641404,3422997415334238653,14571788061912075528420813125353241344000788803122694096360406002465536994382648138235,6277859095045567305307983064610404424398833071625759185407]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 53620171476437033653705988927259692430606568008104153499376529657152558925004008795956286944216761548967932841037655318489483431148845040122308922949484417795929334881747364741825833753387323852457449318272734449193553814045463824540630336697337979085967334045080797051742541874258884193590126721995267166922832433394410298434230334126719124307190022010930444354024322559571645526567655190266686066359905742350254765670101747174805060455858632854297443215082158910653137498126499209039714704346984227898017605503327202706400862593777232262572668114517538671009500824109713093375069660823352445402637940288777228053572814993961974303511553978458875787690904859278711716860173243599141458825673336705875148450304454918135851205942208315474373055378074024722584066393094405293471054988107940020661341497759813917584182494786523279991763101952538591211503631165686229810663470013485829814777485399257314645620838705098636971758224594798302798038000964004314898406580602713212101162203947830630164025321736772540360175029741972699116250926053310220528298445617125883331979860841291390621249459963274751000272108146803829554504186742331715296435196002079700307083594115887120474845779264464752360921942762795686916916311259225141282028965628588032095521786325313128114613041870048268187577074435625006770820232412950273287202776140837195741333071423058797126022505921067814803013327948223853721859773069707359632939974741979530903805706788803056630981738524271452457686145872683757989322358267669240873710808030926012540560913558373339197331452166444708452980673604772032801638437193661384719176169372992498257930061160323930962272179963037277058725354613972268495525706011238379939162769244169194200774751392173527089588556623593374866279409188798165350951088251594580374849546301371361664940700877704442855544289731915500291987754185174478539970801398373635697847782379562564045053204973652924644786702441781349665985607220632766248978402544472714190627729897613732024851897126132666025962605518558224603564807785382295623051520060610103836401174337881351892147690268583953343995486716712727094107451305585751365838758747755505192885549046281986249083501685365514715927711561514934085498181168828270245726794289098523762697255724774818430216164648965011063535658885671894669454959433854430479871135249879830572665370158185453545296237414204200536200650756116932405048775103934702887852390957258653008416599294406076531129196250909606479298004100846545169139059089709197457510481496228132089399558373104559257619259642276334405657233317858074921124129207731163471724398980938429721363742346196272379764469901479112073193534975754560663334375613804295740169311632785685248429441660033743516842990035171952374247691629614053947177074005967642919838532769876)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [536499572391331548065741426900297833053713859353046638886310337143,286549954688454515803740934,2674044790368393086523152751373,290177471097931860954831698,718443889190914735476188253461845553107372974406359908,4404048226189694398574360843115824608005406721404263851641398656124832821948192853978022186220747504884112383]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 6732106167566091466886204000669154456576688624055735360401607837817266911095512663088287723374982132448346737986658546896371682372357489442155544331926234001406973483420849652186778526958859601499890782209988609477943118114195739359431387539945627112700830557641269595992718410603765019443820459671966178800048134862056858211273451221145540059266349051247844503669211582028403328321746787488814497037444663099186193543075584026529278053880525565029093212670030014106404918886287150244634350943529703399520591197962683282654174246624583938256573892349150808654840649819921215952690688584257734683485210214377889380080544351926833457210872496331455588096670746174644278396718633207936108506386773621585715204532316443259622044022108304475275512669668319711993418329943976306288325160863369397247840023675078585113253086138669328579991155870068186545515064296294423292775149005790938954215519950068877761811303183227784597665915404557302077262452413384006859893126774857826039389207072105933337357115880922678437804688209469564934323567780652669546797687649827574672338489286526132363653635173416995839915009678967874925471983783590800118020900645787814397698743136985305240738546673806151470680668734174283636359347717411964309461455478670987347559550644430374736260395781798872311819678379162311698011609704558649459541042446480383700684562945273457794479456033159397230661001822834455535725492540485721309559174058631820248620351975882290936126074293910646606821207632799869352786877456127427155239140768170282809290824153594499138073011763344513533592845701991413780211366575676968038901581920716712876432417449073510974341069092204307637666498501973397828411069753332481127878062884695766709197006953042946874143010248967730371529451895888384197296729772448242935898237321344681012083719080264268144342783619145254636385009305479071027434928743236459597885105148306388206082943688454227655036842023307128298466676094474523205085697903770312035750523709991390828243023478658077565786520838365594155843628619629405888438649997294883608170935000331880774855234138354116305409544880355921395496881896333258377690046984498037622030135648929095040315951230081041307690587892205510112233649322490298185945009847794669703152029752949693018557210249127318753231751947689640852443079072533098786103274912007384047853744558783007528708881914061229283205595412439474313056529595718546411726057889730317436196145182515778387646013596683271534578428503583076473120098531018116366433590519022580124791279931842827844392595251601187386861539435788957871632187203499122161052086635864614617872230536190745373294952936815502664416076745753359247416058953160066927222607231740290412018280762664637209512272164494690222340234282806869721811570670122721203068306237515031993050342409444870846628233484)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1241469719571073368648459933967724505029690,2545494897946691990631124458555,20852694203979300787261166489590846,292594584795459331929758783,58658976967267191816086633916905124098340785211512391617141828,34978161645170427616326,11240882421880427307954842308840229287436737613,2307795894881267308826945838160,133741940549618466353910266074123076576307096804448,10393405025241076673616617859693002776000158830,4197814459038948512,3505990070696793282939150490793,34388838695903512943788,85142640494467821705663725970874098450108167806294,6302340107929458002770602587633233337048579441751861091702,697488510930680391421137794570353320291773394237775277,288968250022402627994049967,880074277998710966774810968128648685036634111530458553,7160528628057776441398324373296289113177501234838440598977,4772391093218549420195484143605466535986414672617843937624475890179525,5713831885394198031957156787886580605058356809087738699257,1059670907237652680555058902017927172881112537058336255]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 3182224194793041838360791489713442641370270984116673607819575452413419746351896500927912267731642896011756160815609851532909898683974508705281749901456136093782160077755578307949561679510538246131116629702216277407078200338428632832845367335810175843321575178236971744587634410259426138321313030428503108285901264279559982469174881769362063097774571678064089265261110814096491904249674983661772240692299668887556058616797040618707253824776990647254520810532849790004028460542211754262616173940342217317698359785194117258452118100683758831168233949550061842521249135629975043003927195220064819088780896102775121714285828834510935857504651899660389001813981953789064176279172843439585984389004743752105176604077341835574328446891771834477961207166974305324201172761632663722578563295270064584564969874406590069275473147706933197113977834247741041001006878317759070542544114011081324138088538027499626932286611558154047165155423282306888259680031498255675621962900544053157834355881137150163990614188953822949530505615004849000918890098187282696277068122158408426533235321002548327756307653738258361296874260011341913514513466297355121769784672362802224998781347233953980538337349216363471615504307935286346436608416902313811791988885787184093434303137676008243717900067698356851519738926482829632210155544417911885596395638027668848314133301923947617416715918536195525562050527150312604894356336876350004845467845704791627846423586578443164550967234298803326517695153767759867898873466212989870764384619679871412431610737006356898622336304209908336826426535539041673210410157948550023093114907235572583609286779794053619965872000505344238644745923550473918389506596399602796731534059155431154037890246821112527684573168915414739884435250426649088911513576408012623414918430040517779031743047713971822827676590935015717766039860863757521172061169708320222530032592541341126793183634559421283513947997388693339578477733458151070302151393098322321557040956108226453470627848107484111979410775451442063144211467614084572665184650463576237539070678433902642941782967826724555273560659827729439459427954818101261726407508101199502725139183551637149118754220177462019897569019767460398621007599684449236369011675781980774525394863044689791602004980228076950350855235382790295781209985575793658084589393198994427770936338312687649751049158943477519737403103048560894032681955656766128133940089690618920492617788648461728469296171582369192305576896119537549892000499531811222755840510292008526203132916101273150741801124332717422557294096681950000096856865789249378592954892664601662188678143698403595673465062242340242285208134461225928171693063364196352196854507672670737584058990247394688947192168749045262142138082694050034540089531536873966131859813239589533838881945709085721511317860318278453686676125336838844587978082324729828964)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [582560242061844151702505726879318811374543077493428833782596722178,85142640494467821218400609688763833043429369306731,490411986557473787077135267444717256096260627219772332159097986822,28721050838808727389937073053064967,85142640494467821218400609688763833043429369241509,703476650655111424294287836899381455533050643652960197,70000334495513159825785004366575524585528552868128136740589951095152025542401495423571737398282215410,1100127254410550902105850314473242320011957597300241726268901304190544630848063346911658663935]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 995763430498569729047273795363623585144879396662091293530433055692126067631700048007020525030082285774378161703752387390146256483609093171499043113775195817274958186385275775189220699546058777987275157337144574540087873260228141226034658144279306566601384880075600119449945754980882814372632200506011051142171145157407827008067535920724477346742984660708104064567879481647248901107981283162234274976676487191733113968916826317147472951942117157983668089775409153549709437692108620356998362728977722438706566324438341864873420805839841342619659138367947035222936873928711826316746813554073138509926834990865085226644802175527090904242932531483012429692216639392009446467967824352797086038587047610319222632991978878811691920279095926623026345971134980813267042720369630501574428983280071177780673270485901926395164777925709150597399593909031013392017218286151531051774856690015036827693684983833879142893877070271471699596163984371193314720957596989768352865120048279125742187221279779795084713572892783788309590930852730210810668639208306490125571606032554752209893223347868792642558344389039949039813662056208585786507407059472977336545189890794115488956970529014415415616159172068378000410330486161838874240781488019533206098285828498581447722631928998214982303899702912851632786431523397363349001815530963177622257905822259547671933375391040231475587181234170042265261918512841663115494624966590012517575805717702419084193874362576901825681916137602524694793166910217476684407104999204067905134505071874281600477245907199212726573637891810308139175143378920886853494280735033378836725216122866706371564369846051545390563660959744968453313891377164746452565903282601463737548811594151119766346313526086424240370599401808612064696140258038432413660386239877609649956309840088153868987123452473681540478562041968433530523350798644829617514186477115529661278622661699127796037888736498261309646790587493524791961134453761116076387019905790831388738980698963150702778983683096223742862223080777139491178327177467891102199331184401612125923146199366027148436053499454431176486648024282326171354676006024753111623709601763949151052945596881121725898265971713333743265711004697488034235433742427497066942347669142815051646598012981374419578572995435535885845510771498217279283408015585837184143185296456793131927171635864889751250847613873250934731652196520507446961231296074048833238820715406311597765434429068648101553915999079407075862349128440512188295631690699724505182896951014912817988376220106122118011953535479233322941744527991767491059172547731434666501804913611925879786524894241277118320475589996998303372289239553398701179999838647349987420477813866440612043208600711115861121226310115763747401128348137959919032299752)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [10393388732234841457324293174897928838309273688,10393388732234841457324293174897928838309142786,5591082566452040188263023496383716633324997913936003260827,5836440508861127148676349941283277775140132891768550678989,301058688900239415106331088,123847632613728408281978879286266726022931643801169454245450066878566573700156367724437983,557761245882259897757641420056542760953397666455068204890932754728272046980225029105409128366707954770429,18661540251017669291254450748776959]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 306572869095101642729475414400489205500190917890074044464888810624450110591791613672545907994252337401225419805266292644984281007307353186420002614904730368155170264956257769466001197373205587036414528483123813951406683259972734702304409655802299635551368071588193146681463874994357325510667315787436421943804381493485796778983173191879108264333733152464980065168143596311344784844344007662348925998584155733151139750568178503701102413518216963832797972469877220209241336676298269019844027511237587175260131513686439581459557393997172648778003420619119594865419545618202441137647180848923504697733157549619626692100679179637241507410813942968191085140666862510500332044666356697920445462023663690779624929340662479705443487066066768164548521656793409705729987169709474276790082040731649867109175271072477233472252388625219187784797478140509763515657492698262998016407373753215808320510934025719999748998349762527313340960978417005864772298862213953145111238762996043626160102500309954842590738958956861261896515788869381723287666147966271862255139261574532923249964999532931377204466573226018671007212422349210174235598300715183946178576302619745555224946774133062996338033473578417737713492093292894613329109733136300044993342911256437602322495429172798627939011065359770475107388920466072783812151818493717229316180450129813113258400039201958705263921902286852238141408483765443924143736485774178631753799316268434707442615793937130278048704821905341458515030359524640888670142385169335910640698519115162364171552532472031614473638274473922217722692665350124956598318162192846518241456660162290751077401736622091976311151577417875666404508079386097368311705223134910772799338925208943184357070669567178298222585591475512183027630117976250020433859751619423173629542908300310284862069808263908509752207943379222066127697649355119653606337697256808351976264820729679003639497300591362495854403474841733643514413841387731340823156312219026959882930945083205651883376124127509865095271974574826610908382842370805213385195509875013304495578194237282757333307921071109058425289023324246583453288200712057225901549980789063995515646775321869511145342056497835065456295462717000399900761672236838925534062860601803451437077726896023543018212823497345151268372977720414102486309669027778283275746095284464405214337404002849495732521682135593642067578668759539452254852262656690095740308964081586462288903376911919334776597782570443445944943319523497184106290964347346005042006601966693140197098330889787751328716244873236410807351068319913372495232455277671536546444125070206125824458247200557842692348947288292553793989459522329857564881939524921548446078521290033901547941934210700834625003190811260407150599231565780666223038702408741360127565549548963434075522141621)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [802248948294559512599681754724889783712851779784303229,53838309975016425980992518988302378924585370032123617767482072,1268724210477885920083531881701407328920510,290177471097938423396426689,4630256833441719234,5591082566452441868459302347319420158559735916148535026661,48012865154803786923711831967128161085342183740610914856166393,45802148384375113222190796127178733910976343568476363825570811,636858276769302548279304417454412339890152900557207777458815493119]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1809940843061049760690358591193227443380192348355944227813275870992186406778719157641097950620985435679381910864409265767332787083959615306174296680111523164220874362023564436221686852935954002857677445656153704488408330648910161272227768203342439704956493476529475025204083309009144987297093859416114309981133217879019886499683214533639479679215236359830914963635704491671314432266382837755040798690033789254661988722704515991422532843874895468669445491667079175466983719705423801158368266907180576532497015545746947782652923094399481059152512249621697407783877102988426389223965947953729756659435056091653592579820502136390717417738886331494610718583812593104541529703327829360373562329759521140743396439327748181991663856553725619784732879720080860413330839961418499539866754293238191525998000693706342810468150207531496672475264816205156719730401689490631655275150964687609376241086587825267187601461760069245784383053387652631618888965830353677275997480990373236037983949184010412263112485553534500702663882932827885932951174512008641631847935744865773021264669038178682560506351399825757765704743873943804216169285105476944650149624294898532040747195338843853998186788002297574166824583114522932898602631574698440213941803083971530171622196098370925625074362095569551499109699949159328611122585787642175418547464673470069020869698947342549627648698461726266808758349204624642975269483186153333419783961925299229973514438104488951249199837458509333397186830408985040978359761875607854035106203290991751419833578032635677112921131624429648299255094506022658738237226139449287871750747108404449471880106498011469032681738877478025043366671977941412446057651311008114093360491975566251612702872939952358307225255977260350702611338703242056725177463949042919546141251052225307214934214312300244255640480729812393632741129285860362717704151746954098333140899127640677311377042379937262157300787069728278447688440413693888742613313143745831264288873661699481508613304376965600148721246232530472309915464292950180189079957991127964686075282934213036422835209241959392225191328117148524849099559769291818837607412545115263284238777958984273764514137022401268871786195408906542266484523429012554673068602790031214036405305973598383530358436419013769497011695233613927659901987281512832731144617049542815546669199924276781433885994951819066997810469026593252733380391406052768640127412866317282305017416420858203453501410526917550482528502202788199416320490852467558627282583927721040707693546324139109058623964354118831412369192364162192459685739926696241605347631663001353367895167965834927436114092898827318205212757065906977993687434059709627139630274991374703251088617418549148608274261959688848767389552975771083039950916703974050971435025076310630794620695612016)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [30403369086298324722732,9006439760495715875103389289801101,10170119942726963687999708970657642517112415667,1927514864577777329697266525598465381197241,290177471098008826504799675,362874541336017,1047155366479053579002421019482575464073223557152143888951834123901755648513605027600660817376,29598153083153371412730280750976089889669147806202319197598639251473819111,117879571651583325163797170232824755663276623592886339920461166921272679839209848817837567]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 663423852585260000409486919225287691172954660951547787772236853536518014877046106453116711657458157762747285771046780540340712251386765631761443924366399865528176300542981893771763307843897228380573063878824659111632364250125038568227851664374710632409007397501615523617873348665552220474350445614499576833380047206376944670262661850247056656802066801033034181387063279651866503191495871464731905748474155828982338871216562906823501235320807839460299998938717572046923817939424815275321591201311782683714734238933488528536029828934129205469321469740040445517155025220324121118984738555682964121071298222797837382287497505076662206267195649922021545773846032126225533710248540584848114828801229452046815989730691910776291840087784963552016895360990837635869617880123858373602592779119008951779010568690652832544157382211338520172501028500605063063535717177977278503496876297223928736478682433042814536569296024197396242701524264685252921558680371877659228225441747378975861875842924372038937509910761114281908772995656098984611236736371641055035928955028764575353268483082972168647550038156649224381850346479427067419079505862508253362057537472854252461933623148116665070206893467336805866517588428460860489180798200141865367375041931546136083846974682085439981897114384068306090969237288470164829651934331123373910606327180588308615405646311585689205198387688719218135410283099180936839626359003769751904659310253109994928012469502716860905187081031523160855899638865895884194330120500197307406678032769991483488322834019831755605114903007509422216939336704754728707522111812721539683458978136505977228646821993723989649405700649308274304991881271789773702191005155329130270181157312000407656845625557581490620369080326742301709339766202878766839096298895708506161561212481849792806305424288159139055948023380832238491422221441754485396679378158190521794976454542497115831328835857067155658538414041568469927330410144642099632851116254040820724342214042690740942014632083165386670878614480964881931434816361481484029162306711743479572842402909971072635922784427023629302423401463284566404679758281612917856012411532720553598719776437795549711529528740932578968680615725790527604760821631808479423215801515781919866100437543561305464145827774070441200076997861887878155262739654133985026517312889548833614735015235254256110049323130541690687679031498263615856436481274849974196296936747798665236055929161546160366335076977927860257097834080020894059114864117321488216045797769553542717606051286168230995812066495654585878216229482658307383705796875828847188451858627000281021927861119918963333725660392788573832983656140924427565599968794028154461204669809810225578888353775161427223144521440816256215901247174946845140177164641720266217839733096006162173)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1241469719571073368648459843792376522204825,4287675363071944346,23853866828577247933040782937155228,89527145406460529973011670232870900626321950992169,89527145537129624377561234970666635098044998706998,874085409664343709176930670245592436487051732833429316,72318220065676956907886071943874287442388094147208739955173209,141045078122374857839691554540161658545267446736893,1764183316707681188180141737106774264375295]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 20322698419600782778245272131229344764973004299758836796241371658642170572191549990437860251979297703581251626345820087549787483915777928160512108169376856782915557764140694767705772667963328574642544502775534995047726110610850781852695419387547248433925740664676505996121867380117218060314345001178528520886085479118973477693601405617269143855652089236131922612256753340932016953386777094429634644623887336553583741078615021150557195135844922464285216659391833208556192629766906693835426971223705293681459722660869476748574160704953247514862991513321008479635345937202810021963911045099352604555097515456578907830547240437414614779877330708863786167792743237645011405107503675086243986349420212200938441324226718564204870885361092578688360457676246599037026806130683728652836650967203181165324661490001932956414274613903294245758354394389092123587807928654176684371322200547740710857111516351989943307274628144767659788381358915506467439599584450972922296949549664257508737869329698382738014378748803302320204328428685597789064414794733606351506213567365002224063491970146731758205903414331880008293601583680402125730790773313322812312298879068554886637043900498533241195144493096906353328751791531667679908994292712491440275647574303860174547814383391804940914433036849900566021269748803235334281973727533432140713370274773707715318399839101317595576379697409746486029553744561525871515026673549296638377072176757470680370284711482589855966586115915346760626173924845445041788053101937149733134000606865292500007096095997543647597144290065064325513561665901289843502245760726853968325357704745072320492280437966118846669764630634036807658991801120378933240707711280804051929052705175362189859903697126230662558003415672008919506230813215111349682569299423658963483409385993856633566926832592961906900761018553419710308000551181124575263352139596344041544228918258603084949244908796384328386859623683564939053933020275698397299200130242220704214193665764824277071561650096448415546150108980772772845781941917228751828218444324429714769560885412759220269485212455154871556485452926385342097222569150447854821149349234492898230748308069660967654566925659226776497709321843745476855923062131079292910953937057029573692849571330296100412079389434504192641324849027843054398400527875475070788811284555936215353474541651477194684528742520650694327043484411846341038756112850090710432156328725732969223912220537691761230603516552258815312999541891505814635071673081272722594431548254467176720547318669736795435554591591078622940398179930571088301069544620824952793598386322098304902590301423498424414625903372519051876364667500938210781326434039386276071469673684255016480385097468945022722856838872553032704597786132457817695651935350302466104106644373337932692)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2258216636912406087830131107986,151546596627328292071345195775436614062,157532016840921140349754363816808376751,33650104160455031450032,48213879673579906254268929103061725397058366939640912028035529,48213879673590503300821891930831486960423870575961435643931120,422942885233823186605283967766078217046090923952678925382272084469,422945898267209034711406092457804049034409797058345945654402476543]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 16680953785962038127997422816150618903915872237842695547780510458438835481522449614235107672422047150651672188377543704067496428620599500778445078103207067198787089490829146317610192795606284288341709626109511983406744681327159713701574754385908053770343267134811838757488255356967651419700539497419769516450716886426872135349136555485426720449943310678162112323913787291846532545641296195175222059285275796286052711895495742553218728934403114242249469836633581361452030745407604054169538257746298088706385962439749207641058408014467845261938565660291976637040595381795968210967232107754407446550590322980683847772884891603220460835075933656523975998597280866804970315384439147549693333309376523889311574982493809460834379310969814383382837477928877425495669882880353023953787733287357886609588475140599962018354069812832926446786699684805564054815613321049938972567809103737553569974539077913541233731925532234012452291495520872461562654488409359753317368619425412176774923512589475976863789960150539018590389369912592716120349866069397911716651739706918120162000874664887701481025780997725353672306848615393232330005240117257040773127698381368188633031791820512658962886156924041128540427083057935650537221757648648257982855784083486554723021058186925514833316009329787647796136213299879103389912561852401073831585181234639386915447339408281504539949104985308609813136430528482736366805838359730023909592624796262089370672693316883456249737690601290505064450025593252322502952668947136956598433431064071046058235405325864274584929152491098898450671449246352011067377869610887634333609803801897792851851769713192003795470126582588558602381912798464802453929053218465010386019823425209054107600313990055937556120878585475391532939595542766059043657807228366384013415308833592861299874386454611203903011108742824031773420222933132643640116540031461660184694918044475061616343319297349957337969999619961258920464317506829193286724261277731061905227924519518350657807434613064094698824454378056474624404756273519301181058904953383556871817954070163992424546935488906338797000398996492234988622335180840056969370121761507679654379194558900583606063520926229493596325501255972296413280384962542095922663503106776330684257340987498800587245268771848127306356535303806920119301798204822856391252188089704045752059939827441009262073604956767200712492401343238610900560027205957102145620283552428517465205078521443433822715737249204506246069427864932218067293498078926675883808946818233063014572115997479697282886434414421977443008165662950827670587468060690655953741035091870154127585920858764541441580115731690005249676457467777864749862101439284457534118578532833412293794826528087855363277771920210674551516752854572160794744951350460352742922895900546045)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [25180320883878805836309066770958616097998317833874886873852185250120591927,232515310099859443138662068785467724934798801295581433507554561551480691845711,3464772798604706531491621663983599074914137872889250276455973471513173,10705631864023047728872643716692590642962459536,85508105368118864372634066808610857064678924315562,3154692271906957117740849630316750207839425604049911756804158946536447]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1780269367657597939316576483742993349795164028977085064146438332580511099438651567069807991621955294358606456898947513097661874069558688073025018744590573901487842212014510467997468383261029317055148365558592197885201915971578772522420344283273942698257829273631050644870801935830703646834673812340979823843614110747473041620964209843710417246077546390230654485857086233662647274241586693286966192156878389364101459472474385431504428038965316809471935085304428712854815268515437143613997816413360467157824488269657720767085423185210592573690873726132247845142356473808112304479568729876098765653570317590911140119279591703863142470627681013506643592021640153888192840139673145375542241983685974643774756753522621847706667734066746833048623128169729854387178612205351264540016478010062599007857364965407178618301274100387274063850152907848709250758043500660269237178209319789086897752897418761670547258255318822016822810669004697560653540885799517103063281694423408944903407550215780870736714994253154694353851436610726707683315569071901841268984382191209188286146617870811926852134917138544921524664568406810150895339484009472452969428963128089261821749084437290889526876112291618482223590535698859214107707150906062342544620550838658000345766213722709997647123699699099865974977262916838997782214166394948636529209282709139408416647531075393280173451534483212161982626551561611262709059016674270292323516150256814235447515321177360678946015820043360863387273720254299607742196068550473811933760126420108406894983028779669459447159633579840485755001890337535942937638426929625452185924204625106817269930788573456143400060261664242410549694736323191858787810541730444147789039461557985280321000351790399803814242226117367768387183419855082527481923267104483506729691866738919996868815256644162006361345300994362110866741147263781895540776408390116098007214477692170565936039550024079281385793038058844840983029732787804060763223250247862237810797150966421933918221675334043236192857211617731151222018514340889244848996883613677101973521974483243058846850933534357540946376574027841256491643147113006276786273966025425150983457834450556203041907282896753613418601574469408895857994494254761538641804434340956946573030238574350032258682052791273109158994437694395127772589109603984205393426185985584841966315387870114073576302659478355235691111710678099016411720318540831224670205930530774791214437472542672922926432517305271229477837176205722563163689660932990961337487667011283931113599158876791853790877002253164359135688041299069001633959306959882180327835555046436373442427478646786798403484915533782112005709239452281360832518063150880569080735953920794092472313595703734310323544525838882579648059499855263676977277058739800175220820357067499852798613)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [1161427590685002213775715448415256244935019474534722859,1241469719571073368648607471891517162483199]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 27032888509300174498437384286638533814858733623374267153389736831821153787549780770547911973986776282164141821928451601127652489961381852186835397469096853369494892936193164233968077019368448537371693389064720374711577949077355469206103412258009759751853037700336427193623571124535280302225556276016418935129535378464882193550989875353878568895323622489145704515857902807932439259177938035402832942393451444061925916370433175942498862059055583400673615461422357467262020237209056759411955886007692968253630654311852656586961873166385009490167593309026711960055062875400344359366240421812671309212118772210590164511675390702799236019058872274582774953844124013754145115755162627919201410113974016720310676227247991822072435689239374870389777719883181475472493048185190562353657524256675751443657890490719797177072145704894502194801462116164362570324859488434380478966321827847782724510454812140143754001222170050975813410681576867876329396728264480084749258713160449666701150386482173738865790853861291034263392092651157718860473048735654156163730054917606860190554360147418283266732380771359936064393806720298995617806745605329829558610286162487375545566628162794601917236170484810715801219064465233808714268483863957927865779785606003546330982848522844606336870106850920148560412182912023448945005360004056548203907786066105510567197478750627907170675745407887408121747251963362569462684905017057655984450364470963524127255000417219113227864109085504054791246107669506343334443392145553762336793767409997222201293527063274848030973633085044078041335760206604938772631153479173462515763505937468144983746230187549760291893273984709302022285617610474779442676913236028007597750373321637702335373715602051205283558994889992091180762789521109941126144676745753800018627309852094332449823347522195855230541728339698379031647721819914303621651559207087838385790692381281804026431253547188341585269253644996582421710726374952651664493507299267791518156741536339405882616736923333771781549899133570801081507453303942961753455555107312899473012063013782355483980157013911627741944591585568915783292093009454030966268728452085389720635710771664567645090517447586219537149015503364764946359393388099536997768356526297969433899976244644028580309208304654254405551413921688912088303226840285425099371261932202199245213831246247400832852924941984044515957639536256356124081786598009416283508006543543206188160209282343836726837620086897549275761836087440329639274748894248469582980664141584836684334924333838693273672043138113928744122293773609708636321694826593698778712202625409828147000137821020307490553833515442861893029999157117101671603433872890009794607165612566678915606286846442472476024916552860198874630972209241533714173)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [154208946851458850667494846166107516417,151546596627328292071237032418565778959,15482421513122278347953896031496114939576205132103142595923948089055431458945403973279,688509044870919329877196272600840327174230755631427365,2278016423395686491124720463657,10705610085951564788810982060663568458833194810,2545497315207927287948896792382,65086704618381247161384798578291241133167639962542145470721936,10705610085951564788810989144519640893397495781,151546596627328292071237107185356468204,10660997674617208935022720907879305911918063603,11062476455639884337575350416317164402725449716,2545494891157263232034050437109,10170119942726963688055321181673442325443473401,536486114456883316367801770366139506383512743715369591226662875135]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 9196233891523994123017131148782346108775234357233594857793081759619778888151556482341334344558969015593469714678959302105271910221832062559918235494386182470859722320629876996855862541136126084996480062270483175217695278400316922049286911888562187792366546766796445408282483483615051752790942479800754616254697245046611855354015478854859161931176598271996502214678148375694691065557000507247863363585715165709971071191301672134142885171097915174456341159556591591587437311691094934098718398657039809874628694571054291970417138507900704449216737919807671277603646575572559920435774798730598332186207921697666342625293226659599569141095306892127607402197725404083006256950456220075439184734321976459515002692100998882819394094866226698304343927742410906315113163077596236793973173858335302241986690207373696545120797058209788214111788079841288653953081231510796946662896895663793445154270407142314794746125379300579304186908217009152052665186460928219029105028983105487386893909729542906488317138411662644781145738459772126957380492979001436245997078377049337547503772564074979223567476273087906514930089007892725543132980833432338783029566849473226441703944544319792398873292262542839380180461813134286782402168240648782352865863869928947941331220862567013180755602075835399546830340230154622971243564733169583503553825324547995425878152136170389583086033559012039093228602429237653612882442819866940066476893874131242275100047992131942746377324504730958387371433169266334208950922668197833717730138450519375804180898499143738955404691676079190688286034043664196960562602016269370651497796750692554296446152352326288159591854864770107917432551217039295164322090663107600076993168801700195057262516871662579131727118382084232464977719244028896989738514154470097636085199646169211657147349401487510606577556673660129898978129965784387842790720106470434280286887748715296856337216437400461652016434003996596954349873088304768246982590123315732438047880473700143501321545069011498682889901863147590088391278793342673253098502010038639197681680447022147225306910363015790734624013644704519426593702852546652932490527912278320580751463041670379096893770773334341248545095390441861828198495058937995150609491001624842709293342533368338272070166301867365086626556805051167554555962030139615099409264463092356725463412444089766994553310926509595515978035682103428894232015147802090505995036240823024150614571948028637984558824526492429678809870478079666366048488460283994265705745104238134234579338540237281845797493156670363978457933800034683274535465369924284114333402015329106310478123723571211649845116589613466965112802428375041377501492768421358631523434153789256340565359667389174024069247843008678477786060650011480356791577463216065710702640733795937420994873093640066251342387577621975970617392251191000300345903213025624510168206055024313)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [151546596627328298564797268104803086792,151546596627328292071381224572455580107,151546596627328292071237039015635546574,151546596627328292071237006028944142801,151546596627328292071327181376927134163,151546596627328292071237006028944044500,10170119942726963687999709708527405465494614496,718440599696904889004612817403323865574131045142786534,3464728357928422041499628091637370781250644520482203557513093412483583]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 16298974000769480904970247833487294573604457475201939717200963149770314795505429737232116701000194947600464174002288178641160603347760901870307952036075662278381421211686701227673949860566242391674552530295571059770141437222011399743040133410688103241278730466200985020055444098104850988853501396066287899690838549369522493452335118143483533679130799648253246476105987044014467880620739946971528026952808630879839606934391821503492493220521095317901961823769847697740807916274078680783409928582738582710723651796795876291877766603016099148448405445240792303976592119086791558950758055380203561482229566286411561692239767556793654076332912782886847185554233546899323792711927848204959001351752805107408822479973122444158192795917056549355066003486625955409612529892842396445009058443565652847968946468407227936724434485996417766464379372918841440060832831183219858725817550397831920811987559881363333273857261411928881473662932478929349312548358468797327391934101059349046223528984254627554206484771289284118294816054989003347227914445809581224339463779085228092231557381472225335296847501344781442428761866374769451326893524470576954976387111389031087990843552376299549903710589609210983441691450954998242081513342661078051715909313784053011318790367535067498037433054334654886052289543152128283672411261447611719296010828494278661716514775633680793448149501698454553823699440750125143653904585617329511219850586884078995585810370023912606235200804813443949138300747924499911380630603210584366619908634417497271812761729536969718023355246118246710700499596701586301569969989577835926153324186552900705645991405246900745807865423991435593461568427425418916772609875360279050128909749235695202202581008586531382082933311546375310733930189456656786270610747190237319905764464644850094334868419034489861428388374312762329426292248845663942382039740902347320963181305069708396884082718484915615147406217929670458332566866095408759650095424688219498551348498132087083928281279616716690607289821258808831965521640553297606226713476370193332269171163797014190183999721392096769924796446068824977077750491179541892940608485046062115047783689097381046783032741025431435071897522666210595337165111092253607576539782877262221005710281439773385414017523893858714115388806276740961031697673559969772720001068156448789938182081893188241021185250274033671113356834568223681104772128829792185827398054004629799953588505402512810263340814060885494241642410708917780203133342826195897985174937199291904660839495889073834120923562108599864685825225120159898726756422407725000108225745522411444761485044223452782095903354015578583771926080008276470695803320040018407249035622772750348325115077151716305936625004042748592067686069538694990398549297863876955901065900618022422978507845407916)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [18499340408609410653227173587546699]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 76 s49 29184 (Replay.Compact.unpack 76 29184 108648080685287731154913283646987691900235440092655342458556527393853406731129664660304349182132224122411481455553704773239622298142042041734501541722129791261917222971255124156271572475815430829476155694906799072670559590266265985018048290476644052725325785940629205661494731452874573473778449365826099147882291342812157929596680349255942850546054578623449563814665574058153167451963128883282813325839254756447251942128866981428338685)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112346.Roots f) : Sat f 431359146674412535832127959382313439977946848258642447502473649192960 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29259
  rw [show get s50 29259 = 431359146674412535832127959382313439977946848258642447502473649192960 by decide +kernel] at h
  exact h
end Packed112346
open Q7.Orbit112346
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed112346.last (assign z) (Cert112346.linkRoots (h.model cut))
  have bit0 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 51 = false := by
    have eq : assign z 51 = true ↔ Seen z 50 0 := cell (x:=50) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 25 = false := by
    have eq : assign z 25 = true ↔ Seen z 24 0 := cell (x:=24) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 59 = true := by
    have eq : assign z 59 = true ↔ Seen z 58 0 := cell (x:=58) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 89 = true := by
    have eq : assign z 89 = true ↔ Seen z 24 1 := cell (x:=24) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 114 = false := by
    have eq : assign z 114 = true ↔ Seen z 49 1 := cell (x:=49) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (431359146674412535832127959382313439977946848258642447502473649192960 : Nat).testBit i → i=50 ∨ i=55 ∨ i=102 ∨ i=119 ∨ i=168 ∨ i=179 ∨ i=180 ∨ i=228 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (431359146674412535832127959382313439977946848258642447502473649192960 : Nat) < 2^k := lt_of_lt_of_le (show (431359146674412535832127959382313439977946848258642447502473649192960 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (431359146674412535832127959382313439977946848258642447502473649192960 : Nat).testBit i.val → i.val=50 ∨ i.val=55 ∨ i.val=102 ∨ i.val=119 ∨ i.val=168 ∨ i.val=179 ∨ i.val=180 ∨ i.val=228 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
