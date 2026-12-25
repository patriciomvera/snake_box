import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
def a0 : List Nat := [2952957952,5100441601,17985343490,5100638211,17985540100,17985802245,2555188035206958122131335024646,36243148807,37316890632,39464374281,52349276170,37316956171,39464439820,43759407117,39464570894,52349472783,52349734928,234555518615963271040208913,81367350284306,151736094461971,151742536912916,362875617185813,362876690927638,433245435105303,433251877556248,332090902286361,367275274375194,437644018552859,367277421858844,437646166036509,437650461003806,32988838858783,94561490014240,94562026885153,314498179502114,376070830657571,376071367528484,376074588753957,446447627898918,2773092081736095757299475550247,43223060520,43222994985,40001376298,43222601771,49665052717,58254987310,261155133526670056934871087,72576089886768,424454711644209,354084893265970,424454711578675,494823455756340,424454711185461,494832045822006,499222576205879,499223113076792,499224186818617,406868431507514,547606457192507,406867894636604,547606457126973,424461154422846,547608604741695,547606456733760,217721826545729,499231167189058,499231704059971,499234925285444,195735889154117,477245767061574,547615048175687,477245229797448,547615048110153,547617195724874,547615047716939,3426765531565534634112317198412,59868352589,67384545358,302264220284761723038928975,204531980734544,494839563456593,494839561883730,486041322950739,556412214874196,486041321377877,556412214612054,208930564182103,494840100393048,560811335454809,490439906398298,560810798321755,560810798059612,28725907549,30873391198,27114180703,30873587808,28724793441,3505984024444309669313946652770,62016098403,63089840228,65237323877,61478113382,61477064807,63089905768,65237389417,62014984298,62013935723,65237520492,63088726125,63087677550,292594584795459331124433007,239721723891824,257313909936241,230924556079218,230924555030643,257314983678068,239720649101429,239720648052854,257312835145847,257312834097272,222119872073849,521231064535162,538823250579579,512433896722556,512433895673981,538824324321406,521229989744767,521229988696192,538822175789185,538822174740610,503629212717187,525629111111812,543221297156229,512434433659014,512434432610439,543222907768968,525628573192329,525628572143754,543220759236747,543220758188172,508027796164749,244120844341390,239722258862223,270509660278928,244120306421905,244120305373330,525630184984723,552018464051348,521231599505557,525629646016662,552017925083287,516824963059864,261715178131609,257316592652442,261714639163547,543224518774940,538825933295773,543223979806878,560818852565151,556420268920992,560818315432097,3605031317730906067123415716003,34979242522277552033960,215354408777781021729365785292040474801,2505883234541126942918446223539,34978215626779613565110,23691013249843507026472080642216120,29207769246965556232466556389691577,2377131425383591417018923258075,104431194332,25638193851706012204881109738426590,1155445301471996281133845699642453113812280022139080938,362874539479275,51629088932211913267603939316580580884648539109938065668510104,100672967066,309522645737439282723754395,37782409059734381924765,3410828221294944781121253114520216148374317227580346507324848244724158,2954469118701703615,19230042003677864501925362351018434,18986593602028098464058569273708998,19230042003676093614494286234063303,168167545173402494573325754582850146763,282916536617923474441277902,27941504788848187622572061569010797948091249777765975286969435647165796844,229802868585088174485999850925923338958834341991094578307402418884762407211519]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 24011875756963207237546013948208940714472212175334827225478865625002395739280166038019395377752033381735158592215555700737431511290328852628119237271454492617192096642105081653662605817043923686845120960295450492995636072380770007387664304378940301349439514642634917729659520954604775808346985913407164345601022466064087840259991263652774589137446343527569011407930084118913524753525958044096277428088814062332127581454883115810796466356599151170989019836017644589186285002575793004716353369599570870474265363651620320090485618698208678243509984460503210770889677993663665234013413778951669580730249253655107432122522277317913704475675097299377257178582394856331347128792727668079028567304384730929627399314832552072018362665104347090548952969403967866165498511898378239269026934175680307884201049274290464033569229205187993629452427677814165889250030709915868129939022276192910624293226225782814878285927323410435106844941567910628706596997492198701532763474027704234699986275017711893078774132110090273417307919797518567193591526333868154826417023950094223210880905263850632505845742292600696802321929598614848991927442085244118321070016588396342413907638071510530854279299905138054226008529624973220598112469447655388954584835659655510005380180356903506280796454101819898604998258462762475157903056311466836483996958071597634799577133391711037996591671090664485062199726487017202811013552028623487837321873447841620535151436552866433533984091376640942333132710298441780738814876776340230972146281176173021771103478499484124027754345575584489981083071759349760162402619315137432287222583692471268596130223676173089269848539176972197713118896032818869745534069394511836219826992112371642004318213626384820338605542426304439154364518240245288578340670598010415048650570881261203925534079782703408309655580284331497671910775870211061086479099679513678982403237330056326495115564055171538008892902838847962334703064544348730135872775177143720411954398446416466658318352604143673335185752444672319184527914646062773999781803388276352682490688650470700487728569549980808497215564054524009117973792628268367794970164583382343692738869911236271873214866998426406563805513279005700110962231649104201928995549070686834062102143084396715470277862453275410751824016652431921910723224596498399240068311641868509854039074896637841847243911872123666711498955312339197800915153273227964978475747458583763130000341316903409442381403779576992218378186030337293276196531759848878143949286334014522326432450027310606614221702296968139827824785989096141104743668274425109523640478971945229090331223226701009742990324672538115082537923777271607726281425446539204200706896270504789376721500253024396303277287541324322301777285956428666132713049979980698045340444884232932506404566767414331472164220035582822664349225093993242446275959776183628909039454341021186944061820415833088324394749577597203000788880529525468891384458358580214439958727853920177754721262453857491149110353088624863091249424926819646989540694141799767559675071677628174640608911206448967075860603772253964898472859117146077071901312963910292584020868670376971603027664217463223067508349724272418830151365031202784455906073710503754387576367196775417939294217751861625092411080785482584194289877673634223511283101710156477873383105253444951916068697330280967354081908206733164848747720338370288454005679196185468885575623887360941214990644348836548019292484266696282390790444365183963175461744655217846090018308542590284706520304336979184442707892232725516829532880898)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2936454720192221738,4197796909267751479,216683068509422795756713332116247745081,2961275895916295804570336170556,3713943436259563704818189144779,106578547404,79197344461,2495977296375276779626302706382,275660325044810118420927184,103895569105,2495977291504255218555460981462,2050271725121960331562876932907,555392668548844379681158570544962558169912,4197796909268079437,4630230444090430405,97988940743,702417250936701974988209596621947532743627,21905804642929782867002326725628876,4341982441927709648,26449272380167453095670386950083537,4341982469310223315,278078619405901543846155220,324003336069792754383098840,103894914009,697473162442405453563594407802656181048550398667985909,941976033597792944112713909174421300777978,4341929665369576446,431012047918079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10876898961322154338966493328445952531044541251467502836587507826535261380268757048520202886154348726085610940453337629006869240727483135630821342978359214517772847206421527934182785980586593504673728059041278720883725371213662855347431874280523114706991398249084567520108462881595573160838192196533063390728343015113151966609892736617709106375392055774157894781841736871969621176631267690943402874943245200726401645383806867540219657989762750160457988469359555855955476190240884576746019604144215513848681348494012926035632576658504288734110739083825938786093597905982229531091639859097602060291461452687421978746084431204792957745184921377581750129963110807069779706665301749550347239286351362300330067207674701330567588306124409432037092926490481535607972725666201050425520189258447837556690562262736277158130985958431963557615795979139563452457777638558268954580491546401883088428459659438324749659779081287401002930978547241002631126682120111670311584850546676611706033577301680855465175603958785210884612311775837042748719281651726672338666485706442381962098490890715099832959852132679377900023389076707670975878942994428186011742563302393945397989643662798653697682272873552566941472876707820838206122249866832131697134083288462242343068025821789597058997792216237333024038785971734585048453781682909810742660307227990440774911673945594690062228527082877434368531987391854679018348193108201546014270045036115970341671687048349031444092147642286933473732740144483825778583622033484457941016355048833525365477273261332519722955426587435059602590351077908946493042564304643621137259131551857898891224191716003215759059446826270298239487937564472509082492845510536321850384842040722376064658412790380748414606828351933999192110141681148452110510921604453825129486776233582794169563957066160863238192830892371162757147419309323388352021318842077236225373188120012614829665557969033142402864902625247856082798741208666973461690214074846429044343179712356796266976792857685368234220345933702290576905665509753947805022876228340829455186060224664379693145198135124987902464767354618059977621965930758609365519265280510249784138926504521834172388496038972095853784223557596636707819201039073705814758768409747166835368413501836649372106934839328153281537732596110977851236522363546859387572668166767889245952226055215962782653551720022905750310056977503195727761023868923779619098372275801115468507623211711779784740203669905090625240040149521031271143291444363336384566165053910504843092432410729624112287097546009969712055153582293231463533015360315291655009693097030860353796095441368522094212849337859810125275631092961903626938417970590907534168540380796573174266172894870274287182876672367781518001581883170973085559681757464095122810682320111472973996838986401710919865459176866950203788098459893000781566837953219679521504797306004327899133)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2961290400074327827368266241026,104970097667,518998212318212,210377888009712567668020236,2446452440215818051571854414861,2307795899161452429661767341094,4611965324179248264,243268277779151964737862000715972940939,103894127756,282916093643857526792819853,523413172360335,3152887014432806033,2258205755546849496736717968532,20203726428559087874606951697945749,275660472618762708097340566,286549069136639392548820119,2446462105866126093489504064674,82419356836,2921676318817195658571494266021,11017891217038690042460744347674044090185618608,3441134982770562226,8296459845060894294208834325971520325018654123,158861732089903101687927846160299005356,5591109507407713766431122726492526620439964196255285056949,288958951782433206418216374,565774328817118109234438753532487347500886221025121727,10661046711171176996680558854362302354944071129,5591109507408115179844696277709074263368871866762392704485,721437042402610792590754178045655627821334221421745641,3188933410080265707,5754245682463136603114164699635729674428159470,1778782721959583669084432286466221807083384105960453402138825380693429388526687743]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 160333496837095983698928232110088064329273691328725639870316157930215575077696702964474351836901364642425572623134458362614276505822134150022560052014209874913455922649725226764345943683058185564882446117054514324100475272365314119844604555708861050950868825251473692636532517613523729538635196745824679227273822882873446993330063083109182785872007116536761738978352841867354045183709338374161262100434567768585520910906859562825160531109937479291589284014333207580325493025596276537034842863763784750301790734734055600807096678167974762068080213504011108885930503748213857091264938294486500080400935287190516518142288287507109716312393430346922347666393786521203449755573615593730537286474980457202735293909343279088803234835160265856886078456127519943153117877635830182602685265106366415463741667400572278233516824018541838679716246173235538486865346177258402347212004250104097814280427301594185929096206430768240695485957888380583794944807629030367607570318125364558643132244004159253939817755791082059537085900039347435498212505287643518891915719631695375232879454827692558938030994933051598822639649129401757071612103133231466420813581329655926735078379113747804564424153503870732444173721821290573363131590572630079391990748849926738103400170722230919037619803813881963829308016503682487033353903609012509187986639510647800666185946757852073082024808940194619902336547116945212140534679820938742201092635707682025901650136392741522044847701175302785130653357269854984867827017995226528621037941452489193149617271896550484844137362033756408340226937743621865708525842576391800246252255587426070729182083822268874177628205095477354784151345750612885553120125007420334732850380982259850414339534184229168603800136187317210310910069619921048804292118505690393470551886084957458727626136087712869065876810101412004553094276739412226537970628972593494146296507722813207840989047403983945749701989817250768520155843694472849986185985665819825983014459631594443895464599454517511341185914978716023651746947723716918219096637904892696906953773571111404590193693679838826972328881627100533513421741048144293606796441182506870778039683314096915402348450897527056010448169546605865089555655259967288227315181753051314288600277848022911458535613711927057002342325330513399796231845306373517280570881124654025035683442953765850680032386615119814507579398021431294492456970101523168808415727269057043499688795057993574997024266076482676138553761142361935915042821595069081130360415182326561794097313772772711055002449937995156859988610702015710949932007584336474982714255786271290196832761276364436024864037512269525458963602056422004881758444892788825398642748291128749500617544380316477618207424485380384240734516158863706215326180267287919654153552177221144009502546098008569007823106582947397538447261287091198652556685064223654347546442903866958421799734131164718)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30343762473525658146405572968912404,30343762473525658146390179806123541,3822882163258920475900126631506,5591100520268636441569625656694257363107158119594317780569,307873188058714,164179049780723668208905763373005936225,18986593605655171070807636150654563,682507387594001094755227953099912134013753626613454748,4377632992451008416,48012865172760891898518430775588152308692881953412511969777608,48214002273227194431518868237471676152223111472861836867606488,16726827605157944072691364252235330706993256419,2377131425383591417020265437156,2357320750893097979524341405674,5885492340251750304119793401330256923452192671726505924607]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2636401212046609129089692999204536487164488338738966131259854976127656837328316590620796487844019453507683994432879375394801607061778317719326531263023678366911831573219573798580315819289117484334872733130842848151178342249661557237657949419232634068000341401185747135114776349451193606342058490936319820687110305003687301120381960489030673785051132642125387866043018379117180974470307719166871630418891686449085563103701367981116147039973523208187126758265987216858028835034870793034649759058351378163560456507323348804788286528818503722741534834742188450687479320881682635389888294883259118445871814584790949299508644015384706111476618291236004622902119649837047030783286233239611867612607795112718696676728424821081990557952590710710998965144134174130703211516419178062615193096050536299304310283358087481558315507075745467831151123372802048898549725411351769820690669639559107038780960266037072235250354040071239913881003141718733205643003556189547771873979554649914112898284347096822076435185452760938848338027763628983145011344942691846491538283887342806916219541948408820875921498832582475077865931285209787075481770406705415125688689671735694212669871191851736646834325573663251514914735293158662652069778130743291232043930352371420574220382912329673967399946359449702295167471038421275044309439348369268796472261274046853761877627437101326880635012193958931429117806100924689960496969960847663927869442198694748552587016209390435593108574398928418444390172572175206122772639933710099292733203254386394521832977912187106294291127978258097613508159864839795367522148724673507753806443988167647069635968802870642132913897484108121669324458211281630569954756667809914470221958264817034789620112601444583129032716220984150236604770657241385965721870976195414083770324598963722413066291963617110867808599075847246890548813229352464438142185717842160165314867703300105138362499202484861699052672114329254368858637741016978853330819975868744829442884084854212245706026763086666881324778091741304899237693819466516653820854617839801292217840962451221795195514138770071848416519775880419518968638845574473217261069960450556466956461906995414986830425215209316542872112803352583338129196804358032927180798003930235868105050810733655525045565938126937520010055931535099287897491342842407082595002192374163970308969601554108318582462011188841178477576321207967081524060851126018929735671731595072671309980529140397826436058894619140054685061431285559405348652985063909671732733852455867678174369161204033491670938493924839267372030574098374507989453082929924041842223643850976104297638696998152820538863160337129749900308430536294545740079639530456787128163136684429519504508099612140837897144778075738830372553767190062218303750743120262531977632024808631244172560381)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [371671710275657,371673857824842,442042602002507,442049044453452,186922614495309,398065358510158,468434102687823,468440545138768,68175895566417,472830538520658,402463941957715,68176969308244,44297197653,44834068566,45907810391,48055294041,18524248154,19061119068,52888180829,53425051742,516825500981343,450854264346720,186939257493601,472847183616098,534419834771555,468448598136932,472846644648037,19472866352979562490955593259587776,305893063508708294593485047,1012751445930284948023096534497909385926912,24664519331559785291903621229091073,3567081821917321476,4341991256812427525,874069327749127980372719509441092577290835476302993673,18661857202358074780626250164050187,81882421517,2901866861222343975264251549966,34240327906622092482832,2347414811251364117980808157457,1263250449266675570101998883032986697603347,5811917570973082352400554372308099875890458601802552252732,2347409980418512540864501389629,2347409978203678070578088220994,103895177539,555407290543625369102217239186142711126342,712438941661761319129122978921648138098335489594693992,5811779868651288982397832540477094129375499712600186493331,638493132419308924372744205047459660265854477470863698737611544988,2396876800168555212241112308129,709461497986495604636358513717592922036393972768905651,47610100791755182750814023465680523879522412756862276552825322,104431065579,81882487276,3020697013079051043766211385837,4995922297863492851177140531168956361186941422,89525272149299061726355932601156358939458326960631,5338707936042398460286403048997302146375980322648022008811968671193599]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 135429037674567759108405828841995796115444866186152119640367415087653734523343848820816227830133731893479383925601201684569836158674049187702498836531290937317666912853873033883690443843412612899551389919709852721158727388885959363314133227973106096093810866350489668255494356621052045292661242720437173043763064749287370606732719029487086314309023492323204930682324389771006503494484523728173843391408783411727282999277360236004921275836475539573015352913474589220431832977181874180317580444917497068166560146028287124826585966431244600300881690008128676061067289026349099577528899118941696524973733262318973053198817281970032413051739224915171551208657497314360743415145688655315987568293859794761076247718880553636916582535773034902783220123333025501670487106739179703170588254536917331522201470013972463483307567019881634919026464122303424604304597065806921601108818374115838176537715723792285229745186815779725982020376904560374849066016039144331118176523263080340938002248912005305351643338396454421915378079169987216606068887970046591995022905027772861682097535410726756705229236978812347413045611901515202872357970125475814198017116471214512966673695798931766211234475951074460229503195873186477775203154334849045807307862208042934367713575664306510994360885518177518491597725808845492716181487965326002154260305364941067380971665943470509490577368159396970133388845807074493558004146313797985008483780573343831145861218520586239683788310293506575810645326384203482675562811984569726245943538777140321716375755561628175073125467473346184098852884783274716403574509559444933009946401551001885490426072445460930044330716807106785462348705660180899608452970269491586029645907776953857406611171563212873107879170687210044946452406353682058637505963748779304125087290851043284647155911297021688489041454543612423457318628132173646559069373782028614996790799999063732778665953797296695759746100477648347990520395638065778275711023957764386285796757559964926168242794806392610344206864845656491489164363501278801604957442086469221657610761913842133916751439214317757580770404488480979715964187427299447977763311607411581545477730397207099855835491356877102450964023411574419736657602560485203071775129967584476417291559094744572183494531414268922801738244627025095466788551067694611828828086095718809591432639505521636672285786706421947171589452633942650013927860257115960530261905408922197182736400238772647595439775208195935847678643497963189772455667980077224071226937299506362112021474141877606555294132464064079389022006959783010260553453376308617127534019996233025556112513013761238884426538658386479418952717370640731678980776595947926455444006151820248562551240964937769726459790304427329168870389726346319432147199316198858978964540794280337075853404279348911244152865172747478176761941195137488555840289810545363441672933314286446668311843407173411449256503257328050267496252165220813637545343656079381665153686448)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5836452465403658050528989175252522565680983240294948608575,3747425926718462529,36158879098365156956741,609853796125914654684709537496210761521734,556790844073880174728568011323508260749316522533657166,2545491270726403160798047640144,1600811880881584068868533379005822103919185,4269863284366645842,19230042003675797926036190818507349,286549069713170507958983255,290177471097986838151273049,5885498327658716816744919945960714292253877947383847000765,874087965418930104033813780562598265715814910038055614,2377131425382582443562396588740,391726944347363722351876812,28721050838808727660146453088639693,1927470994779311340275428251545154635242205,9563490619620545570668842808583138072739115593808055704295,2377133834822506478569727105769,2377133834822434414351771605742,4594197220839594736,394958459407076909266781160330057225062462981144938549032637373196,207958265104708091114560269,388377847542945681240860251574046169894210522311731628065121573790,296214720381463022604000160,290176585582213712229702562,29694547082289489932958753247173540,95304260518,2921676325901610179561560021927,10393405023911848677886103648689919009726077870,26450569896090166683227839615146929,33945594343604110990259,3235577048824232335629063152645109214555863717294519568221184022748103,4486097635643104201,36750111824589304536011,299847549129005195842919373,3614905818512189450881324948432,3822882159716677169009312078801,2522255505534131154,1778780002891691429830655996922415775800152068254948308078110388171463768506833889,104433032170,8010912958197111320735799128945581555962063381307087461020937189116630180987903502229828433812467,29207858387111308275096892048907252,292587943174858102172457974,29370189180813875518463]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 19009674789792025280791309329128974209332679235960587018563785092913491375586586327462902994950093782031260709045493789294316465119836681472192511880729225044255739434740562000714698740056937739602231504245023139468556824235483836415336324120372812861846142839664074116783017878260005172205347995359799355723974773370702231318316827099583847470535315691573836519285533249625965999269046255619161954036548019691809179936766725679163165144753795009828733960613582895456689066488941249345071471941241690978401284615757785232017683728631321009942875456727523291841498452683668624380425818050133006849228405181676948504545824787122914537150789779918243874281163377879184661863514618433060635173482754371878419209804957618287033455753920325543961163600177894997241225726497212105427709014268297166211700709982218933313359328823564076417316387833351460004647668854319053640929872279841799646766414447078268798417398178969991197717907604497370911560233808616213077690301026763047919996398019886297458523898050435585832705044734779411027919644351827413185808622190928927031802479426517861628728574718953799204643422646843812667510975629151025182169640176486673022693907231577994208341375988267227564758971927375735807414063009772942175488983300365711742745216694802095248268115673229419091629465287209328786055809892967895838787028917481758097463710084662630677841188041626531927915062655054813214145083661218831225837309450339201002285451952640521673815014444004124027756344101663972548865432813953412667146537404334263980355711908592140820381409678018715342745605930043960827416180116336660279855784486629057796136428511664353053569684804365684998864678582162913360516440621039055342384423152337738698123238580603776245098670149692054735649038929627616075036618657607041651706067005298353442168386371012222871419322976644882618713311122692825127035487038367485460192659345489253509663160447711178324235279013267498970553715940856509247530646247326877043254778873154815877649517490197627537731096004364915036427336707913885749060536838152917404692798685504245161422275483009499311305168056472234991194371907323922465156661354925528276362725137821975603475775106542243340061309398609813730898252582962683572481092658598938528376514111037936627456231673117983296266696157787790543618198521213347744243001868528402711618990164276360695896951864583226659291551781836363229148983816496055384819860626092770091315263121181269356107752451934047335154303783620029006661551677463156995576078314072125246855558065410260616183918418995617398355185974990721524777155427557117363596240454231227212149991167888561641224927056092791378216527243502699138233470048295887569587183206842229973200788675346184370093073778917015867957146746737633340520825466755053121296194941118630362917742648730286080634447250446712091565117736187006343363716018022775239089415282221498510026664798978574924)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [104970296320,98525617153,609859782276839714680681712355828711103491,536609459641349,276871464527756782629985289,645083990818707806360063231601324667359024387043365429256603835413,13964407559201323686412263515626309661734202553370055834976075100636393104709380021278,2258237184075844306140561382436,104433425445,4995971336412114569329162962753077525169314856,129351325571042014435243769446769897285364025990188,2258209381881208303632889715759,3188867432402394160,14361649575358347492673321542261811,3228681828276089337749663063093,2387001090903975884670942452791,265995560162541912650816568,27451890065298369715258,246646253002008618307034171,246646253002008615887182908,1703612241624864673082005429310,288958951854499596549299263,2367194048947334371534910790720,1842265156934464866651636931653,514870956067868577825007570218349883953177549671046231,29207947524839798992265565659470936,3711405942435421276,304685909243114665285393503,3822882158535977461900843883617,3852592719478826588498422864994,4732876081541849109414503398918757665109206950330235952230,609858453048824120306033383259144164875370,34978161647371866676332,249068089192000993985109103,3228787010726056543801810558065,73780429979631086464286838050330385524,4030868183987613501556514036857,521231595281530,4233491413948603517,3822882158535977461900843883646,156867971275415598112139304237968661672,1285062418415653518344566135401875246226626,3882303280421675715096001846467,284127085985065208052686025,296214720381463022604295370,296212211498161584084491468,34387775485710296325328,2891911354146176302836537760977,85871651811442336806211404657119702258850491211017,80271875339,577186688658095838698851144396364826483981,577186688658095838698851144396363752709390,23934293179215320271280145442086162,284122953355836382491548975,709463692335580981847473562515009643325766437873851752,2901859605011005062282725367146,709463691086537803568541471018639102289858586757766620,5762799892722137086046438774759074492678503848381897711084,9087559495390598587636711092788718,3902110321050241799494387834351,98525486576,3634715272564599660116177001969,9006429856976729847761464507637235,709452725631374719849556614522411585478360465548713468,577186688658095838698851144396364826484223]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 50820910990133494619242653726458552029930768230664819078481185870346621480703438943760753163030561165062488909404807295742440054269217727216495238761247627781325807614486357483914647408604728085815168114277665835131381610765689641154389467337832823968914813040296251029433933845115241059969148659244674237454793662217328586119412928451961609115283769494649910211327486293589347540542450858539056912210881397386507747429794700796405174768583279997066541432903942781341405240983693824866396242896737900868233862084129422047617207258879615421468941989852418289645777250707529296972702351349639286430285993142118469933046160134328050198751485307731508604774615989416205471761227983371403500315169554159170630075735505560312293253463670466529467529482120023374989659866974280350131427318685863079072457835561758418624939492456541832898914514170813916192939762332850116103039676713548309647528142273390055642693197213115779445806104233778425377715031169870499679599819006959048989144414121639277770810993305378629587878064317428902815842257138175233343445776859885362048531580828663397466359661276246771623688541920015480358092304850186285628799972276930491523365458697118000675098715681570989143458323663154349577427850255401600111434637757126496371731270093198952566369060950992545759553976013430366295979271390445982219974983132436080454159794762903325782029235263801077901009231930624080964765644294592986414658965801807079621091316226548546482209471309939411239330390921229392946446196935969556270789453797691964942049182808911636828434025508441469965385794308357006154168301806145310403446971801573097188440025815414471449006037307359435840705742970779051327215356996498042717373361569821298672224801142249206635495414495387597875405658122772961426686515800461345482177299331041443278587029123574441849786828708263116036882399663238562091111833486018383342659615569220586973021370027877116879995174517098289520325043305490821651269319294558619169405938551351402432054085676968898290705823129899943251887809982298436261954501571629264801332185193822969273684155982027263902440325935295818495027997190905096485875737198537277375254542329177032219548745307316252837957241686328116424372008126176505043062693043829551666320973434280772762004436594108162734236422357714387360034576335197958814854465223500884267909661717638759006013307074163488281183890187479146017753457745544212050859623629001891017275866922142329858732588443652119896392320855177838584486522688598179297539884862228446645373300720886569860439302140936937929990637807362531474828536271406890034365742918303749198569862723352588415623776393697769560588091225205158934667469814805463772829189658705866545308774736351051339853157963601013508295798611413056089734895938615002234910307228545552061302435434251387223474640195806776819428810505119788264002457871069602643121143038287194921684186999837495705099560604415757487169098120157003781166152946217146642720850102908183410337889259118)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [709463691086635804890214701296116554176798936002666025,142506891888439530480876008134854200268261737963059,109265198644,97988746805,609858453048824120306328603235111695359543,604413935178089104891357367402769452179001,2307795894438383308270211309115,34684076602698079051326,3852607235444216146285701439048,703466418270011788380897075050551942916084957731561152,703466418269962765786906063814387534078139018143539000,34683283949372452544334,703476649629309761085793306378894300786778408340365245,3684404553114609767274931429310,278083342348915543128907711,288967216500309357935173568,284131955313006710340558788,16280823523094543976845888631198558099845750731,85870759454926102519156196692736128678949785116626,1350396629619357547007794987212993757323236,2951377206582420273278690500581,2951420736766399586308023459814,48013036593737375744919569977071005161149647276560120914583541,3822963164830141073468485214199,131549599593066536856160695511670084134448294797311]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11472306423182060633610876522201014193157066037092942368407070501885547824180883975748683836101152088279684433386193964287064613880303773439797103604971080564921773433405057084856856179046274203256452409118307449226015765997099046753301052073559326378557093435583309899324425495856428957099055314222040575123960798947073837870544441614615302350392352953341226933147952543371232006600264156965421699413051079897143184908686072095657561921352713488340830528057573203569324011708689065649973741753211539141892317085367019464870219643466477364312733001335681199688350684220056818601896190769545401292216527520594324317037554713092305794689156827247478049996854616172978747796134281539411829744131409977390272105649123833346733812932699631237071061642040489068994404523851587357956268061774075972450366512404301292006523120273531897764669177621603303648426286381545257066151168105317867939716784497033676839222826999319787813114679461043158208115835595002968245096739526097081013772658663497464993201520475666173894844341475870136379284420816085047912558096718322331160497664851319913575116748684180334807377461674975442272879439656171779304360440324617677285422562518892593086483543948621487492440706159353558663657863724508435623116875804827876196016970939032995672916785584513417846485737155060178212217335247648294681771082807437742731972407600371393400871801919017783979286271362189698990345881076613106913378433395169384526803241061466879423491833783412484826617049176706377179829009554205773593192795939355841595077991056485559434148571180777286457240435006637132279663213448948216272759136299981783423301055841400695755212218999584202669611384257640582214402424792385132188546754080429813514907087499416179279490827266996964158357664274677071747982218501191028320241710142826315917525801323064311991771344520822450241831942026796673675810429787385434251777938188021361063834708753191863321139750632049491394646030658808797289846788391376754831223788925719928578830487939167058568528748130168937751706614302836646168504381784797560588797191023492151475943381103959147591406192046722875781363468123348974275964312590391202926066163543999848121492579800882455957332584882369052626918548212373330348332854276997977465659226884686930176726040015105196034675573453083447555725180498315578434582909559586547341493458669970687095493913269511671694866358283193160593420160711770028101014515287608988094311409964822631075576918807233594363235451325777959252534529570898514383322925419856824144016415111099972998555742646666748382433811889309957856158260508642240417710729386742911662688893811863414152972974558283667518907953897397755117087994436481963520679747111067983774238318001067941859120337312790475144813616552741626539421241190350369022522462870798936192455668869062524378820085664918604982364183885758)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [104967938098,4413925702325837894,3170782656559620167,85872365511470064182971931617967228281022023147710,198074363088851517314668307090653651137,2367219437570534260204879683778,109264871688,24664519370245854277467123671802121,275660472618756102971072778,284122952707414792099569934,703466418269979121272780199311745826618126819404226866,3822882158535977461900843884900,2901854769307654537375895462246,4341995669892899205,5762796898470657261323218496262787597904247810402300404205,288967954964547457935450606,3822882158535977461900843885039,106044039664,4995971336411870972404928971052314113631003123,73122915096213592734387798324527037357758474631605713347092986,386734753588850279760188628120499529611665935320444046633938919935]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3756526991317044572730775397372895711866821766240556198924412452206743530789467640981407197088481303991170221002438236877153830924198726091288058646420696084316272124371742982679723233628670688947421035919572970053522739121151161655987994055046455175104640205873691740103341249524933800060694066278251690595813352906449856251899782549439155263784942285740834353574946119994915918576996895774054871573789840518521059355817515676230291586116888035937405011895721560878848818612642525409427195111688026620406796397063214952724891915976566062478823639363022719544327408597622097376524141602453785967814204429386623792475891810090739615438217540529774251175220225686074072563183436253899393273416000479835965065980270786721918845649605622540248884719965175456175031054725338452584803235350057222605339410247073731728747900530475433278887208351598052387137973263562461445052889227582892085369782082807563023800268227036295866398234400115620076644733154679895905371992432263858445884841266758653025743891707243794058952323405147362623329340318152412283107464122758324398840121613383353516246302980999785321867598413294644976510517710421606821121944681802436864474608335389320195437288499885373988043746126560057940237835425785168564498276676651142746414931946200278161033289831567053778780893739656680091811073655201703005087954410315294193816679903220351063424225735825518790154795807525106356704573562486950581630130124101959126272648843186947882387673258042653687718905907025120516589982551919350298138486435919028610964274200475048762934774400233812465118491939058220051976518717316122634897552466659584805354952953810830179002985494377707425665722148404558014835123508063137775052772652082020220470246235874573584964893875986191163057777434266522645174679109244487438993582965972982994534353910483191566466351198732562041057807061453784635737334028549579952061650781406778506738975184465802491131572927954258529154459510082811026267906538549516968222785751936743064439614284719700963731041166406141232447977695080638840712387054402316631492873159317068067898090689963332530506895702385876530856498633500852929461620567311228310665171774063017335287102302881704248679040795765369569340308005059520184321175167105041741892549631765773983168149700521163448848683471221561072858585445614053505325386413570773362524586905316458740226567486797305081261328519116387208390568057802903716588622329821837704627000325537968281533486819075616178260281475717479336492042651643010791244239160868712418646336578080392117352550217017735706135828308255770215312007731934785723430952036226625618354509079555702431926461239750485788961557363803811662127135854306779133977455225036706892316491314242635543491179103737915414396167533690783756043990621844328030697114664208560020508101002872934814854559109428170241120389240999869925115813786166587218430790117)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2327608982943250771373361439276,243267791001425445308680648020628808241,2961275895916295804570336174644,36750111831186375615199,34684076453132282208993,3515873028793203153725861077732,87697859519932746381382008958749973961787180262118,5085125284639790441124183417186153705966346983,10482466493099372960266880530296294752825582353,288961460611693621048320786,259214145276762615811821359716282573598,24664489688699131099089427262612262,2951380833802637003732262495017,1960177982008274801402928323425302004114223,288968250022391634489385777,135597239812436505573283802904145306434,16552397438041270077516798373274451,288958656688560222377419604,29694547078662564900162276046644054,3567095017665700695,3565399101553335854992918324104,16236902608732927023748874032263974482871591819,337365799778297910784504457744588299293327952910799533796806009748,593520242270290977797853719596240197559190,61390428607333684321512636135596363994939430970267,393317575017411079833013741634941205145341316325610954838113461149,4341929684162847646,41985596948521963397516434759883943195342349436750908290573218,609858453048824120306328603235111695524772,74445611884986397590707515340496544677,66140443038033280691264122972789988655213791224753,306099405383895205350429299558481412687802679696752941928416453594,1328265336020008457576617308350711271372324519266670787555718642182777912150291122744977433596,214416832211834656780547746387214483648728017933532503806266071726618746987519]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11164856895087456368991008332406440210779979988335066546335226725721809917959715511480593638695475848970176929866187760458518082620370269294467863733813171422819312851960902402319475972739250870158992289497474189459680510456591452568772217225462554447139032725766675636107122503907706414904910836360350860283589614447603127064073867970367630583268805702105492661098199815195026961360682843558087816148535837350828736789615140877654858495246580664932215102221651356759327763192528653709224374267510601661038392217400471942956592908442151240482941594101475970909091869342599477425237800111070795258349470652313823272753660182148275916768501418723069802786841514068805637530966711306068111121998557256306351332928040123597753687146267352455190320282520566152403391262125270577853966715289078005842062729610475759803168022691287698126842280552003054149807629233813582344641424231680451494707475028664982319772971168295194690884432811649133098706420842501250727456810059123475753429085283414206301656332902175641975812353728486131576158111188357164854236126809557606896951635539782216723782547351738230292557295009717490459733286990142868540480802812459609120371171834112992177124771183143308575794911777458541511296646142086884690341814500188806257462002346150942925789893880472959774553947502587068834015267079244254039181647286093068361142306539010713803155506733774332069274581029657444534843615546546639590789748001829443260768646028538504917755168701160039029340815979580038836445829730609461542471786290057730084738920509265977648113086122317550969806363224757364013296063110102787565966709714952251806452883958054062803569618506848351634304088702022029143763557028566882854818934221872967535626544543520140816738490514758622264502246843812128512803632069963959937487066756720242662213468502812860253838022895027178529775270590371457527895614617420988890017101913116256649217591302827961019080746972322830996722754154615260718682518639614629605372647188186157271817546239167948796576002134252627374722649064763589468856836086057690112588573570605472374484095267434675874890849916126873353109823509739912047656708884863119031160633907816529617142644574454847604930330702022062362949977923118439946439954049901989954028041295406045129769989680335675126408055615091659196424783392354685568237205028966744247994812679806530386984289583232728080626508490089830552860193915900051357237539305761677624273922350324813691791225726183387349690620477298677524079920824293658791306244223986045210182245813262003670624403263555405327748750390683630054873512243610089260013582113839903576988352054954732794055697670607581211768742969466299306564207611957768323625471112307378237869814357441004526307062297354740039698666329568877513870549756664042146369831814043041018979376575254337627203222109921664568591664793360688840656926729743892119506441773383687677)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [29207709822216597585184125604865202,2367227905069308401208009335988,24664450045603654296171729320912054,1960183963615078460390925900848655710299320,1077622530421386514909478313697509060387090780969510074,3386849873207272649,133012706143513560654070894842278833837446267053272,4862134195454844453747721078909121958668051680,31479577400448786079747657803506913,141775829033565871700028924657019377839635348858088,16057788918978948000787057574524731579545429226,131545719154449161965208666113904082289881582413038,4728329710302628919810732862632814526316487922,286546265303549398585844981,19229675505723290573466839349077239,8680596567435263944726595486855722979210648708579169740025,2112550702527119886056902147281760169305346,281705101698821455461098756,593520242270290977797853773685615214372102,26566320191781643855148,503629211116845,3862510755758499188484894434606,2020532149369108612509820134703,246646252515617659527767344,2367227904183306168947412739378,1775070356335161168066662566409973943969086,34388496395928521024836,4558164042149012847,4558164025772221808,10392740782757784093562874109180879929119778191,288968250112516410842686865,8296813738722492070207209015346507907753747958,2456363214527776742884304397815,3605129240722294852091666376184,2020526100165019718735083644410,21905804642929782867002325651858939,35273363595746747950589,9563861815092097163032496439777967629198330933036861957631]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 153396196712330751511252805979968009050715893811406603160055911339824689523583653968920966909458362742403272740337230446492788136810816470762247100522832643570639623611039386246758259090845335031768261460519563170208928007999382744760471305374462622763406935780437449202874013659175102310778695902621274019716930705698298546292145692194706743406432300001631424090937872566386449972609135335200005495584839629627166535717271232376681031617345278528007272018649818373547955407112820608721020760723278402124750219511398256176880551530349892264955393489685444897217301539037715248156146616799097041858617267233626743458081621007740164365704332403624662623542567813595009242763522381348686446582423776276242866896271185314269934696726654172600914528677317215275544709486338735313313422503306316159785709167078156657567565742625281886848406972535866101280977214977557307653771140255259638825313100539833055750743183970388811206165650316455542257221185975636498065788646167329144631062128257463457035537023904609577343825978793848090220185218808126887147854469101576453202841936157081614568851895052350974015274531294659202968257251517584789514960625667198897660827305187657487418124400349754831819612254652457915728806332281690189802382013388305159562811874027087709187588764701616827464540980227204737709093187313508079570265315536733354058491075665379413353241362499091220830535346787191121535897358330953986379224919899390638629706783417078609246419178587091224078930364868982498573751341089938371218898991574931365815688579836086434014422503017490181578931120473365883970694651845256355373993469665957526777186356438891292450545265048269338262407146385827464276550432973187032234206165451599089822489841151248833980904141137064350656624034418786601741580358881117908676679525989314954184446151302107192986126704865092169366254363745972146000157165784777212748044195478944475072376663922117625707499487972884779749458793135992997946972862820657584916692320556730363638711220153183286963633341380645019982957975666001676582594961823048783570376183073112548375436532465560848294957186424969579677835690017918372980276771825348182092178302565812165379735517336972547098048561771227582675958388268395104472697517011666548035041063689152129559033464753665554567487031256852428291553652053996319693859934532912723302175721426506682862867032421199367025063024823205306312057245418591148212169177282074481697460969236491428264060616528933796898571795985603365523185487096540219193983440281667109205454774261432836293059057120384118978043098303812025215785162466842275695475521885363662665235979589628187731363627144459922288808751319570065430316054178364148043302414725550754780639258227649748868248372642955243015625014912453921488501878375826356089399510249549299334124405024846737495395018003648281149997507509873471391922465877406988908323514743011786365949)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2869166925731156303025959705072199134693188418497549608455,3614920323850723013606147106405,85506142597620472880653612404430577243180278916842,8742904912469844419439790528750345279189985012,10214754095572865546781147934745137138584692478,84775391778957015263545447361881791443942733162344,694480009453199540141219828703491339482449095688366013,24664519331559785291903621229094846,715448904819410648926609635328012397527559591923197925,609855794268313991980895548268085097539561,958307596694755304536902715174478353442797,176072218407163219426598415814855655374712823320064304952691783446088997293638392184252415]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 26064397914097566470226434650280789206167334162863105662583862075638804580295619091746847089885703064642024973265279962881981343066138510219070316503953027873343143738138265234016331756987893997071929185327322148040923963831634907859658369046431085114460453174522846126043503919893116583569593230103170092257920264981734935127845515710053462696923350936028648126973218774004161697384812283296352156757708783413029018425661171845545449859566182046902294771661675258795976195484359386688353511518038168402589395280387299055305818931249063387216221140838837795580687614177429040212481523217228881981203289513099759455702031491504187870996712089552168639995243443996472161114015782167278303295160749032017665256135349474973396192582158898418140639086172955001576995913351811661545008222531570469845651896250614040325925590076430321172850844057916257469161663312650805859306787690959323842973160707117300776706145359148859203850352211587301240230700270735596796176791868367342380730239575493493106461203816190214347315529965208239215541976697336089749175639808051034631571799957657269155078637036146777948363197671792637077621859728277552207139765539307003968716278790165247435168604920661203690144993311143702337700268544859412350761914005869070699557782604388457742305606561848857124352716647253302224736797279101239402955732284255079849750787341317036380533593411872679961916950610284409162168922732668140062611223620575113143179245448809897334594493740014106250809130420578125031338187656244043995352745783735077659127713075241900255373928388407149843188094709118845541678922108035236789296407166543049302799560811437955416149972871225613746072151603971628964747792721071020270298814991713695627102575616134490489942122991243444116447502029727074793179777902975390954717966362322509677162566003959762215987865635202398441812032707486687965460252775819602053901243480838571600388141039180353395908264873401195260604795005490650733524020663647705356653070780418660646139967381572993430932558526763164244091561886077587841389732292727822499381645240798747169130391522314860811121035480069518753003065796581156033753749530490522324978231997218595925446904894606239740019371204305682029511632019649958869164685925776761611320141648365124523880959862072814526766551521446582580667220953295146101168910580610977381064855051852901393743044418956191375052947993418766933326861102829685991616803741630775920010968507672364970598584476757378999290498068272271786650318233852348157350959266611820438078617336047569614877187756556805903023876105423405471212935394547259919012488803382367035706060327835374454038668538907902690246630854239649652639749856671187619044128696846654244092788157748413455644046962311543112279076257051179412880383186873171985883773802859560701036)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [712438941572558338335000486355505265007742043570776206,508019204630671,10348558566764049285630362244381027307620575447,2307795894438509415662484596952,2307798316570279729158540470564,1095580000950204484448792707232724591654870943410891051,13158708370736616708605349658075923395382618426,21906101760628469554414594262509962,9144318326043395635987433457658015786297633239,4305819521673308633,3624822641880969147807547468251,3073769640350393931241463477367862258541501968979770427279809070705132,383448364421109073960271973680676064494152371144056256071360227839]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12054828622121218595035082674097048687349414105153697914336991244043255018276496446186035933098029110076380489835953823032590098933109039625196013911079148202505504729606278271680647186342622506129040499940434159571572334045104180373803892211714832105867571135784163079410313086727588438106913082890428330833904351052788013224484402046336481808585094373677685508778872228712849964506485097784840162716195212901047273376289250377180244170251754241321890742134885754922597484422078641303111627226146924729261235251290890117946739958165505950687305432448279554091961835049749451464436370257725138562049804205932242360803215996918799300607008650541868640552755596356880272673375833168953093012295558128283761184596678172943312244710636979650192506021634335472647700325000073069400270306949538842281937421799886891532093654737180145919502690256648281806674825501590954199260857661230547887256571522748635697527381264218410199021607906523468161189706785927202005664114005509138496789585909851688279177577287672178495989325088759889001880196533348880608320188431294607642374288336201478930395401340205666289224098650811239285276476042191763009266680275157991395119930488700845834749775095195651609427853859679906338428408492666284422505573187985640223336410320280597011888694122389519659535432528252325517155201467261940790166606564040953019569651327389283235210999927532073231998441706992166499363864409841037451804721706873770824874219524937388973716363618578658280799556101432576178452520071198281518179438152027668569711833345354058578493844604746809304463437695231099632735489301009599813231231001601505985087116440234853201044814189352917598016821109749728064520879021825698781988071288795344498162839321455950078558343947904003703783300238520478972438029110184003271929147874629319772164467686780791823588906022445408039530983507729859268115142104842472397803545542399765121052786686320728918533517534630300012882366933506379690045037140306318168821879943794768292617651329655161021570057862911075080232126059712954727524797599440183590606206144793480565840385624981426373392895597970354435429989368613387971885857404405947820167224478125286193839883664915410064169502911467455629459401531383789985095801384413180089908184151723692309120989396909644176237523897530145864081214367465634500676585472396640965009644797670810957288354756193196274371847333603515450937412263170929926228786432967438276685634871621921127498096723795129875857150551449736336025133798390393608479757188616500366871680931313464158512717530364342429835982490432142831515589971616094626743318646827852267766337727534556808978393958680797055780151638473138583927437202879306033548994301941229631272359746586731705706019488338573360153985789390613491099419144155043732)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1012794645840147957788965872187568845662740,540990592625195,541007506156076,25532834059112305371755,3405119385797012137,2507459358452461661075495972002283360332334260575460137099648286501561,1655292289323218420657315315126426575219452,3506139975875039956477483756285,33650536567599693703964,3260969001001003820,609859782276839714684519121562500809829177,1263251772489929161309119909906772211706773,5860819735458802642752735568869865862329223108201229233099,281709381883755343238310860,2367223068479505178507815594960,203386569453857812040723536508915100626,3222019724321908252726461072477889835886122509036992861354236309580773,235288690548327135899751988494175644650,19793192434713260296929362972625931614124094809856609781232829125504831513971784854527]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1000054467654415532109723964870931766501993791884373554822987835390206768736464303544698957861948304634983877545950116044384566207311274332567600362870000914319680593469687115979104856803027107956024280326546027754927537635737236577362238657803345248550143335636705824581775539760366508445830321473895414406411181164595930704782760049582565025504292969961719683632092791096460559062548000025047118990022564936578520702890956049893686100850341872943866595285051845488306789456691032519425361962784026523030701312719051553127351726125845789516543361661183539209471394230106607349142410415620912743406631916110967120473826879730677925795722964986599088434765887600019893079104305303340483226372667121427834410567958948990899834870365990119983854496637951315360909216618113629672891071567074811605555321894730203902257404831584865750838707663893737260363591254510316117683042424764130149182432045297442140683254260645265844009487018758113445575267349721111090725282867248278619423429572071759869917565153245824641543736965507111502587137289616221154403533954879324122447274730003691527382118567127713299412462910750755735276193908249034746425572851934353553275379545660107126256456667502111274001995273997380525729824665542163043183209012376647969350612367041413241840440968363636583981332049037669549631914981673253066677310190638450660311002025876755938088715243795993479367733773259676328477928040054064253657188418257405878393497927226956379602628695757832655757842053843216543443005214766976930033867904944538133600340444158980890344164142311854978588068342275466176784063889811982689035630763123949895860214927754511829686991787196196191902285035099808881966626856205905652965082001402932015939366118459665623917342279456797957953994110874857379009850372185454583912395926832938811894450591134255212215860508559609146271988097116544110426278932820125418566182923390185805820262103960146435953992670618353636491948092545267984352371555291346310697887023790669477847660048820331058654756840629331769221222251664069704320700312600869819349169393149886080518539230575633966717689176115691349400038089770861943807334724379121780654743081778108498512696709066828693570607737817788565276578850616677951314056324240221306968298958716028865618165082700004617771448908116733024503635438707650399693198909812596897231154707426430548549879782925099704040371158206236529422939586301885702014046401995913568235698335925828817794670525430070775325174365143848051349736244029852224337376207094878723055526714365000151122572024370924291979350139055529224797802316518108612127102736564045807580566135591059653900970032663001033075295631353258583387327662128334269995673562914146963636250926926783515791281642568585583323516295378104573840298772699721918059201515135040534995438313731643251908478426871169774225201280)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2377133843235266661868338916415,2545504568762881039702113660069,2307795897389267768347510353071,2347416028147168047940930645178,19230032102581600432495534665084098,19230032100159173478239274734693577,109265464667,2396940884306554685417334058442,8296819228437684405623759908475225181002051071]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 493643126012298253561477076735620233032766937498855966858834328331288485941804303582079981599261510355118819875420995450229681326146890331816382219338900157906556762577641218336728873831857076741512929149433904458669247492040796908785590371833391270386037102469466427057344825256551513971040115772504169439341316841674656075877926589790026948851462771123792843370001556566431254531207528519868044150237560256552170004926942382620108704277109093530563191274543590114114354196291104433310127644024861351559352833269743359017229382697352649131604745682872746235489430963394892466275823124322231136956820843003912439723941048343214486053184289675866956747158627670088732945255943210998767679330023782458364260520835395512783004124220588475342096355406505048207033396568514931965741336130585600024116192263345147663297581839268636927519194823910475465381775943855345694591136116366165559632489946146686792823155913148739106732251465746331815472928855964068468517051370436964117441823642973600855170626924442056257665238046048404248853474247385743394225944740989266581618930253085541378556110561222266010444947720000098708806063775167946177979291845620430346709767259985304353735866036040045490969548488323783890773046571496334975290192442898522618202244965690616822954513504188491166470981179843116419752589670508745542035860161576172106562202787839696842156149862327803759957562711067504145032589127210504557601420418209673091742012212062417221229640977937826126254714289216886948064236424179451504232234426706167050875486901519387216357989903027611677483392021159372693588575395348324205688678692341260770160948063116535589784770267043439955551717934241600105386664043214212485820101120435364632687529206597771757087537344686306667044128241012328651252344333533265734351816959034558923009062419510361368831175944797572265084787316936758088926689108566192019808833638931577696453466140483226958746128742240302369819834929552721234509506661292142389119247956283539189937725143904917607545508718990853484547993279390152237788686604994778078105648236125548924925551523811028586490010031405324086182649254857238112346023225704955494115485626086158149760455502572278433641425991104456219519929609115959619210916899123710387207742463072002328611913673225581610350728803681511663971128377466014220613528993703371133658046705278741244809517602029417958594472914638676630936161125570907932787442012454740934408841924577173456435079307721816588151197872008424544602443696685162210356452403814317611827567197499444945996667664552375006508784633320571999190635888553151785670261598574776823810803403169863582971844300028269295752519649918860226154722279236778287508877498647145239378585876939866256567861820830634529982715646191557355748142149428059708699867143233025719419468)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [95304199689,292595322719265475035246097,162849334967488134677863077498723642935,3747381948402020033,123626479405584933073367120048610782965,3030692421790905804047113596662,4630248036276842231,282914322756426450675871480,96916844282,106041814780,95304396541,17306619755073958947757437091921310756407357182,3565510323761812158388064497407,2545504570829132553143921094401,3441152581399326467,2367194048947334371534910762756,37488107939041946054406,503620619611911,35273309552551219605256,34978161647371866779402,34978161647363810471691,268409574302426528945614604,2367194046290823014957158149902,288967659204148316717920017,272041074794409189421526802,288968250022376241325584147,440067299527698486467637013,577186688658095838698851144396366168665956,207956494163222821935165285,16235879055325830970027336135829063226859499367,514874244580357043547676107945381217667536021816029043,593520242270300884945093125553090505944953,15789864169301986950545896470638272206014066580,2972668253419515799,715428077841221198767544222922807652770328214352637862,715426613618549915117851464579659171441614273426698151,24664519348486960465882469293633448,35273327428377437712322,67964509847785966048145759149257447715898233401288,715432097059638278103376307588700051146570255900553164,3605129242493236332961993994189,8926023363745139356151385252445374851602186790199809421264,3634715272564599660116177006547,15902508546970060092092381541838804,99528486311033503533478583804198075972880223054249465583117415992608304361091351648475634629974568932,106093676048776263024860988460559285425739060194946563317262441664944206594162767478780263645009096703]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8292787328666696174211474279055441487776390625439069748819589019821050151423405571061941279630502850379217942524631465951692421180244288571303498780842873535727579348175233513473619544348225939624166446446962655864349367294060055798578791744276712480541855296099415380956102313756475719818308576203867813992298053440502241400671483023684227231101232468324573188515938084315806197951788949680676533831362534082125070961969730556453807691601891768768816784263582472162551464792476769001488904965906967551189851717307512754036979573205904523636444573785215643795007817642943097438977148244305889450549726412715704150351156672209178681610980732925413931007203155087935326227031303838596837046524318459705145422468674807967033734295256234084661359899506805328866063727141999706251361655591623779639719334465139219643677198266085244403538538144727633818675214018337525803676514960793803502703757463797604361654673571040450269897733431518149936631705653168715229993027583477450498437884668839255505521960653965143966114827588896538437826868760766200131585022185384841024850928038852786399271562594910123420098951330152979813161393570041059928647330862272336991700985925870786909976887185815561696930036076102174053475980603071602623799357423754885821927903192461339745514928267853155615718635719498744863821966258839751926343247992262491608522545664595065435592190890430394393703055281811228477210688958967971838596828161306072112562757631584485913468828186734969083504363752506029049138604475588321156864318404327318049720443086504182168000015134572394942577257106999767937765378701402166151157370836747655605612580368131578090854876580051111430092053743727299750712301935681393810820457710001828125136041701524262080877822051897674466736547199869943509635733944265947708543100996515257968668105186275401410959054331007809912574483284190592146972990540451108841745989591891235267166250983407654267261781095588430890983106133862730264158072329349548658954578279386534969055360541143400621346860806935198964184222199044862477626377560358855690447065378472516207556054404468106785603882116130104056953350271924254280179615990564731080760439406041388397228335553853833392359914751479466646931055565743628010283619338590359511078792271820454518922153907878029038392697637171531624819944225470290172017206893677364323753221353752377797932451758191201410023555502627584380674737290848747062220919376139626182151872792207141780166242682315948112033754274638657899832268057313478881974942349383385811808541948974557229461969119001330885297201378278841908711765971450371235958281416063406406906425779703218199117862408757344629871178235000646630631533750050722900572368304205034964150952245071730284623675374596674965042996134491252336974108627151631147066019272333212183465802911341305661072134576118563552250278671006167462905533745303823381711395963317773335754276647428037036373563208207481078638069333039556689)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2507563036690551253836573854523878577866054977639482279063504564727850,2507566329507643012157226381137956879836522531965829235220411729522779,280497504206918517126344796,2507566327497499075517067920278544846113303779774849414208377478918271,565769213829301303073028580872877078292550453662265479,1927484951673425538217122270282441771004047,16235879057320078701052644766308839312267292817,4217921640023120976377022824213899239570455437168819253416,1161407127922398206490100093919308874410978648148684971,211587254749522996928917687,1655249754027353303349382393300497604194489,37365601010447508589992196871143793599033577373146509668987098,23556238867404989780860493489894900036279009694620475989171047190649621131834226323686,969850298830227708286650930777108387069828605589795058,158196793375416806317153814057280811253,37365601016453184327020460947850701800118391259821761389343042,60291938500347121749001232394669144185140165390682,3152886992686494048,3852597556953100575479828656482,7479072150985821691725113659284790788755188112127500104044,2507546570796822157898634032792399157827509658633693860320266313478513,37365601016453184327020460947850701800118391169749768841933271,9514247201806626448791876157526638639972831510406945124847,61471216462785285796703358187259466289169365673337552486085112,7749207448390381755080720102032623499485886379100518887935]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 217385557683344423203155209934695929953117063336897574568582228954371040290673648514269824119688354602689994785145530111253182767566982958657317668590853526398543192880037308473338377448197207684697114881779999057923921220087876982335714253851744505285123568623724313170782611763046726012534827805398737842339310981164689090429201792033766797453942196257028323386084798129420111117367062848297678303384157287539233509721967961213278097952157183265082346666855694974302781176498095628878545149130390644820536840422199576230922686145447766584485068314923446637310555441029331685646152695710240393806274488094046495133741164484738581080184338203969698762600462199288995199844391605959798106072910642032440795347662647759471157202116526097049293181094790742256427673611750019390328237812663476014773561611017933075850617552061006209761651376511846620225451211802448650015901647180122662536957228702567902155613354501956517004564322048953888913413446878754664400957271198191794503212710447226256745186882796704498014261143154366928137239013397755509140294045364299592269697311115636820955327875341543948929802622385280002094627575872382830059677938632304055499194214697762198891002649301467627177469800896813085200312835848399886696857702087759246504593658899753117580986265929203795590572113193248712382459694758392567903333703913016945664943363153493672099861304682142094981948467967682018452398421542655998657775529132523868749830257844653411979284499212421499198607713078838634450588958091115633819985180903410788839650259336401079874916697516510993648490203567066381267382013919779945679844005501534024336473158563085074526542491028111448661713109938741108875151192058028386239502497266338926435361354964690169501503670415063279561822951411448279402079755704158208883465675796370579295611850310274867635750471000064082296457772554061914094559787138260789490606328516306637453989627733636395310161120056280846543590373636681023743875008393141704761322367861691190711240955847463370338606834882809729019462518199439245823972017624188274478250805333661021782199546896548118648660159063216680134570785065280830334143200079765488889093976946907149173791906802819061663930919667859561034817042913722879267556993451528523947940460121613923010871106527619521068470091684031728238192932467349610833973994144316551863694855345726149432663088357183137016933281629060775488055724576328450145847197911698631324321911878861164966112504201777524556118960352149767218962961456355597961913770952218923547775762229885069101002909599905903615316722731144388768483297043670991752709523496499957644822798782608284722022130510059047653531359081954913719590057341978993723572407922588207545277835497755315844375826233492686670811040540309877501206916323174210869741114424996513372452986895923924958348634098804)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [207960036370366751956185639,555407287947159988494397196888396087308843,556766726174699964769328262634340949762031345962529325,4561024041357082350322807684070815998847039894153389617762,84775391795271295638154840960925889316607379059617,37340479683744881324966,87332618247182813941464148722823282841602190685101,286546265916164301897774000,159526589536193586007483950116000543666,3195059779462734710873393144391746526834717958898817783055599349740475,310731128582974769842238397,2347345900855107472567846679506,3188933403636347859,158861975538301127480429923278476587989,72318072964066160295519677550290164365721399462863873068250075,8277915434639142783053631316373886733759541966287591157791985690473063871895377696501425380733951]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1071134677186574626616143367600424493588159692487660037536467811270998386398713383181210870329644322543919134639915703512882819284525799615823055956034797754326149854131416311704633833219552295373828522273537094310015774024461279103893659397909464941169728172606227563658784244306585189909329821867652979495663228312856307210528103473868534437313705198518385186957438166407450150109918680656927460433390713083196621368452734187629223050935227481140331481006583388213645147576678602231851542652102023409279237574631290806982686316177115807849531364837137575762481099387391855960633745717931455515851160655976149477270261613228204128699324470426163044246553919649449566908266749908291980724484172421241621183325587634709414037458549854934445783200058292522249391216977008272407145810059289939610355847796161480069647662654470449014078256752828845680034382978349682645593135329483192792384108632098531346962959031216003548985292047208492955487226040449301651515633714239043092496771046849980156336965154957827638823838960600300416560686968705577791954768836248649827208928359725493961082285877856182407927837759409915910993194616840080297575835442514011751308313833715613235771938050259625989109271748994313665603886396617395116299627563695494951890479624504033012676982731892717525807182974909613928053138192619536026731490932652074174112036576999178783672558379914133166227097966820784433139363962790682333920838241985696414919452670705756683537488481703817533240744194921298994071498857453215699330086075461034036383228620186382418063064696770329892795566890486069546797581664297815856098046679062732675601685059224209555300180398998793824484081913685475085622683184555630268273832372276902721200764002995987930648724467868781299436103150964591527156891001193467138988512183104569698867285385493055815793857777908714957830352325115425373191586087063988149236201926416111756470718753693564176105357292366466110095197266105636739332378648154153305165177137941457398460024986012978208688550474451974133661620027167040037609072760793123214784459212207934262246850382489173942503538264931397196532175274317798649689773028314832280530707385954971461798696368027465151902967789810699840886950197965372904295395555284216894744995605575117998630078984754384947120589057477534445418615579297753864775795928342022641898450837619218383185626551204079934396826764050128866533527500705416547557374160968484695967728403047979256912352982847907197766726293083096657953443580825902991734958763245893132334353046695670169984706434573450836854904598346692762884784701883543030080583748571980700994807772500645427479690050206040368323519425886781911404271993523276994830155913463819877112349498729294517670239692235004850895289062871120581990365877724665205574602491635375181717040603659901424)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [131545718849572112913859935467990498428381453104290,3195036739987053775271034461165869500578686872294441224006160380802225,298640394647302572204012725,3405119385796981943,35781983013433581411235773336461655157503151770703420927705236606673958080,1077623262465985980594838210701907953423609684481553604,42849168980788213115995275042899373695844262553629571866216373834161009884,4305861304184681693,4305826089479386334,5689180238538164418907149680511784365311055159849233102153,351021165906304756886599179552729103276498419474179059245433917472304177296779,34978377817953346696591,2347417236777497439831895061964,5230611447850148200294629626308525075431142095853703880802562151232993,620745494623781908016842939673608427091426,69064026132062937001969038478815690723539265205731,59261578727865579743515408598115369463110556142917431538988529,46605764514103181373159985447940144380959450680670619374401012,26174576836001274840794311819607104559462154165307816523047673885423252991]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2671749240814380643957033108759190142750582707996258784515283555501762249668395445772940018368952912097943603940328345045221222206079455507764241059292058570825581249232144098288557437344933265139518215897570166982719145183322866785433455088737335810384411581107710688051119958765060673553362077044384331139167849058025946174716585346222055823905817591365749439383458230800988278148672247281049824561450369421792765240623414881137836195186674050636826581319787750050299942373694074928612520010005952972645957187156994290437012116868594838678217901623668865745919591268962881757670275969660682635868450982017077784577121662259950748490677156912574675097498449088308090598974747170565916517011215450637121294638453454620191500431475631080986490519329657119194469216537353466357165480007613610925442789004176286294815958509142726207659371319063898739274812401066768334828752516492750830388859947911475861258692312434257399534941809164668205520125163209354656213544230815443625879075671086260191303008127006357202032235535071398132492272025126285555755362228649767217109059346188791671759546364988648649610809764986620496712785635900986037096757961532219860960232346351773587638363673849861304256169175978054199453069413266730571504375836162621980566662638671302753138821202446900023862773840640458052052686543617769697801991087231806911007859476565325941430777163419439125745525752930219530055669960572313335475371296678487476460190615517718419842553293660574125667905126780383638647495114909801641196742056535730356459964551329921461010491778341172632778281954164334025500583958788141018304416787866430020755864292176074232290931718292518339832024317913512680931654088068818215398818025955693465841482921594586373956212335507581391897728492819373397361082185481890120720245604299420090696751960362132896650998272699259657381637107440709642098287035822069498682254394967378989142041292098218653784359165373230814067280957351301413461044532027809652744919204170796242486033356507141617227813027723637611527058333518758746450153942012575684603509590079590365167874332507000291405111191849024967152193051755467685736791389491916569337196712994133219852868290556782777942659454598347011966461796906740290294176913465035717979377417480752570062650893331162196488041188762709626065794730669803284605832585401978547897962640928320996436490169878837938393876533345056875974891739215735137386053302484067889991576827137472971846090025451493270552704653590823559432517847596814164566576551696550859728258857930924680953168391140369387237188700496243391488574163630336196215961472364721916705545983298926140642223692808609402049970625249171400459591781724663951767682309136647562464725033095970063169962838189188486087133974194314705479606941435154086285303635543372646491855727455960604365036029)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4269863284366259725,2446462112212670789963100534286,286542870976534640361584158,694480009587156495051979762105858461516072065584805424,5689180239269138239544843546443895965165888372552507799125,23556616820925892100303054142687619557069942956980758054449588002973310228017386305127,1655249753702834749690955666517341583619691,168279817349962761401731828544268246424164331011465210458681962498503177614989,1756504499724649251699629218177331514338064635972550530269993275625117197566949046,5689180238538164413427406781110638191625020379109481723831,391677694743226830827140597075949009543564627882219576006215645156,103893350373,34978377817953342470118,275032386515461963596471648800016919033956821767619796161060338981801604298739,355560858650848579656161786095526197150670095609241663171084124320986782906367]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 44616394215602337768090794815275600287056083571139972528266943499452355228048649068422830519135019031986545553562359774404781691893595223646741995308207490441502164664948580521325562517126874484213964284896507773941066777629690877835691214153838713977879232276678105701414759201497648508604863564738400032386304247560664197493467522628040322076887651255960650161299712874389030014204068903928255114606789996018590407624333859089716913304658277533939142557968053481922471527775578099996507073111429411756266933986019319880598294266576547695789165334071922604464364359730246343308567708906995133878977152511222571891504467188849106133696722141505931017235081409575359496585088085203053541557962344953874496845309289850977218614040045324675926743215104020752478513433844163222329675337153546779375266020496008679876096685319919441538796226213311489120809533869870096705807476765089977971822345947704563881214166433998908440357142824300846210739991184227685603792184710851758545068199014360607573113406168189291203719103279632716887667462501491086304816663498711475121051552064195005348517129225150483719638929546520112470534889561729630717302732590718541769364236441538201457814561459833456590353963790254658505095286072188942404595302545012468380840251824692872060776441332264364165250881495245378573896622511961286256694043558522302473999206177741203247921716494284778210971340404898270803308049648586120773833021763780999255397345367225993354138806603104486941873339053021801171473106943953791007916082750365592979021992631601873608981706475515275543111401082899192137906568727836601325212559997731326789685974144804034732306881690863425080645116025109119372081001854520598965397287359006790727894484300985958271524177464211157577548978071883776322074307949375013444411989055755408067970364542833093165418556934443146184434921795310741525346679265089915633990118888234784920640028557973043626661211582353476812795091601945546828523559236502623966202960420971929547752012048131827051005593785597661709334146758745545906518393266457209692952641156466184731990173049823157563197266813526187499084072547825032851264378738599890453085369873625684853454901182714874876857633162173149434303270076340487362691259597111641786563627909758933004194279105470221367183817855344045439884097029523885503456331138749326671075883390845190751895635677960101132604632419747784986399777211860143339402010647917673310262719397049859871368511381934434606783169278502290182799149141124348891383935198688370526808222885130987158258740512646790870606214869605814949508498698222711748529655777925970141081811429163545047425604879122046913949028828443450445625139161737601319298994529721463567284641276451298194659592047669622247245368319939015702363557207441)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [131550936924464858564058266031822549319179821987961,133737971458022942796024643202704390095424398538900,34979134486471009286293,34979134486455974508694,67964376032397825010427611631405918279280107927713,30108185147923906345252,2347417233973232026268501195051,2347409980418314338493452958001,65086802629244883142524415916880004546031406417032011611060535,286549068650118669651982648,198074363088851517314722354682618001723,874069327525940857303512431055414278395555278695381308,874069327526109637357505216533292112200841435728263485,874069327526109637357505275956832439834134247941290302,874069327525880964948316095039183765293641588919187775,874069327526109637357505275956831849538323889235638592,94275152040441783660832671353933386507515408365889,4561039007133848744007224653151058151686532694042072004930,7945013648017225386281585969013735074528488851490790914371,306086347467353484714989230254264895103622142084045929115134671172,4561042001385417401450124473408058023674228577523575503173,7945013648017225342725443003133611751216539100224459848006,6571897643400318391853548005504215332498542371090353830215,6571897643400318391853548005504215332498758543872467614024,5230619685014808277142494553980505292137308608042422318708202464819549,10348558568758703011451612833003743578893269431,4197744124122020282,2307798317013127692115182303675,697489241101314861129408824041692646108427794654771651,34387703568862873565639,74445611944436538123331126123158747593,4561236582062467634459648741628264258019260790688794753529,45802369042780912489384029417979695257879458556620460230261247]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 163900829250896959214300103039373398731624646685384479753115925416521935965749797447659767692879512355620242557854010202500516885082276486255912948107969756061253886382907188796696455490359231761125361554953010223092572289450092793882067001827665037435740934054703444249030331690647788959006791292476608159697996230453918884534618787985121833942775869427522418826790002822814070585450342994189032269513976851107935283019525649125677572338117308410569726702243927787758347068202127818056163442210885105376994902798318783523204443602420521193271750952892457245747920773726259889187921603659145957004219017752692860097217096348413237007104477987564799299700248299367547477419502868880447848436075880172586875226942850853647573881213304853820633374150198339829828656553474848947215164052261681304419376213699910730248218079519052830083112840498004432328082115425925687243552369816677952769966090808068246492618526533708743447979755211044422111470652754684455475909772081648492169552311089298737637882529454082555275091714975131019981831397073524660471819950224825031928335785677396585458381486312850238308642641203328493771148545683923910747534817348911775014824895402540795729688226033143258120924238453787382246199171389520408506015487293743105417721235882781326755070821352616987703945650700040973576514601185357794485258121165969094640059431939973330598362348525654295406142350416208255112011419082551197849775025783734691160730930208340001482309292390191655826153394390870032519362099027047284305812240741647067558055842747259454503213212633645919053194411960842677113337496897822400253257852227992122738898584881788901356046087700470993097119076406251751425210778245257490428498967467466255996402132913844702593250367159504433264788558977805435748666184740400104721390201283667447071118733473222373825623636254824942383718858911616218602735434277042169571602863741162485217287351836411739517056994391583541693426842583964505122497545356862462310768090443020633226624233224391813704799240494083492555926272422385121655351749923586402155510582300841950307637626258005429701643137440199057135520577896602231206698120771684093451205153737987534194940600768179629837101502795314475710732059936455540047104921778607401343855886182887470293439469143481560510657922102354058453059898405505906364610229202935345899786251006771925916921921167120926107536897444574236084976916678866607636841143063284483823555280265936312522252672657240640731008160852445806192479561706446372958198688107037318930163266868249672931511719840255017509494188301652412439677677246537578445943498152826063727200038534443427778611185139478772378562647585349909042223202818790069133607031207547589473631708724988804463318756506080426225887468352939264205824514359420530812065463409085488754778156958226066517791864132844498330818536567049523484900643652303731796349648487742158015533)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [47611130670676706381833867656949838300831787884020411912239617,298640837387165952776616451,5085147064705439913225127601607080248665881094,3188933394511018506,306099003477585990369260678286721130918833609843693659975961491980,67967721552587563312873133256211722894521491733142,98527787681,5713673216368488254196888784526008258165048671974512376514,85142729626625349258961038091026934339407689792209,3892221316701348315082473421553,351021276347798691716172029587249677163556669056507226435108425302052440324861,2347416020324181092481796389653,6179740464660186926764384396507847750718618248234053876503,2377126588793788189912628444012,4561236582060103722796844485966331555490766272280270158755,298639213893532476998532004,30181453671841023248136049047813030,282916093625706757431147435,67964376032397825010427611631405918279280107928493,46003162753495656741127797949982617674350836427361944370101189,635210561421483495557406293788800127163470613558417207875235691474,3302988433622079548985202800447299561381054795991077669081931665587184,19879069207465400544213471792905204,221659028589921384985358804794003461099548977306009622885682114333746240109567]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 91697059570824789189831400129458938692076102392346142805353392899229771628403119414536080599530213190712021945000711692514724972044012048262664189706871672302011568773897900313660274920844427694254350348508894180128529166561486955683556828672982893605105676293869801391692109422841142661899844505400424206374500155740931711808651412589477497603219942339067596013929348556144907737901895266479916712168833704316906427419052541901129972167442616522643160126047455298869601751405136318315349696316018002022100427713572382240127320755417513571361539112328297847655840447297389040913979911556122552868938494113019201653383825504489342076632694534309917228307349407184290939424751685092414046802355196106880928781274020223651061894638101240012410752955318758106714042348061002760728307614826892379008895476194339766772532297609763059622590267808256657910105533605453601748902610298005514858996570912359847051900386941436356833705484234007857968506821697197719009241605333873825217626197764735300804359671665375576082585643537238061810887980182433769490950722349816633862076175124784439717955288593670608591717656214242221025611393301050971134899094832806183356560896792253918567303883410840579029543219566738723764511059732929653568005930123965905005916888296901258687679904452166496623288048521598785568618977696882783498334839319637743157667600530819353116116234315311095139002068799719824531076330260320674875467006772960235556660187495551279648032887605323646196257288848305379651026359561286971346679275691235556070659265390073319445724872615897172089723910498747675493959382613069404227036546441321948864059359676976040486466160790357526585028132276155079043401633170515454515925790879775487003818594496116795479595841457733116962052640708190650095240029686883233936394112987858157530971354977755430365854159483719324217312936680155283089894460364679342491620609477942521549269854885433485386184104473370812121474877938562965082197317701964911160595160661651466623014801267135611177156228256273796245214227876682749120338493463856853136948075782777689569372231453953720237989973507956436429969036095782496064783933489342881168660629453622865513625877804483781706611584195863801567150593217608179981271563172096582509303696543403500179655063997969346618949301580885385867227622632420772599457191070474277046698807116349595368565926682060606592694949326160461929656545399906622590116826235480734884548004554101669981470371245102424512099928757960415228524662383822041100566130842263234157616501848083271495374906808010555898000344764418124470567721211806792462661314059170286209548665712725693477811444653257088417835471614979564912187989942724876643380026405541064287679348422154505134251872677990229332812858630428801128435373939904486395124650175868316986150990226100378115808880187713164359306410146447795690416)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [282922587906628366620015722,292586910049059594053434478,4558181647217736880,49218363097769634812573474651101815366421942815165744784030899,49218363097769634946835364436387386210051132988319983225486538,168167220635049040511571419047186840780,2396940884306608728612862508237,2377126588792761298818643246286,119123044489179094396678330129956923011505248746718,1393964742209898920824963568952982367517919,30343762466272103174648203644190012,46806631775625151655853183480385166164650156450117438966807917,9171210671448120937418581889247767118484413818392831769979,8296841009833049067291588025976624145720622507,10393045680415468183673412688616927234905685446,1161407128011617520837834791531697989482728819046759879,393312954800778691583627632272599192703925487317314710101544877555,306099003649384129276222730197981989538047177595919048139107155454,281713366506773998376992255]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 278116744647794462959052409438251044890684192016218661337697436131294380562182375925845226250982012927932276253431778649860717341424811936736756360534897964376742517750429551753242017361672037114481615240840871547095706328573412206915961307945970099103973472050437591522752094846080344255928107601752717169865921728425209851314440148945632079467224794244938359693323037903291314447392489861373411344039110368829269689398163092243020667803822008271195934553207446809473580007078267112060917865432773373859844874965646661399759989572942687888526520039466329301117522217861847290312204829431974793397877678691232045453185223450605704569903942149690354202535150016620905808872824130020796856167100518432976724994826670131070904911148331674694760612658237238412407086801888216960095779022802273668715964399091281055873956092722307095739525644403477446457937079215009494399021531696257889131353619817576801472710947999416870169904290352120413889809758234826254706657147064852889686477099709528186319047996988401867970139888594187930071939012844837039348181166899827788488093858115431811521798343705597824039732314889807564470424792178229093943645316330194568665904985773177485492049899957955168606276887650086436681936865339678300814389061294295062429426761346636643608276813820024538364532089385605245394639513566113584104476348938817273793703072274876317594089581098227855663299039616837799908641858264494581984795803820915261957366381778216198177660083104093577791192779438389624293585799666921582191776627417760294833477509301776054233809999347642110022474458704661715543366893003320198367734973467049150571884833498947265719651720770716613243855780690122536506885334598541858853238495408111094805696192013363633090016016970570606403320559907607889008439353967035519036826550779284633804762031509340079834861441003631588838342508773876807057775650713308325531675605358223133659684029328947111596312749223936695762024088202551480971636603569061884558355251088085269965533049319348982430838021321383588422521460643253603584252486777044609877505255320769610598676886565443793892394747842360405831125823227212742957508103775410832273718351080953105656928589886866563761401805492334559104392317773984438296358195441689870081697057005249561145590598682946422145181949854822703609241211218566009027301671544203402641460761359771583343626056060139381582839685007022689807948846367780441773191081051599811691795617905672361342684956590573895820761089559547175754296759125395341459546780661968889818196666948365075373462426303367271777505442715004301853622970873281022862428830774358962783584330839556146002452571245865464177068421810025999437605240850354508298956706484312582276393870378423420663226763234473829967073294964671294766188019354954342266490102474272720)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1161407129260459251955549687457698212751037063381663279,3822963164830141073468485221975,275031392016862093199031658998224947525714038668553909854984301985472385859171,393312954800620052157340275284560954842751133749659903874480422544,577186689631671307924128450328029546364670,3822882158535977461900843892497,86236893432602198312969610549822127248896296173465,7160381948096889505486106549496432266516100461187593093019,653421242803839160090889090640882869682080,2278040604568644267068542402468,10393056571445457335245799613084334618655047591,290176585582145508414209961,3936558699233681726995293304313303804684902963566958078014758490161070,2545504568762881039713123418032,16593061266869483604932888209798622722035171251,3222103658111218320980794450644386206819102218216305599974691362258902,8010925205779854484987349711862928644599550823783337573527139214034341981667761401450417061314554,48013085992816808059970087605153585031607969740324044349325311]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 249171763403117874640978749680374000462479225659278030954510369994022021989613344605724949721366782317658728066567464591924646909625172398333290335631969891641280368871051076623667944297443745926950319994841859930352268986246122981754475382948685099492279838770557111176359584423700681651285440091610318427592399224270688929818911786947561416638839148617125825711944945803213027891055221865954704483082211660916184145008207467439507339920925341668905270056751287154054841132125876179041644558046615925489156503186890232458624571656544089389166890482842724456983597648852535437720019958727149384406078510932040146109729940505559179786159948853242365916512448380493760472455667393697347322135240835329506469038946628194327837318773181700315951988161059666634922396267077892034608860200153625622892524750385694580857056173643706958979135970146504589527574424058574653664771574664804175312184820443214820801411549214249360452786144522504214046413015794281789523860716677773253334747180336299538734530309079553098781278655349292300459244052470977411212134616075656109734577439928718081816589460535952892558549723677418353879401297822987171989938802942099149528403568297533311137217290909558257729190367813204010380887898247952044354346727144335309164507973260998072053143500246430075798039257214122666832837697146942234880883788670566449676121032627519390974876644382833062602680719437144997921321399617587344296681388132116769126848872288951666706469421239551562446437012973773554139429770106674756249097981029650749780137733892841535252527763707249545449386621362527327386749673364295161187001688426705284829853668269638880862484315035594982798287357477824530543859080322205745362141334814740211261132658849936141015976477257451309956246861205610454304902148134626997129837236091294231712220546151530989891410669913815104431120059349024858653735114548359262192403573081544716681414447092074545324265262241623070778386447201982740470777369568099671858878285514374281952484316552860027037764387274370207962593238592225772352506875860117429346750340391848809101257741287978515654883365259283778243015329691579475910444526074548033899489017666457789138296818467796945349811069986335214072930330824244555021284124752689710701810148440738411228916598839304445875549086357604560876185440853287069784115258152918417922355751083477705054423861096566546406750664125357881268378844557864408666774872460435828509573759813502685382150444946888135867498021173032909460780685972443364020597443995385446390355873829476156289492973696711553151926151427921594359912561301791602692651105455482870017793337254740178513771310438451140163464245260175247659568662520067601629333976379113855042593015089455891399518507352358991280114334685473903803286994268912128252786903747791252038891764004487871015180148577407525610053854039422)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2377131425383591443413914239113,36158590867989006237939,620742832597630669082541921043231653576948,19473014920285187457047888139960565,7945043610262381597218050816389788456109517615230116643063,874069328195142882349165430330213911422170351804825871,29694725349282662428428952717967632,67967632006562930296466797047227206793287677722908,7359970114161000975850354306037402381637992760,2396882848782870686818926969150,4561230572730478796707069963557969780086643732963907551556,47611253243381212410487697590695349607718512882944347754021205,3505987652402432195911771832662,2347416023276146579223161061719,306099003649399114785758845969632426090015801721315803952874471911,12817242366039810837859891775284005514846350554467668581671421571375322789569857365546431183798783]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 240141554059735698698573497896386523999653377320533040413993969058065883078489464771656026291913019636752972251050153582439283015995224406011457358093372059271484738199645668510875752323757132160607127659349432176287743979471707158043640422981330898917477177015438896898476992894069700338576310406221652133490453980936053269060014071331481443322083418152235685811219825493298912147770441600742418364380335872118258347100616546275249607835019521701566631446842581877501567286349817467460758342372142590719559966853466583082736957696998438106047044628769453900126332784004212682510379706470542098733013236621343924214096859901511118852274876904466597377949525554813394589775760858288205544505953575298413010304705076710537406455797546049319459570461827635170091068533926806812721293773890325701535871513638064316695762241945220100475521075519409055726081779852333201754029406765301090163417837669689247371379868567897258838874434777173360348241255655185973873269792721607664846870613423073556993698784157484137505123188194705755589634941859305930596781221468211759308099680724584764854543556932987327041178662274006302540430862023662578661407156727608834371499181477126734159489496679751907189598956865504795935937525194751340341298854932170579027459272729179203872194635978145988564721858026448296222495837749123149831388806068443094307921001649697638124828825324745329574800472724780119633478599162909702609706568455718088902801424532005603388892827923589910836516972288923432969296282657345064974090982054232042797018895948295342550687631714184863291034484551641802505657776983137183655428855989863915587640461230981484341549128729369232190887787985981043740923491108196297630591842044709421220133690614652876777120628552714398594123774271885524396925807302890423802919973736088301684472114496967116585012024320239675347493104480197486092943980220598549517229925557256447743222921334233593659856503932033725246280778325632371703732128186490940239255766386663060572031702023609651451149799348614189715617611179291673232124085517292577380277526210339802277549093057066472074442636038189918348086184405391403114195357991838582479378663148540643149985069195878372636189189399077093972537033193541678325249392502856082392444723085054859716341825953388790002304840627691750183627947845612280085078721365165027524640262290059629581772777262390539665997809695333166114651449196535409593711902136612925857922493591168133934328875025622360669819224457339552322590934980058074369247662972496250277186308153899992989640900089834305879385546247729285068570735662673469018465243448951194182778902659680388924027115810948380586894911744561505741519212515136393211570481472585458569735542384789338562765615480577656143661456993504524645505611449856745578825235070244838500042409482859608125730545594126806686032)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [4269863264768639580,98525823604,286549807330674709852504705,686083697486815658125580708948123398455939,3302986789926406428379825362111845063215598562902282500054015092671148,3302988435430963725635509256691635332244205069827581178280114749915826,202063426606808986057456325711746220726,19879138543003871951914876933751523,4995922319131384192462914797183565971975258865,19473014903357716342539127767843570,67965045065642816670591888533782085167941870109479,67967632300570883325099297616340647769069385368459,67967632295126365454364282200926654050161093985219,4561230572730478796734984076067238461578813529035175576518,4561230594653270987420310927536055958471209286905681363957,9489769153210041311950656806501123408304228135385530844151,350130674958696502909615768093297254251180883562534423847734481488292884988927]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 102495273984389667063099840179510022097833103653748003127740355840235154703222941956714211703444097155285635655062628051538362183451434559384418380954563904793755241569722857581542568707527336765087656020631683471994110592983366332661321122537341372251098400708342108301911631346002447996729831859879887834880238714293609314733963417741450100741382000294472467110165205053599526409668414875355713708264457481660111008748852338962596718749314423052181596833883058148722452993517470221839507580604303156232358282254296317492592478216104938962394950203813970597775770433807266142768321757991786694609327663185199964224788001124254734635056932120369930955607508587075532898611186648725678219300764554879222607443061989685756416822134298901662979526000375400162757490975578163353701650264325840214068522959901331360167716726524060071279457033082636138607805489540462175259615165118541007439345794725094044758939510660501834270159629636407249731938243593022749830587378456914004675944048330272820977001865692319686517427084804654420845210096467917564854720830990711067183247607392208566917504990326592608586176755074209699589907531031783077777730895603653117040564578886653976737486797016240240879028134856283837406696155354550484706910335494798347544259778194540779517434356366201032863641027991096502983455367226335334057233355915826625197775645910972561745398214110659026538136350356794027923714464071101683274092865418626288198901165286096398817743839673591595233859280240313968016683446718577381130546549862545682485280632118114060273580766548772785119477232756602523250486317214827973091967555667228892694059810828247608304266444299387654509860600772885390991513344321382837863189576816757687808245646735052398142179579027014501729670399075087622804384932478294899493087506893621603801971261457970073481856573706860503262429419787339023878582291605825877174054974658689850205790311697551682451197989225301940891221130670733187037556936282819277533911484585124706948194507904172879018901904696084965853903457629620763158187212137194213761690095803914601744558436156021291542429840237014416079354273086078154851195170093066138583743620957744953411646894828075239746259271325631328511749465592091482883909889808374808587197729029025479468201913719588745363759138798996828809394086316132517750012350992627688154736006302811162262098383967755895741793872055032124565703521942097009458703555730544867159981808107970528811912032870254675009356076522933390064298668328577018113508099017853198825050195554826536202616065503105458216269049010900267274166836284376974164180239909926555379396517422307460083304339844824890247946671418803814565241143364997734165686842154943293860239495925005027046541848867669713453847977468044397368611475855936979582815726140557046135257583166560777737021064092884)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [8296830078926138952205419561429089196276139483,290176585582277484705269212,37340479560588304369118,874069330291412958925156465382024719920803508115424735,7160516640090105552894689619153559198081601208164928407009,7160375936574610720878766642107711334367178735085831800290,7160381948098985857203869124577189937556097288392138769891,2951377206582420273278690444772,394968704887751123605168816247784982931826013484366792073893070322,4561042002116168154772055670685503470323641172189518185972,416360263102868303368288283141533084653219949178633973946170689013,5230619675372910280390142981380444458067637406381547890963176097007103]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 165883536471190040342263647810570489932750849221500442677331038983493689973532392888461891103268614106350761539447766271270101021839508482159203252361376770891838558318379103050457941637907543283653924836552571363329097724865191735381811980794083049307496319870923977366012328378474677604948138807561225412667877814712032608973375166267585537897779012560577925735905180512046160717741759185546112751949624825635134094440218945274523777835183850162429669123205511060941883297565821337896026054751419476271584305178436571013469063368293581034119025775123393190604396879583447376532010654837865936841920265529421249756550964076142890888534446783367014230323316483220484603662732448837533964723467593004832547495376239075679704267519140062845960820753730987095702720787960313170853953396322001080053366044651725534383730662067743334365019846115612362428421664300068902506308770962792312502165477788887193743958147546961105415117576769135762178221419914104398825629656692621982186727613037311479067217832300224102925256916810089246980845734798549140348868090080708431745428030455909573196630997813856785166445107633906504520206234049720981737956925953679535602785317801770789455369403305996942463369125865965205330369253839835107373937975503509588136805167492194306600087388620078894231752877927777244581703289848635083296939010647856105156101624514857464227803741877293416336845552086219639788291859889498810861052691212809990549223433926860864007976715202735553833995236933713529345441186649698202531381076982317669144175613255879157982910461393248108496250437634994345468483204764643014384440163570439386923352482055180089205711637184674654993298500011796674599067766982995184064676123130348297444265096081446600170163563366650106309284063885280564340102913817454851943700214669696429706843325061496010572540869425079613816847777010504916722403989754157885616406403511232585044167834845585343488212721729892900848969278075464735971688518318986881174090891297135586056587428732877257156204064334895512919882875567978018891649317127535155897584688675209584550665738143899865166372090302815337893959114404871477350296907355646432810468678410212417027072736431083665758577890888046490342636224852080552975894067413437363358432627537610015861456359239629126518133079649821559315933323786621636661901006458087854573318737620842745850517347323751173141410505724453848564089579346970528161384765836152159090202505834024426706962524625099160962278969752003227400326241488096333761166760690988729944930299213818225182174512089006323658630566141880247057370466622079750580774261092163392437620229464360807590712013907638731947938363876365462472420037478731169105696454001681432123405259467301849201868662080300824976857646138427826415028738756118963466470104372845)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [22585927154022867334879152894356614344128009871417892406419903466178633109912229725716,158861975538301123053211411543847650907,179464684914691975554412646219634656873,34978719823204457105018,1012796640493873779039554494903840118360026,13158076750169312195929872600905043488187434976,4197744089489623010,34387919741636398401508,577186689631671306714759890830232616388585,17306690520512781600532459644576149133025626096,3249050431903530489314419853035425365046262577050556353082691288254455,1306807916267541428509211126663719394953208,35568511351358693427195,13292485602726018026903134956682077863983269887]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 13851658336170958322124473955775129876662514329931234425939918984340774180066484717339482625088150128293329523768035635795579541043746082294391744347857078016573272766151891392230352669544961746448765324634032023462046934767702103302426369453103109113582042729279418133054720232585327026505903320302543624431490120348223775348151994790795855247686213118924210659970256018338670483878852130299792158190399772226764391718690809694879819668361956090914075956072010878483986982772492964169823923328131303961554787222336374319987279543786534746211855042331687704519043452929505325243561416484982058826749534572033720817386789982932432709571278624179743782050677588605114411479298906187142718670429060259153319885126836133566636612927414346283043954965859205942306050253346360270387170661718778189862429096804537762426047462611964790245026123071862608303923960129426284738660289720949931713503077375187476752695418955193504509196716259886103631982114109358157496091189488918799082499634057353311112808569322108712369895379070954534114529448735954957636431504227423080219883473388020140354756865539628696187025006547451522018951566214802671665261621161023190885026804214466996482200084777729687129372969443707351701804665995382994288927312539932865640638957053163880671880142410961706927754454311481412348491014137927716756154474923998767645935271194311702454031923744052810733841856642969322810115833209519632077516908797563145615742359999437848666809557261040472523884412329599850593515048888124724980369607473213288273797030339821660831114590416919508679710887054703573147511665705233579329107036022964368435432550205220992175033647839750192761363045134426202266085938293696218275581077759993104494802421533005578146381453193611235248599680829500985956385680327036779123946119975209014084981351025334557385753496343028580166281409194909169174350309541132529201069816429691376717795480477472794178417001804978724488851878748271749409976939913896128676573944072401681240018418203804234620158369158784780483227857409516592487961545181353259145724998193736975371233857605385466897819853239517653408824366601199203334998893351479740469707863426011045500946383147107744183502624740429653768411159135695426482848000389722856778479651322364842646514642132541790133680045549763829393144812951998960281209239150884033534812735282372893023045524344817496279246360250152056187520385127832149863265634328700167715921533490053062557192123128413793000241102344281104173537720846834987941743610034486362764962199389974400028402209603530918865535255808505729767453215419433513735561281872292457168150238705307116144173035182842482750453745017112571192894591621253977582293930168058135297632156861068023026626180703809656992783972180325271215219896293074454306540004512723764522928300960770244225181810054578207130826227475456)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [34387919741640693434519,67967721209541062798911895188693903636841940338974,278078619405901543845841183,1842265156935059471575964272931,296215901279343908645587266,1960152059466109557670251157799530032023882,210377888045741373277292875,5885339645478511010324775145136841617742605079047034849646,2507535058693335133548710827567002899447097575458276062012168428800390,67967721209545718260953040563909653097324122163630,390030583370514892803007750767179466343797994319601868381018606024,220755176009741156208144359791691574650223567271625723955110547448810208184778,26174549876056214897935952825368197957646112615203813443984124425569257943,3195063072279777273671466213910200345549077118828947804108323876456956,64678985893318367912166865869392330635892471581183]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 121701446051126077353140064987449948622557897072646977127515629306646672977835755002463985146075275815363260287848169415857843091104275430961056580814962678513751456440218991535372017952932659223495907318356317660002126888684993594597547689946303841153917970358883478903376004865658174165671477259098672898974137297887076707265426420149198760830033649732428464475171008322814338976155651232516279957659974189421676657904665686858451622725581118562340065681302577046146845756400689174133699533619914581087328398507949688917709240843822071821058773693943304567612065231607473615033703041566526681455284070249574555248890990595310781887385134017976273204002397172228866775088721287930174878898145805919651184032861018942237687177109227580877091545895194580048281770810547208977610193769433054379258878980601962613054216178510837519708984624042051372059499077726122658961295676503685198880627868527147471418793552835233812896759594843387169258054837880918135812817307394290457876179695866554352320090613216749640369495486458645736440715738979785126501505683334244016127975217080206828524481518574510679489105327077893392157146503602824033996007333271409102041279282939604414288948545861432741136094608980545350861559080737213224366210379796700841224136783236029654055787265040827912307770481632355635938715660965227248375766812877687139607261940089840499559605644088602279656793210572734172833622021899304295309377507968359676800918179237043283947944687705341766167962442264872862833518581347928159398164092205788388786146909793439537665457378952693971420922753408216423900560399365516711741393194723173380835710741329708680236498148081052562328477963422001473401172506661186330662448090680786236882345930926847159223445119218170766249558086984623363524581458421381420611696998064988205360253794051520157308086763854887785917481782917568899494797606055138252153614609740487322417320681040469839340152559761524404030418864320040758708518682522195274272715143624724457747229053413112961273887755353657902257149393642189599415611785154666565432906261040919516712568260081468890941261999677354117548088909583625525639112042843927541532973465018425439554869151522316531418412839650891024543470144740458746801161801604739514376472888576977562385642102087536432983069678354751492622191475833371063969838391398350034090323227954526853806231196366317503310588212636589804934926438097633228172416198865017869855487011131551752867641224589940020683095403414692237426697617422831813443678835474565656069094382232079570095897598967453885397984609203540092828581826206237124301960896675339319381048723493198029652277705106018254161440044456995829005930787488461119114033470022820329469520544813697692563281542143826191138747741204778928031996702867847738882148203411392766773160084490287434244908315163633383105233824234873050070232447143406268334592)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [16057565671146612885349941304738898972859714099,3195064717784211983270388924654464797196325366959885451947836908456616,3585247978536028841,620713589257185039024618946954182099421896,5860972411230646925815468249060577043597473224727371926235,47611253387060340733603162900094052121928090684008479464835808,1077623993216771958333361452033466234304822810552584961,1012754769000274410312778866073154124729216,67967141352054278909361728692568063476879426014082,214005255367933490402610057,45802295497962186830457053846636905740263003577076027431799718,5591109502292591856614263594101828212273074600515558525866,5713825884832423269344346364469319149194111113808749611948,239280430641204768841335005815197944757,6571897643400318391853548005504220168940014858326480473014,4634823307153317213452065353368109324072977687964150877143,565769579070617589874303515314299081527247005144927193,4634823305689094868870729630944541055739642797359053884385,288967659168000770025147362,2426638141161691225218866039780,20873388517378467111623135396170667110184817291269285388417283747148418046,74445611944436538861200889071540816895]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 28130328139173814640887937963426784883493065498067430167384512465348336360509885813843161759964344053345420185219005655547915467702012286808469031169255577185438321141628692051387236542825891161246814525854163092872285558594643339564825549898662899234306376590737848224145465198282457125022992915188194298575026495570222693506256868754952395151413248424538940039757065402653759507510072396097071911326850719629352135106454864015219350371918324059947936662053188184659130789603947609354147135512899773606113926818138830879646939586070662051790002810711462272509090880735132562064116135051189238268741167192666458980871134069752992099074780379314461112064380213530733409297394173798508077736905468442579114653813907248161252556619783797816889204150784476788002292115981746839472958439572998631640581170504649432799825789056562875091996553008700562940711528726467570635099590269106969300979431224421073461204709656357551684959243466550995223975069042788926405782067308670615344685800635543737978591209436821999465138581531815386689222718778383750092616502228051848367364937932539343295717707472157954069284610980946639167898891201498038025066830931358113819018313170439456990632998473608243992219008057958849160739711963483050424989770327668741437055415966746650525955988842695114069242363968940829189889816434441184061404865346052505746563269658606447954644480704569617401272243021808730803182281242725651154504585264498237121206528552081981915904695972063174980527696578317471038011059700782148713931292511083619382713157886395044891152569308228277876632413365686655051807592504478323607979672676904650301941601667986346212891939221173066816138616237065895611761673769227471939784355956682565449647695362593878001691653402183880690295301021018083918211216932676638771026261627116073710771557998368433457548150102670379616396569988765028840532737802395938245416997605417743947432935585410568111301638786116466100603117637857547311589592999619306402120771695202225378511607326293829153973766838682198117249203367179663959631386922252265353396100532967259044310924605584138825877850711559765317219605801962061385891402491720832032636316386981888476507983635885653483373869480626888252839433952141043280519905035004366979568801442846872276947808668373472551811709884404648493308932504417022208881840209510147837613954266499378101709855880044217954187429551491131255778882455022930671491052619337134759334940773658626241277010424434539919744996654204304082054151120683262951342447066239466258259963375386771821986345644583779277017232744264729613200451008622786180600047689640598687378375630721570468207299139887092475705413567506687809469534197647695334696359102126814816753620976278063068297326893368052822119294271305054247753881091256758018343485718421606699507147472649919078333400059689699928271696040528734137673939364962723042953)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [706453727617015609077413089688733180077797978446974075,129351325532930389502387648929028153771181575589010,16227888790322041605967730433215635,35569520102706621435110,706453727617048276184637499781225664040111428195274071,35274372338281670102362,47409307128923613877323520311991314707341738357987357596274026,3423015024702508472,706453727616721600460095413609095269253652219731070460,216681040238751869646911878374887738879]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1913754389191293242321066057858171886518135221372754467127606693749154285475597032429388763198906539490215990162712249337463787840206043905549570300912151564094426979259519187446136992375159748334663738657816351823047279352519743305780125323356481974869354529335195782496328188653010824849072383887417236855234468373577148648183002924807240419417891902329737436581365823426545543455128386400419226080371681386654004121579382762898331826592656592821674077438453989587824646057312037191943787161412121137995157577321179763508239639935853604899022659069695887283443215047532970400423865028276887254862516178758464303952979280581891285281670185661969480662187461359959475687254322295249891027098884260279590219244800102720329591557160836613521585676604456464267992647363836106624678773427288984854213241235864223806404237570595787535800256191983233446008684614350575678895986172922648156686113515130638614130658551714096150929862102211637859459841426510203572596435794222402729283820035932421084741397214910741948659953437389422262268558018654268477693791201879271189636512471058197279868266679310813161333560359373556649658203359799215966428730464239661889491700737604957292205414847230902475730003558882881553010222707804298527363603904326254337476658492825032432289818901380496304529479595230005540455891471382708289084589589327583948041781794178974627805325537123460829726113415604031930491226268576412251386520691753480220083323724836830289736729461353021806752988533556014393574220988606043305576889117329168652547209111499377064236182768544395494588003215418382017811058590010379170133585321633580024502790962331241670876238834596501611432533103220133054649081165093797236683733585224834855657897094082033546547304373380777126601604527614215717825887733683894196336339276439146659545230253444839351527031167624295420484584473679024104964146396462259943783787666862517816376551965648969151725161512586039004186166391016994365548610303320085021298888728030864065176611359880742236000251954541609336945557601036343197149677830066331346699413672172425536415126587497955967267123183232017332808212122675556693979794507387281147211133232442396837562898192559704638240042394814320040471921764206058091413841202072249699457465339237757720410021965540712872085980680896058913274280724326453880731889461328155906584465835131568032031372943452804648345147788704300935141918435587245688499514800296802641006642246713448384021183984012540285242956412327032589393256333809526838380002480080044339526251830392196663465691020962515080071223264896874552996375461304212366733937201707467472665820433462815234333642084228305896362943999972680600779679694438223629727815386917843134210922687939436127459580395741004258935309664441991167283899087471975443436803677281866626708060051809244925)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [34387109093712060665360,86237027296963085749839315944546589284706386398801,3531053024898436690,88066045149871437919593063524777566978814123757208,709462959488312605293218886851788490723539797772816043,390021945735197108990280225525775402893031978839696638067947556576,182042161967175204959968179983238053409370542154677333194751413560854768715734575971782394,290177175878039457922240292,360671224188900,86602402706295811479390237152725660039620369534975]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 35303184291112837259629226366236179691649792864346008951080910821525785615826875203703467715868203868718548602913229030999121820710997398586056352473179848548784712873016950271352100614410424572713664866141326778370898154723052197968727010561093985025097516681366278973463052336846354138261061877068875209146604531256619452975278204261216050898532834848545692880396887938304357885254022604819937697164972706242605482782415735682008384171381665197186567885064261439781390910589750092837636266847941660352878871489558989130342743020623390186514990761096155062783386799353859381452333230502538362948708654639298222624832228829229720553728313602196901229964713672148632643716574350937436184971821307074943204133613936989281677554740913018168191590976704641062103993501092676792896317907455952118272137887422148463002020291530186275407108874809514320735960456885951554231466450918267733587880627826953753444564144246532474179299329844950128262956947855547875249342732633475703455972653969130091075892613458163475178728954319455167957099194208645666206333931592763994279449650058920519794426095401488077784527714157023831501748368977436460400624374920451389250173703889524837031426821884527222905816930025295587315138027931856442942381596698961297036883772371041349132542430348619286111328047653357357852298778034979537024634401492982430490954312326058361438516568895873528171262225217072499169420097896609413508210746088032537354536348313467734969529346138452081372303072111997645627716632912097754479117952413877394657173779486646984204869198225874879462969061712619397352854907115804180355200243705827850245474497790308367400355042369946930223479357394014967966903177625368594742529962212129745130289585443280923005893690405583816299408419004942972231241627835748926875418488937398286176410221598248563105318095506174334649915486560235102043144049312889442087248385224953022402905021113399089866736159833125201952390988918724045086592477660762927718109287863629963220794954591401695378947652388495767064580918841652161230442398756410280978924902587727148446922243276336646339527266249522806571927069142738973658034687503205744625696067629282311532394451479101050939940262915553867067712011684604673817170005439146179034417720115043378112396597342955875393177532874356298354331394861542244008424600416714252873104378889681088072824881202444694090488948259256714553131364908345004670172686252538529847959265375924379430102490406602443743931468214580211400951793443425573039850086693083320845621002632834175182281420838201230266367674589151612776548928410809439699690925530012480165608812950954178216550753079050055286920981031825368592782252941918257406650262985989008553095370643004639390046959819151501019338405005158181683334591946439158194266162353176916117261272187320742543422187675279425720)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [306089762284266301958538154174561325745065737212109467185689350148,281713366380624823589195784,4561042001385417401449459859410165565737776673993435336714,35716247605094742839663,1012754769000274410312778830044357105766774,288967658645543624120390009,32248154070979842005068452203321105814197567037857725449067029900178968958,9980167726287125746625327855189222347062224654484283543936,34979134416093675180417,61069555694110168826018316866609362315341160235618518125728134,33649401451544508092811,4305953654573224334,6106150728508269340004183938286995520067518614039649538461,5787397658030816719656072657680953862222562950024280625597,42849115060886240051364455512760992043206103941421889394270912762156896706,3747032277394575811,3222098721397709001710117133106948604632395309711629187175461744234977,67967141335719392661676460364013638241352495092194,47410361485876558817149297356004388937526740514567524473590257,209898341820865151456867386494142888876758207124993934003249587164276370657791]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 3285377828351240179396906006732763616671823497480522947205037331599285062330338526179024227799468394872390955171886177653165120394626866654278287697015550167942830256224818616969892114817040352282808377642722454669029520342832226234711949542780083897339095453003079240547371713262618409528480595786686739909576896989886401479470912813531449918356998667199236024645246516862370022730861849843396616159309095803574652258665405356541219479655912641147219996913441499445516001239769270539443966219285101544521218267562408338395357642651192586788340842505179317197334623081610257069155510828521020214915760683164365928015908312436118466823086402229028982446193734137414504578139994821423388255441007008544579444872880683141863948465404730087007619914109752679733672336648780184445130741965459556304468947932978681875608014604202198325391373373842608087543405325286435533242745778083955877562035345786789748760255478302886140697318987767048836051229960917820143199890044426765449777773198624047908779743590299464566409658650572387186558143235606433861232415643139669990093581934722423954171211267690879914027899273254893776328429906508007795194259494335780503851471916083850684206359395766715654658260348696001560722977856229435525838863196130710375522032756896245356908441028772691768041760111979671010325247545567124290574465426700939322068107655928744664409490689582442561641422874768224055067476401071657564998260519085658162473873791382776209229601797717148953390675668063768456946229732872300878741448912813333983024807417852695445818686997209764002941253257953084877548137260261041304242257471946424645502499047154388274869805045117050709730728034292136871083631024543790064034769691273402326258419761222059365658386019968851129433685893176225827181395778845411707797109618869983286542092372477411460165052577265114421131991891718589278549889423950245483408668788395977739246267283094896902416776011497517096662376257184050391924049568447267931675211159724282816527025958941934909383653139679028754042856840972208560856100375231307822344575995481552249166646125136951012606460553092363159821230520031587698214267318320772776435766868413300515518132490932756302414332557691542599018297450845931853519711211307772698947497679447009314702345764100719995074849329904668393807280126227055953312768082002959928463743660961956351758360059615810541684040996011757074825128455175007732941174901791170132034362459795233256707270809137236481786286362817522752524406951254846412234215548373967983987281171738670124929669059766598376960641311631971618188931117788345180573477344780708328491846835553813859740806669898650669435426471029503662710934640482272589146255818970301165147833545155957929947190234989011051245452504727190038182943832156129204950365851106242730932579359128076918018701863481024173469443450846104204012360914453739845)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [4305896479969006091,298639951835353019418530316,10348558526887209828035576141150778891624993521,86604365171916482895821845938582221761976188752805,34979242509050390729657,8296487067653655453719450762783565548827661266,123632484147778642120428242385641919445,5738220096576712589979678152086001554925736454009076798443,26284654255461136675355641393842014893982198551389278540214612191961371644,35781821161581819302678132922602310712318278190521888699864532788009194495]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 472917911332412039448448100805452460464561536378145900281003441000877458302304731548715707935265207510684905642378989301335371704004648502297661837348004958381261608919704203014136186188932845297894332373564067111955630715952283372373341855582509713122970658286162468391377343197459610554037399035800305156799593261040312081879212065190770745590594388880790047067898115877925617136678549552519624992076468765002151524758450761230752242517478813514645881611989421297335386390646769511277608251682325607230064128021198665562213142124510912869155668203318865410973379089534676711958088222282887146326460516193799928717058072797662430756313905464580672066202990346135323702884024189990304798412682413455405366165987931462764051870033220177546316036328167811952088276158497054589786733621729969267562787849537584827317563471566000001703635461442644387796393816730000654889583900638988909111651378258864033314252121653934497609385597321497892924875068590345338204911996225621186305310207732097958416160712458461800817015812653604269394476029972766580836971767821803023248975475852900399250567387145177941391655771405247148910589886619792706269866156509962254440595228657308656255352861239317502892572431790442507753587274991034508126194747243368150710278675525737445024443935030116618030804996483244872504060172690875717708345163688394421497989324272388503972736602427155787538127435778030709661801098997153518634518500158012212453385778502141996094865853889688556303084266940748132264050215700477800190408462339545158481990522736084891277945600740566538230527228724927690927216113892117848582952806951684929986326369257650183636161705915466843790539780167625165450201397856439318683604787393885900968080278370110345100356376088412163665949535982426879561921129234998179825102964529427013674225095340315966129005038250016067899310982576177028587284359714222742734013977956917213101550449378783117586315481900992470182299170955023115732584037569489461144510737951844788041112112458583039473322969741888908459017855266845416935832668896348900334978764135867115100655800420352206348668707838133587091755349947790119901376476373807274708100439035222504540111727796442825449860809587980904448899349216309029484591405176985643357795342035770498084639610469140917526301866175197828510163895999964936982506429705394019037552027461753829967730756941585739477294576370573717014710104105875966773659909713484298250902672190912781736494703966117493720941495698259728104420332100272488519173395917340601164398261286845214043129586539571832543899954123959057235293608550346144348284833135194592540091985162290414792623848991887931851298992663954331621504885576210193000088687679851168137823511329993322680407887807364404557493107357736717687547856942165262021967238545565174226072611051124195801143953560893962850486213)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [709461132611244198818441812628233350594756971830924411,1012754769000690363002862641939152850080900,53836985494737235945959539425397951706958030107049366061798533,290177175950103655205983429,2545500943018565977942140540102,215355787981646159299619481151480321228,8296465292905648587071882534908708901047457133,6571897657285743683251430099121348812700415079664752743790,1312252433732628251851591711903682660619632,2674044787859041417347840824689,5811920564128480027911038180445411641612835429901796595088,86602268831085100608055794360030554570060971857301,1320133604935331920885082401863142777950841811983528914045297305066743694846921009221708502446,2367224271207290943133915305392,472880295017348242027655564906985304200343097756898083509377188722839772810220835738525283817366706151088894203090431]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1051901323507236358009346061293923896830866604397022137586749785240058355996788191204836327178177503546161424447679108832519014273023343729616065805745413021103400000704797372044947409506546342308322621638661418618066070149818091343419100990241038299436456494444893242705666660566475517136807627847673261420852207768490802549217727147158531223982772860260262566296442960158249991906965272372027535509617942155529200816762276170302933365363719509514811262537169511807085307894194549421124599855931614099367357443169646090537192142453006307480311247488223358296315180183664209176806929169300272824692526216633916806793765468621377989320726748408036642156463905330317396728414666574991808578140183241873183899511918554860898476917118285844690747771867678660697837094616907688319955072356798531957058093407318714326208617285537458449150438778023038358268124015639990886548359092854820061889262518443173442278694448998618799270166100756694198336554397004250107594470513663034569972841092542955442509912432260348523365486776642187031655682988004516829602844529327909101397127582422514521265442330686787329286832813270975803767655983555128308216251375609595256944769210971357209645004803579700943017970381203414569713158415029536458438732509334580942803656162269899352704157395777354142636407288783511216308228376616681069074264589848925302333407452665183357180070512395208822566116278860607383004931892673823923828303994317493227076181323435283027011339153680742416218230138479241096930426291493341673461866755814074041249448146874982926009025117289701475370315562824606042123238325810653045922959062262494294845304449521423841058390173212552181155714099327133745748310036157654092709175161137924851788877212766121633310562409613748560476720213195749990111849553891772141342632785954258295257919044775576792724684188065036804359531188409180777724895835020811847211412325898176386227241807680722692013787769413824326393142938841797835243603953910085785032195352305092751096959279126641541691689094589755302664209439395807018658168375688825291807939948504992983249807593313389048311483938647418025639896035223273895037214347445289488588571277560465260952039091972527099460799018236875701717829986898132232287094564315666686813954038606478775271681104741984037350775658845663836607772983171175821332439623511060708137408611444211722813390590300462497365438552406913244903849327091524994585063212778550797552208987425725270869526783233085426918341787609463844735329854073442645451529435429005631790373038384733590128848046643116507579889599431383881001787617760822725158916903674021292820268843899550585509779715811857146230131468282564533668549667911439232932722700840159302324595054286267304258787806454691235950932957903667794229090215006792397678558830698276116688044339845933845978621)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [536499572391250727387093090873945584815737915216180558857809122961,3704224910375070578017262327513,2674044788302303707072154523355,1012752110950366792284778808888375701100438,25843212062389469819655450872197275826213308090868322321139880364320446375,2545494897946691990631124457384,20852694203979300787261166489589675,3936537307675466445200388721062548939168454054680879648121163346040752,34978161645170427615154,50624360299756545170111447653414153650188059327735571717248951,754362849689964224458543017151836883632635031694038969,1173404599145507961002817087671137086460240157745567677,27894828100247558182851,10393405013938419413630791208296500071546181580,282916093679886323807639516,14389625796173553361566887711619739417882327140403751964844569496334328097183268820991]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 92971009270624087659928751426501703743116443350200464491639017327726054084838777964110239034597712333850249410747411631621443903000067988104742228261760246046350560065351049385048862688072729534423502413295842078034794190289454009167705563364209603500823627272912740499100010926952708531787121053576707202973852117326324061756485245817627978264053954397570668301550370527245698395216263861368200501414903175881330216358360869617359946089020725373620216124120511303556432868227826403470837501696805231473253157165127070526670405525242581910421571280862677309341828965172318416720915068492391238722806004863747832657819214628643973158361092141097758945389835783572098901035818216250078801528410524540551524664518222899358223555793681929282492953488841028832384583716256240267695907780880896131826090572418652239390845424063035687636955656002944639431157501165803415850605297112288377553424667432062508037981556824828196254533160027405479827688965829745105239494779739552899061634027585280210121242226149568152671547491369171940520932709047720889089179225378261907917448215040084371995876934922212439408980370380940899213174913535333328323309531897461717171509543420043667398086048774202606445250457617605093889942286000923680551239920888415995572762059782494208921376297797777839645889307650580887534466463312259005024401184206547203165076173698650375121130278343498307794227388732759177810763959583358230282578375404773360357144418705362377930508076999805012600088337521097283049867435511589609263379458306196896244621243426556420679279719043618765670101202851404750144302656120965454519248078722852280401775725916757953152160641714707299787460708474926599595379396060160825570673898770745117468485772041840936345659440380255875857011905481148750920739411206363556338633498264171312235894540186757746435665840795114200910304101134610378144845689320532109682747199102816184457327064572475276742550235994382715271611616683171899238026008414117446010197259173785311125508097839758454797989026214416915829627590346006969188184911515648208177396878615239367728525259606708248007132961610565006668994768686153356156690041058662673610217430058153593886362874313566868355458806886819538278646954582367581564792945227654136070119170981338350782308266841206079945818914799366995000574110674219440322940545618094666734207230964273608197556166742557627157672391087008086696893695954547342150904630750816253284860885407530514766809248328889380050888493128514681749052677021156626282408238144629850836753326174713814777686846166004212626017323478188064277184068011776914457506817593867262663167439191090254997333639472036582985856153989075231774334024825977194082165637746422393664853367649362733304161230679172440246373028280630503185103957682767538265971432254975971241019266790871733436029449928623573998123189535765)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3506143604275884340844338173975,4197814501456140315,85140767199156844472635948289428784789739901507694,275032717799286612355576916452804455226772647593903684189158088204083624368292,540991131605157,85140766839814673750393865755463487162988399646987,11107116064309073668768857905928516527709346062,480534941868453840355435110781206070914657864833710299247955630361,39095427835647560582399285581552500167990084990337024586265291148914546973,697489242974980350134248611095179696490473041311259074,4772333502970627290749118810206753202732727520641082601929406719154635,8578300837263188230674103559400773119939030354141085941960018093792231683022206836777849188473322,1238663107600237519751429595312726369782082950223863955488391673244591028626787506860746562041,792958232131837372708732330259021762013992879127112956803768350062912420674963792551508798891075395869183]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 328136471294462533386864311870112746558504972070135584179205321165879635857194792051223931722455314906026533521556651807885370263604674070519022567336921775397202458642528568562875956220329619045902860848786577632013709615071726922364298608593140616283264743957294624242776220251700431128869456358087266180413141998200876384546851464974822407274528957887912205596304934565875967925986261592534079096193103029726962568921926667703593799833049435330852925025264340482652414749411309289566098790592897225062232500627846147154279516797232947184382164322819593360952295220406816516836638068027788291163418662768078571901138705533733514397188596805830458187769365913519739025761503050954583482876037538860324881941486659074831019075777503243527015252008148514505806180937047526347409055452089651488857256971566016113474197539601296568692985979189801199458299431403528635553919977059085562912677610605450309085612600188783466498808443506982355902810777318626020816960505158658411337173957413008409358551582540412573590592372623991092358698045962104264802326770486967518286631234210011637707078046374482855002219424200787119896503878856980740049961605539828818445167349718835252276661614626252630521256584771204871387380532106245053919465732014225937297408061025241096832803203217557617235194787943837846194199483176330620222730525870522047026729367445408670710615136845103462155252191766899265695207188993055951759394980659280176654523757466166506989219070072990522576086837973270595468303913263520994838498414846686711995727745166746228357837898532907696580511836390227099551630312500568392146676483788574366799418755596311747211328783919003411094258071823697920202337401636551545125840098400445216540351658160112352275200673208560383606703243803727660247724151820485565876573385031223889910371345670675815549305088393558437520073089940928553957433887628212438636156866184784540998070680643410559151646733326261180505145303208359025994982373810427026103688994510764485867029644202856831088491841243671028064913415475693313022365965524176596335670600220866836339098897848553849655757624890967308311855417053176303642644265223628590858874678607936661255598692379909175485156882702680070161528533010757214088952202874828086540153072307499428773663542535496984494711142680253452967033715204906547241169314304261823998374523986639434287322086493798356055228136715488722470862763270728146476421866171203564435902338314241385770101251282866865652517627634805784357483036732621858764225714141121119995528655165777612116370623224093193597444054898606233701179469942492478962465666095114233374962516470821723153871276531268475456179395501382272866958777468474049025526682212628966778478818633121835964305032998504865502606512294527626357109572934110188465735814414012313295377156753625844220331137450580)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [10393160014625814666796126190852467662889638507,3154697199983762786727020468416483871660749301449828571206363082087084,5308181769191299666666197858163054652206308015,85140767166489737248225855796502082604122614487869,320273279386472666006711036597695678027031175234725933740702321620861872986943,383448765959436759118746804837286390814213022071335630818167184278,391676892353159391083218307607141804291524782954199605143415249855,3141212290136760873109050567610667731620390238047186454817247651388401,306087753734301640562314048897779572337446383567208778572492921842,3235537546068279067276885418566837912811221556936532408054587874040824,23679152690297355903450614795790972158218527793351154089047507588241867959650113248255]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1669076841209544241839822228450846318551512831499155522143474409653461645779099102377383452983463786813831152457896570423301852854889513285152259820863214324249471438470630721724428314556172081045863262272529995483234966913726984653561160221198812408339887885698007394955377894532908786303468599064985822260657084991611391255690405634877641354541390561837022868979331706709800033822672960176951785402705248234018431679654768071132692988177091932987605818759363935333174486077320255631074845749568977165070466627862483019862900553143778199148822247872365823888356256269353979290119601069553462972480360608634888019245051213466263016740052485861325446832838187285345191186012556188642937840813434351061441314738010694380976799193543077324423203375729043982659284024657640147908319756227923784776951507003253886046800175128275287530972149381734005519675958100905658986876125121338451221623961106844842991116964895469794239755337512059506049480588082545080252406709219430056642584057791832099316018044153074073116043788742480901346770214096687290395219573368720514477228548010041081954683529270027110766748410318658635665880500288588684390582466462946994406374905609495887616546623183953039645561927632656321932202487125788504222132079323519857608790727783726537288749612756104301069073080805187015807839590627561508416787222940131938628358370101126154687555929918251751077475705014602944536332317576535518263146366296016335098541531551793061222693058283952516773693618533987250119313340529671672873757510842269348679832908334349009927188619636575747955580216685493078617900446291251041685495631979923563312377076571705617860488181653805486178709444563269992261675430539926734567257196071202570502134049839717137655376809322325296501380882637729289348056679488961122650309343614085450978978614054665748570746368398906144022973449503735182296771769997937394616903926515571399823162122581847732950488379034666386187911712683582585256007437594757670888781618788713594783908878487474100819285084563275503636219242968398533969358186521732295608326621198937532182856813622331607571464144855600679570705797363292193164376146758825013995474491025844950461197869223819681737319160490481852548876205787357948271030107750522066923317862245768642187701437935687749404978812444684854863631540893293909843244102654579867282043083986771766392449683979641162086285017843741949282333040453663379732380186934731841360899685656746988924108772569816263839812499406906732887411707161073646695882917959686584530893650366431186946332882899667834164250596047916192229472996314710220404408704140654650049364338763520498688839453050799932152812661211611682079863384443168717766083172909019851970175065358978148547410603954466897492496901698260816779616316333840941544)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [4612143445601410166,3613027822103220728924493809401451291469451650294757282748940104719712,10393160054503141753933820287658932434903457229,85508238943872446529582358839650651230968895200741,26505928075334078181951216412031016548852116461878491964776154762148273663]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 9634937864936541153972801208103078099036430434486580688711122207341574023370387902790196151869457492064869319730173153844627907108768487319349941995494548248035553060915171546560577855133773493433724391118947435308738087468593837464849436408462035491820434935747511249342471530719302049496883830327240717808263609372778213276631908864890007146799900166297803354063453821883046313742968704359721494592887865484336429786019408552230754772985058900084808553178892671054934620946725196006514582488478256341096965835069461042685696053933467713902260903383833418586414858188130169883736321705109802865544955970940170045706452812165014070971029883460244814084051665965303799881255292433879171509289797163595480727345413551277596895860784138619968421626387656817968879970719553660357944735366466382623350331055226722407681663955145280364851383689272102389891950267325355619359308509257131471337857685006669845132055679723142102524574841762896031773823649353583563853774658861160640391732773272025060310286629721214781776418029368630561045396977628546679383325393811852666054579365763344498774052502686617794129645628418998118213138983306874456428919002309124779849134690472392117108755461807960429512328442782084722692102369458733563325236386298242393859680756213414440014029077769103979101996555337562700688071174063233759908964965518669282592978814966467275374131000359513271195786612642621381200372185598981058389372003961167792668957867722822336460748324345790784724933773624916550550377075246211606072393477112223923460187880503177060540330279417080938008609405163811569824216237226545037516991663705072103772432463805791008390701635964744892968222131025305804161213033487297904417101194164060018410715858958558991512515304733956600698558359683525293999672041128004238952923999088394358874447579561322861575250545205784953237629152313586352863275664731600724396040134219845615948919561718324649991252377675465790197340994700536175889558312224347472123121803334210497811796488132415689441627276890490431930396392071769726324454241223806818618941007430704065670931722638133677353101069600382947129304929987203225294287408943833807387041289246225751767237171387283213075032309710553180086711692172443126129325360844470686259662482420386563285679436011816026916940230989666953538479421870967205891469421282976047680169229027221679492521385983175692771492917183955697550395231864124175772939033961662121660880411058565703127998911395789858837685380831012778278729608487105076400993003146530384654746437114651117378164307607372970734519686305503960054427105275671796024656804498782466713304899204533843530032589566284684342914310137184728845895705809697121341404113314538183351798002933599400177111237492723564457233502203681117491887579948090137676)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1268696290847877766942886443848205334699694,4630256833441717935,4612143445601214221,83313890168826769437086388494332636270930302295916,362874541334423,5591100520266227797747992359615547841905941627663219384243,51628770155178655192417002128315187439667108425755998439038904,108893112863574148320735710600430111040345564340155,416360264231132256334518003445010999932942085529178327710018265087]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 863689383230938877887270939688964828428771793523430918465598678382643586024259024842112647870319390660292440902340141318259038449223234588106333672432178614420792121703475526718955039271100457628905234818349756538064816631356053118554583578035370925236549019681705948275255548738341191361323231557016947614978998749372251762527631288985075501613680021517255263526904103219418894791364098641827349213892671743295607496168003928375784862311959615713399605727356245568839600633254072229396203740138511678058323257938742055806420891834837968109625038881522458428717292972609339348918579263339761618776588734026658616181916075103790903667122457037605462684387594059526261135155314014642391430854132409061224756556788268796645921665848735306215634942512925111121716408449789382187396621552997898184771270971497484604384301862201569050986920859679665629225607642699570030427711826101735485861978860476023147681563076357677521695929144847525265542557762503788346810433804973221016873340090976072744820806466172220296422825140445412024308595033612789991668126032823863591611581528225519031533945094033892964137690133524473874070559429373950009799972049486853121866943920766087538292199023337452284413403794682283265503826945585073701040850778555749334905805843345612677366139439570252202366868974233198094541875092909673514743538925426493525487754843120842395102769306843657384014810989919535907714714740857020795586255367395446003551413640473169959590276358904627298285800397873011885472400066842491925416580363428569712514975014895539819343313372269827675237429428788998569543477405766867472927372339440259784001284311206510400350543453738397548533955720579386236095468942247722044225463741609883266568205115901796883661369587539063929918317906049868958926279632268291710620089722155902657097576033928662849656909375640360184508939921967107979857930245899357103189838211948566051708014618327004751337326155228453681903478276755932556132297731435831823977537022633029047434965161470825615911474438106646054374564015461276478000702083509167808319669904297448406213435514488466332755902479913747891489341726240324195047407085004448334890567115173547119041835661793049330112024701696555679010352877896001092376552354080462813562183450359163225405428717359644917065338593036996899132899577276682063568833686718961574832427315849589296841830888342730872578010959595415294563743120819638189662246662292145524641672182466980790028000760983356290845259414393046757557044090783475863759520454966021998669648094389732711106026254537497873156401182416183553936397035883299220980911273129055190576046690147745454112566782018180036519950024592875091728893514044016689061953079636308857295360496326961137581268537744863404164516596766865432670039154696405480)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1012752110544282840481033022430236545081460,89525271779035957441618330039043064958855948755159,17217188045376185348106055539524979717671444849,89527145439080444248411076772437703051407649890810,7160375957036302709450758962931696329089356547654477373951]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 977770189477661489183211492164328875443719660723207023948222739291712362534073167648822776518426616890216839658917034230525896461163713374139190036584772946080232364924889334625485476860919440491146771848812119694006860730833102209102757800831366257478580764840500917596599878214106319246391487545355548189890758661917180543472200025735674946399718135099941423041560194518351664874199238002929204966231194576097489852487865182888822266506844711735717322568621547323273820518927035380704831295909364958304038928184740860038051052566845446754848212034183900608306380213099224228876845396858598151570595396650215003147470859819216793153759900991433956322228019157357146367205241309342930157864140032923901197430085324155838466099912273236240215199994713142506332707789410919390157908338619736172893861837124847909324929421977492595249719069213942543473910213040098586900930193953178100284711377621354279621809887334945195718077584817579527011699433158584286592279227511284730352647640061694250339509472541703008553945304738797432825458220892367664889655421685592979007970018595667916783620936419211599443068797083718286437200267324914963243945259471205599158880613473278944781146725093099585394517309888298439620798048279776711662663215062319023630746117468664054900203340322485012630478653912476626889538868012500679724349996301524380107837284775414867634344038765942997640268057403774828464793755949023922483219803031046651017003813494803563476189633669044383568083357995560891388423731148614343374562799493418548621530695609901597695840929525124036736302226049602811084747969542047871706514541571534573767684029792556071408621785187470519954197580151017959020778295124168239767284866267294993601721562970744790671361797520337312370419457655740527139256736399259764503045879996639068694124047682528230510114850551756191398221941660619428534343414739872450984562900375470208800479365180240921880160173405902276754457739701200445951690687158484711427340828721069019170738258910632173826859068706325635750242287470972081130227152695428345159716871439788140554940464270094848589183839473031706262301716402320525689767513810621670297007950860149000468670418873205641342383987976103862050891106806822814248559141555156640214339223079644153682902370720137904113350786281788122529781748988393542969019165507828143315352024071908260611502449426414009182414580759422862045097128943654075874443447271110466941590449945480864755086552707436838769284196336863473823760669476221349111562235824415598830585476794838230018742167401413452004831253331630154450803407686130423771721852970329299038864796363852628815066813783946391664040931762439072716886353155414269462643732255600663901255475558685773482863351618764772917858538722778007528686863157647175835273744448184)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [123626966619175151425907342573442392801,157528608623486845506126694152992416482,8296448956025152824174376277767347656817075081,335720295220976691588700806555248862105932916893687667646072578978,3464748115835013651062478296928639069853809475809060270664639488156597,87700536001401733507823961442626947935267413255152,1012754769244099085287311253110918251504627,282922587348111632539182071,4561224607976876838497052096032234285106627406158889182207]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 100934366696090058530281423770709428039836521147197616824649971431624022417927028015002592774299098139009363475307961016495855165038712985411545978201534731838315335175454963180687107804527889485782323601397669760578088512267563013668098367786018258364762233612870140770097836271318289826107417568377948760408019179331291931667982377612565345873198228807601051846342849730311458397836018309051670273308885323441613216198301523220457958047612537334052069995663474097731445464291192269008284177825022784861645953194636523948240965331341011803864923770751170210264124534818441573793244805681506512339277991758963789139997948809349690152921077248389325303069015592546597773098736932928822730491607438762845753956056532537289001993974271534091531210654130602248729536238382327652813880742253042392445770950165275452192840361823918992379006871164566965504786887389728327900555260148227525267895792708548611856669873630017777451259445375754401216703313570832615229173613487179903065068190389156701633095630497241715993971827100166293964647922709187809993225006565574147085076808867103877607017564392923277843560305318576482152653016897248723561336900297497590367019430844898705935429597242348226018813169701635590208344179211964563775100389891243840828885426257181624437397648528157751980363526641745565462014170903727823216053894387605865795444960913126244920072249971202481950180141116779386164092483712490468006484429941801679089509530853431748868090738479796628507715592958091390233689202095007501472939223423557614887560308093628589711538914874580311550874899322738421650738797366504279046520026433084071488569820208630202608728440851997729732389178092010392764630493029576330745269705026874214563235904760522870512898713492967430227365425574462888391840737574649455209828626468973404290472224775279949770943631586375794300717995357433491968352406485437540910076002665593529509589539431712026475737735467300767617663922562603383329820758147983752770870998979316362126458893620022219071271831586329158475700064799159419108965618579808887345879321758272815996987888044527688421073096784684246001900287639281742399510421014253285394265231463751388369856606757616752971717029984188441487658179180542084756395614055925959513059636827893819158143043781302232778746390353888195817895864409726954650997218219071423997250940332182012122865657783169867460374970514787074330427848660603074228987545024069501355266441373436341900525656835092987943540585251695861116051842275243841398774403265792746145801974082078437059455410463892073178461729899093452020283934579274993217060386589872066253100793566812882534579523003082146629798217936526919478002576123189787773374390139300191849712007452029828884470260717303190714219962743780988246026932428456995164165531220711126441876061524921682210048317866438824164574260367052)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [154205538634024555823867176502291555435,123626479494721452785910690867656746204,8296808318798909189098455905852770741049844962,51628941812642184357734173846041441535415175097422809449850087,310729652735307493553104106,533190283767876581595897541079095692141111452616632706727806199019,10705610058031447992923833460960688070107292992,10214754049049723435032263169766523851904345424,10660768953016928413425811243307210727405872467,90623807124574017812317060760832464566800462603696,87333019263142591675293511968518070950544602785201,3912018677067875366600410916274,5885498326562545987255021498103464386021481717776924239343,119372087788361427698871753313867699990708422421096905862220593253227570467357392422266367]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 14342765848293627277277854931736814292717418946095715505483710651160021517206098876008318909075370830482101803563065713205874732730815105173259914239642210512202837921923584682035774841584190951074588438913845309152435495406299267852461585234854809753691897154129404450154154909211251678044614451658694895148291131900216463303412541365021605027463213591115176564793040230867883601660848752843546850800084505971731124709718326173471063075018056540417950887478027347568865997681756864845962447733445858052185986664160542126349515846230664751154972479888834187082562109394243287430287574543415611897511166051890451595887278925816065819790810605632198599425720543195489596350024723331906568417478388052941617657409983690012542951195286087908792288515552792219348334308800608417615782197659439426139418637458553069558365948316536445811584914349628623126940186621812086130114482543274243846838037325241368279675725874675453145029831129670291129753497026384255284958404126885401377242797582823311602049973694987773920466855353043060719584922268615500266614599040760991166327960641322462463470954280096902934279623261760026689528458174042180538560731899112320899885231033685467133830004199821045347027211766504460067512399102135169345394030311566769007151762747432511566264585403621611746639887093066409295359453516637152745984543522586066142751744792563010240888703387120021881758580474563549118208565829609658514153298754645557676588060312462391775594658833346648018411527862604806741673798958224864134543660988110836089430157028917713402980785917866813761713108457610541551165300379107181569718243605718510443147192209604504457698355931065848173948722696637694344645940379792947284308867971579082915260377258051703274392611407796065634501514155622393885528558992047070278347248949839924400169369036632528514426346652321942300185562850888455874446327868387184206269367785655825720874171197938961828492545282329658127739510810742965765090235807444105833788970948742046679096583065196201015860657441080575114390147919528461650947054118352184371616043224715642102198912947446907171275892512264433101835552021839574967572976538139329289581788151547702367213562374693836054019277697957865202550870571422768822392067172606065439827278489374015699664778750633265191209470336144718365383039696046226577205990885198399022699562633484687751274988044191940712513796004663642574849621207817093833617412772258064046097601521732233013205183508375286728010016457809159092606042342202275671403223168591767070091453423827168706745677447802178847199312568179594292446557998140474556437235067459893515959161405361073436789788311163715849789133656775014938571292794053363774949495206732710945162442501371955521975578652173545739159007055030828848734824356314059283722470684040922060963683349901450041802493844)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2545494891157263232034050434703,1306837165287041939339309455907431943202745,1252378029685736043568504028744216085751779,1252362736748875083168375806432348043700197,724429834343579591611182239664996079884564482527160297,26837238858280986896251359002464223401848471371547556096504786015341471743]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 11949130785563700253168016010218070765281564881835047495322499321291293931284102409814529353374916264571031021602540255034966543405858313144894673492577840748874343777910463270886792727828638220538384733762250168277371890635621346379803162914082125767564542370124184879102532585920014257915447261594129671511416662083692455478958274098923427789183802446313586460075582972000969715250034085344114520405453257625928384002673086948681506312720949976641989624130474046925741570989361567952306229192199604981308033238459412246095895364416894009100036990771557716445771309010099410094022279972705342529236601257511510822925716475155841180169946209144788739523444871598416011330437198718911830904738905869193318776234923979170917563189277574294042282228869796258855718497035544597269026703029984336889265513454768614503154883951267522543598931555958848568216730311383942593561747142671787532292932967537866621211795653145994024053245487830475191480841020972802459729830018593150780719880774197021541198922436431488471245156644962092355642076365779511517458717212355246484378248801613565646380836630146683787928029383717508273829379694052532977700476225439583963006135019065444138767081899324060780635535378456189718435735245728169366658106740076294154937883487003966812352105163711749315296898624568307263099598545748080038168042181606202539677065180894892986143651762677097455521419437278710098440303829861129206134635688541601248641758568639737644363556793637359702250679101433304478249537129993089681236101889349684887024683694432818415706969370794406141498195476840356921806269800080155709875298153361210280197666474390495567321845954319298089365598458319171311896165801114042696966935704059040800494386105779686316211115633503145160915994599511017505797997894213279658303733492636405972485675933402163254862585481591106698481054608292852964813966251641990787446379623688116200510753636520653658370675978474880499856078140694007603923465186764580956947011353100226142772201062222295817816162796949225602163583175244167350993548710873931686512287180338357815870311035346918584008793297230263525533031037163426317102494859922454774578700773692866093736411602693297511739975892032852564365297759443956051545285225176923535722708600776307631421874996533456060565540585967388029693683039356265967881134801253711405521994417154606943502103313888864230016489977559913052245920668606490429737264998020962912631385884951792808799015305770749917880146167017331702196286156493018502146220882660718322792541255178927830632394952033332955946237217779399956785282568328426497224799162731861923049208771146994278209447111895322780101758492327438617165444594474784435966629016379766031841319265913338955981696341349902025664093134634481283325505978132806655384608691343792442436)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [15091122974314567025557509771585859]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 324 s44 26624 (Replay.Compact.unpack 324 26624 245422670843659939228550887745485650075809095825542287114192364351581967825597051894701344850976984045649453852314838523932048880869880902150087542373775682836524772198647037495635491864675504530560007765994692272148747909228172928263056736294260062137804585450951760667360497623781506887733752259097143222341350514175255870955911178063884356680699116231243704337227255777976143120569390996896479125489566829950017077818006561115174285880564757788079798298793099913080052190807341834833813959023093616345446810233777945319552962575109826186778934731027487937133594655929252062070563436121861552160765223038761484517547425521426519957248761019404562084483449343713953680504325192576270210437812472498462130332563535725680024244143451341102351386431455849095162824231730133724682403474375167686511605564621339837406954052644891836224483088556226210865898408750725731420724531972895683156815827421268221913110158561842017209166169404611732558123093936487550512866194168587299177151552654182293553236396012554613195013944224109590660086746563089700678712722541860310954837425791606810930052637248465655304655809138225943108452183524260898699550882215593977847109743510869017207545133047289053203892774864337366825224519191602029573081195481155235779499749234710668866685553303082214639642202273078616004869061613310547299348077667089895366395714566507034621779389206496506497581226146107780703326669440165510064260885252225046953914910098528544069065910207927660139157204779136784956706899225482234572650635409931232758423820774242780220545384735444115342685133871964538309917301199379437522886476376227719940956720827589892147507798615219047795959387351041796781135970966500985336579238747981481589490345668735765339418875790841139293412718491855494247262799704610044531670912932)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112346.Roots f) : Sat f 98079714615416886934934214808222188664823225516904415296 := by
  have h := step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))) 26947
  rw [show get s45 26947 = 98079714615416886934934214808222188664823225516904415296 by decide +kernel] at h
  exact h
end Packed112346
open Q7.Orbit112346
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed112346.last (assign z) (Cert112346.linkRoots (h.model cut))
  have bit0 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 51 = false := by
    have eq : assign z 51 = true ↔ Seen z 50 0 := cell (x:=50) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 19 = true := by
    have eq : assign z 19 = true ↔ Seen z 18 0 := cell (x:=18) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 17 = false := by
    have eq : assign z 17 = true ↔ Seen z 16 0 := cell (x:=16) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 3 = false := by
    have eq : assign z 3 = true ↔ Seen z 2 0 := cell (x:=2) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (98079714615416886934934214808222188664823225516904415296 : Nat).testBit i → i=6 ∨ i=34 ∨ i=39 ∨ i=46 ∨ i=54 ∨ i=58 ∨ i=102 ∨ i=186 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (98079714615416886934934214808222188664823225516904415296 : Nat) < 2^k := lt_of_lt_of_le (show (98079714615416886934934214808222188664823225516904415296 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (98079714615416886934934214808222188664823225516904415296 : Nat).testBit i.val → i.val=6 ∨ i.val=34 ∨ i.val=39 ∨ i.val=46 ∨ i.val=54 ∨ i.val=58 ∨ i.val=102 ∨ i.val=186 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
