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
def a0 : List Nat := [2952957952,5100441601,17985343490,5100638211,17985540100,17985802245,2555188035206958122131335024646,36243148807,37316890632,39464374281,52349276170,37316956171,39464439820,43759407117,39464570894,52349472783,52349734928,234555518615963271040208913,81367350284306,151736094461971,151742536912916,362875617185813,362876690927638,433245435105303,362878838411288,433251877556249,367273663762458,332090902286363,367275274375196,437644018552861,367277421858846,437646166036511,437650461003808,32988838858785,94561490014242,94562026885155,314498179502116,376070830657573,340886995439654,376071367528487,376074588753960,446447627898921,2773092081736095757299475550250,43223060523,40538247212,43222994989,40001376302,43222601775,49665839152,58255773745,49665052722,58254987315,261155133526670056934871092,72576089886773,72576089493558,213314114719799,354085430530104,424454711644217,354084893265978,424454711578683,494823455756348,424454711185469,494832045822014,499222576205887,499223113076800,499224186818625,406868431900738,406868431507523,547606457192516,424461154816069,406867894636614,547606457126983,424461154422856,547608604741705,547606456733770,217721826545739,499231167189068,499231704059981,499234925285454,195735889154127,213329148940368,477245767061585,547615048175698,494838489976915,477245229797460,547615048110165,547617195724886,547615047716951,3426765531565534634112317198424,67384545369,59329319002,302264220284761723038928987,213330223075420,204531980734557,274902873968734,494839563456607,494839561883744,486041322950753,556412214874210,486041321377891,556412214612068,486039173894245,556412213039206,213330759749735,208930564182120,494840100393065,560811335454826,490439906398315,560810798321772,490439904825453,560810798059630,490437757341807,28725907568,30873391217,27114180722,30873587827,28724793460,3505984024444309669313946652789,62016098422,63089840247,65237323896,61478113401,61477064826,63089905787,65237389436,62014984317,62013935742,65237520511,63088726144,63087677569,292594584795459331124433026,239721723891843,257313909936260,230924556079237,230924555030662,257314983678087,239720649101448,239720648052873,257312835145866,257312834097291,222119872073868,521231064535181,538823250579598,512433896722575,512433895674000,538824324321425,521229989744786,521229988696211,538822175789204,538822174740629,503629212717206,525629111111831,543221297156248,512434433659033,512434432610458,543222907768987,525628573192348,525628572143773,543220759236766,543220758188191,508027796164768,244120844341409,239722258862242,270509660278947,244120306421924,244120305373349,525630184984742,552018464051367,521231599505576,525629646016681,552017925083306,516824963059883,261715178131628,257316592652461,270511808024750,261714640212143,261714639163568,543224518774961,552020611797170,538825934344371,538825933295796,552021148668085,543223980855478,543223979806903,534419296850104,560818852565177,556420268921018,556420267086011,560818315432124,560818313597117,552020073091262,552017925607615,3605031317730906067123415716033,34979242522277552033990,32469656621936588230856,215354408777781021729365785292040474833,2505883234541126942918446223571,34978215626779613565142,23691013249843507026472080642216152,29207769246965556232466556389691609,25638193851706012204881109738459402,2377131425383591417018923258144,104431194401,25638193851706012204881109738426659,1155445301471996281133845699642453113812280022139081007,362874539479344,51629088932211913312205429713641827167719975655234788680471006,100672967136,309522645737439282723754465,37782409059734381924835,18499340400146930690436150448132581,15543226265879190541272262988138560450783208399832555210349758629495045186062305661439]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1713484911559096669727217208040167032655779004852802901400781388886730702074961511744026612543316424667851147929064846644417746504240393372567873008866559379756472578939418734697482165499290301926444716030335091421067414764178558461727365834109027349250502297884992591916741200557830062540993331361952199908510751221356023068870427071329529509288141205154117189629092042226651891205617279874290176598099955528052287125292039538978972798562670045215309205175600698547201196768314993472237650197182498413804202713248900201099779175804818755151129265222362287375649493979830760604888951827945475838544494518379683295531710182872529900934711556222602872415021563281660551437415290322665627626616056933497166096173977065668926919736932677329291343099288320760089120087043514650366011386714796044299491348709846841492863595490853573444404824708646559688038160291025068538178184047750893770873461065964420012820799818958231942384993736527834862221522132894936404426282162636092200624635285967255348458414313543109531296307792367949152485216235685374077038945754749019562933725350861457669191816993235285840332177596894463071882024104212480251912401639740740855052017347426622809898194693545736953439378373526441777281475208516538794903766208496477041296739495597052589800494679030280501697035598241204296213349352237850113169203768412907691974103339940885317264672053452580865649571298848748993306987560002463751514338189007333696790082452883309767404037113215321704641496584825889625054745638591825058753487732602737562932252646294263428598544409079520370420427176809464410003121461719357375711965666301831750883386060768595203515885374521446597698543488492033700553792563679316500674188283760170004125439053318786312921135649982149658843671345388354694758699601951347921255600736196037997010941322536471078858280314081924014165633724875410413552489419994465392703251924514047386750454555801895979690851188376851523279820473119872993136467842175504584070185548227036614058338261494785577527868632542062395209701319798868424547879351657493656025347842650408758383219103033481546080755921511090906694399715474185953013953292934771254446276601251804647839067468622403341577732544646992014232296282820861244835498080748028312481495988839081489107908245933718109266086929907957023774172651744064805538704491951757498134614396962513070750140693672804127309788872349475089186527905807610497458250187311505394449412123606125677195736587317885673941001410272427008847306607508506381464405126900180578151121864647963907748152712663959441767393561130097563183110644359743667715172970407363611052291828452332702103999667666324830267397043705085628568661804491449579665577722745502536811589077249019342340812502432642518795612785530947602729025019345838886898359567061317656596951488355565629282002665650452234053378896578721021573776801626725525124413590102921628067014895484490182587451860693791303532029339669783321575167088887630792140316396576343006221982400323413846907777205175725121995241450282991252148300610624689789197334594091275081457270719293251109396147127445831747888068154366509857738064887882599728721230542446017953707157512651823211329222210664586003496425361056363756203902838657202570039328208615810240681006137879146821458655707310848545389614430033621984706210069634315021448269599393258639030071192542327499874283743544232248835231447488732052112274242101158209024413251783453482085734849827554281712979829401783754765826226052395823931446567438338107437028851119765704862443767578976210664330009899932430312921775283216174846484336998700727230212937011193156007650038207206418732468695564072602933036843010)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2954469118701703685,2515784337298990780204526703111,18986593602028098464058569273709065,19230042003676093614494286234063370,20690335836329419942541871287603725,168167545173402494573325754582850146833,416360866857296053968690037775725582300033600918403323082790081149,2936454720192221823,4197796909267751564,216683068509422795756713332116247745166,4030856089858864362083179500176,2961275895916295804570336170641,3713943436259563704818189144877,106578547502,2495977296375276779626302706480,275660325044810118420927282,103895569203,2495977291504255218555460981560,48213855030926764984471919618822743086259629390637311524541324,2050271725121960331562876933005,555392668548844379681158570544962558170010,4197796909268079535,754362849734598413204392747265100601022626597706077157,36077999771643340154217064019282018022207254282610392547831091553291528171051445346156018344580432047152189084671]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9970949199121775497097733896695025324868952193182827270077387102345457158160976747199963026273785097548551084990710251245460088916819530395427623069960938984138613766851189117925862579290135453669369957400037171963675007011424822975391132315917194834468003988437801166930806440176474182732298013650586237726902517157814415398568307984431599759440421279131347488951846854198760441420024908836279513678691815344016103578288315160352202029308588237961564820485412062546275115895391387360108262767591875121820535333268749255070356588063439405507356022800903743227036535582236217090055476365704356063138418688136385980376136933611000281158765119256249957873901636351818875380558106734081149959336007677974311740648803104176134906438374448987136931875047286425059453153167560230016691996521645595118483575550483761948663568741347725838114789705864326991335695512818778623927053355455566024435359200771559599255533573742703579810200854882030271420822465951164400819565896584735018232557194515703900485257078181514463026019413082942082486838852963271756982905430795081554782152665798492623642284216715382368864969201724791787896949678856239862495396847613273252838255017613373649150398314466911721111256546777437481422986430423993179921908676097691649964154648427839047140811321667649025306560455219368133545682261456605232464733653521881462546458751563771897717604014828767325969977937880649193376339767436974544157847590719064745792397359727773755802543655861021846733069670843605589259054396851792318776473134374437063877237905124660100927769101275775103393927027977701638882788837001849700629569476700849133147210568602727513514203526613242404027138285209916186762072225128850800386708462584677116970632746306162229921684194971332753473056694859217207310481788244882235200521416712326497749160066957539849104907524562511839187180838599338721834196700780463513873471692336340154251188290456934363695689788436946963551918209841226289063874219432384674869855257592370416472185394501119577015822883242805405871088024932847329226683134244651341712444428140792737477127588333306644280928981857662301486585676222580177723675886785631914873122678192629161376999189977616031013453794283013903999174799251174615295098650838782812021724365366532807911399392815038105419473308471457744621612431052836488324239513050435567509708918811275263082795844389235539927517670212519974886458649951600666369484422002036607850037226546910316356086528314394158491915967554817733223538578434584907345576550136239802739840983979637505167123868657116011564112905622321004759702276472877016318684768403928081052669271704808557212475687022679792687939569138853042722185150230350403969322547467354279300762272075317558161905613489936039695001957159521312307292687612840253592830437431535483173253146422189771609417811750961186842256018970906420)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4630230444090430555,97988940893,702417250936701974988209596621947532743777,21905804642929782867002326725629026,4341982441927709823,18986643119629669879007848181240961,26449272380167453095670386950083714,4341982469310223556,278078619405901543846155467,324003336069792754383099101,13649515268062260533480373146243274971749455070,103894914271,941976033597792944112713909174421300778330,4341929665369576798,1399400619368435157759794894379635205805420,431012047918445,3386814684002162030,2961290400074327827368266241393,104970098034,518998212318579,68330509705208169216815508977563667808798063662458,210377888009712567668020603,104431457667,2446452440215818051571854415236,164179049780717615610435833649245885849,2307795899161452429661767341469,109800101278,2954469118701704607,6057137827139436271072824643336494698363369191503010436533,118874096411175717720292444821717676817658948914312294068356946177452277800101524722095615]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 121888702792886662833429525011726797902295349704043080449147136557825765781245204726454063908308724825843712026116032070613253391881291579176613360690300610260051281288490917961214289101628573269351560507810820684528042549033557013111685108395634026075530529095045895748386942147660266488062060344497028640214787031079334014254716810597348296437780507124545206429816686396248919403051069766633418171868603293683488947406012883802794161538785710166585074086606945354677347016395698489950034440079419282981167939723730642576712208481887918971477074612843424961982648834259431441526048035418555674537576635511897529876295338236487456065837671131102446951956197164840891346127038225131962065830342359249339598577487792581038133199683314645246462503192136321269769949734790332100453765257397429626818658518999339792911343370051556636692378500323327826216581649625921946666939661130834381177239923563676733595861964804767083780650421775696412934593867260666946511630334443385862434119147054665627808384115883334536217510799497476619861543159470150018217347013716182169507579397190890269164094988944136588779997259642199481421763100015699871128651170581104001199333277567886625648618369794604840882008974155803302431813914518976681777261046696189253362129480615803647718048489975086483326499291554710660905952207135752481281172896643859886004057981815975902150503618951863108663949858512453453376343228560711988609762476921694240969051064643616278427745213994991370097822129120790190564548522931255693324605885116428449263673949130604935703046666209371147155919515425988345404038175272299953057726995696356090549728910904197937578909029547346532549082407060361122867108633542637819289287169574735676513317852476129630309164458519988041187188314385724589919988132315336741326642879826857267552687308470324398298085950690533921445979062248248884056200983987282892309963355322573372693479753341414119035200076361862589423283715045980806091730633790708459832250164873266707108793441925100222014039333744582864373300379380986613359064666564552062446539035180373384753581530016266019601567868481941338692668932795285200949717382943513138297567057970567158332218874226279418581730657865184133002037158849142523420157505444787105710462584690043148599622487557662496960847938747243679604790249567888230602079543245617019293225188243767764612210374874515888199647919182872845239173628288324342345846147065262069238713523113699014128331888635813939356179664816645858103211222475804725166654608042437942342775853667575139386887556374262385816234088181953498339618237526300879811168880523930815548275573530128509487886269982352788792707621598928404892219419997601945719619078104816215974197760706703673662012986496582423543249320102278059949178850704102523390316578036139482180477749587454781672323993533725867786591322654647736548682819406382506292074983596773345860184)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4611965324179248664,243268277779151964737862000715972941339,103894128156,523413172360734,3152887014432806432,2258205755546849496736717968931,20203726428559087874606951697946148,275660472618762708097340965,286549069136639392548820518,2446462105866126093489504065103,82419357265,2921676318817195658571494266450,620742832597630669082541921041031287215699,11017891217038690042460744347674044090185619039,3441134982770562657,8341061335457955540491905762516817048030615458,158861732089903101687927846160299005859,5591109507773089175763848456043447828619034951169268193196,288958951782433206418216877,4634826294825184804537698750084673753674884184592185759690,10661046711171176996680558854362302354944071652,159526589536193583055968880534798735335,5591109507773490589177422007259995471547942621676375840754,721437042447212282987815424328727064366630944433706998,3188933410080266232,5754245682463136603114164699635729674428159995,9563933564592112480746562933437485100072841461431829600255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 99113729602073551478353242305809899042632476650981436689403119526413622686358265121668074532004130443702821409006715699592774365755041941417388911580441518800338875779158510385540716508264011671134050686931270742420623083584898254714504567485005891363906352979282338754541826264895635259100775960200028217327618307615836808982491586785501278628890869023341529568893575251994692501775531562323762801975970045542769536129278777193463317866582333708400763447343435174311964448994703032659159055571102367003893631965557267241566768268948966315029750601591305012297327225108225234599442241189651046386947918943426518174017185840599821319676221979421631081481610540562675260961983204934017473752688889578659561668340485731925451035232174495351838007958866884270797365508241500121388777899523438771224207069627247054712497826743589314868004140588227831320778348727602552488943635526876297537277419755573551591973947101332438066305017778818392496267621114442949873803832721140347635223709943502617422343946760579813108900440527187710275211295779188156000321876497090751700173910426024724475567504348168595895180087459351733421506262579773956504202685373438230083272561981296288831894852441075741930471273226066152298968353666558801181372648202830961291692984454832383544834416566755915320010866885206808241874268784956306656105358211065820443790773729400392402981380000380936426692377144117132292270577874815542196063753986407410089833269123181629608295986874890820563537299930873035909914820171483491142592310474123483722359144139868556547493195678514475939167178533917363677631827836867708479300407512996743604509331375532886157875474201745242804155966305319203273933638011821555439388615060396771601461565780502618033258145067264658091404102637872125790163525506223860911635974350109409248205465373130172905145162658450480487034163553725949159522494773552503796543310498650714099592119094012352215356792820963721191758575653464968063815677569646610684255740859722963089271793466958490789625837797291365460540449164562886699181093341284662249516485998854199784564192087827753161620019245558314494665527759936149683908089764059230416056257930798385603891689914737942549598567931015861186060163586510440024982854808409425400753926718126231465480080192449802364856876915391743296815978488136392169639376797278327872129107679634488415640823284511286416743534852231911406081800992535298947207857266686751349371234139225599363568867460467660573803590163103801134573687692204108194499632774844959504859865170570566792357413890435755825463680957406883309501437132945526176462519237493743778903771377077340967728856201120673524747470208362310093501525641360032104779379809112476762370183964382298928349109656210223724235236001760214453378358248118380602385530827759771244229672201040174533989411855357)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30343762473525658146405572968912929,3822882163258920475900126632031,5591103513423989695258802137840794766054782374944165795942,307873188059239,1589916869050502248337293078811706095900781,164179049780723668208905763373005936756,18986593605655171070807636150655103,26449361537237723854957392355858628,2901869278188629574173108279732,686077047533317823491976122768001629100473,682507752969410427480957504021120313084508540596591088,4377632992451009012,700468147705971982598375873499478643494021618702817790,3822896667416952498698056702463]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 27680320856529054548382190191221537990077138970684059035374927350706056353275275822321460543239430988330200603804711103280489218544174456924930689827058513907930141984723539355966727252848223055748782961179902097102066874455123126237363026042947490726770970368750834433960353101765010604437293131394810971158672650317651812316474580384358132686801626039492486779740553648477739984140411554094183619514588270142169432084476616728398128547164171913027848206534582511349001184931010490717594762988673168239289418164984388861452473817519325517789470042592243403808473467918890380168672420079127984999547797483536544239867444510769330759552819649355662418190053914444787956034401848137229577106516837540963987924763415659228480936243599087800382536325199285064778503129244285767904682863538483280222995210772553634120263902717890496184333425675810304460804456325308289414059315479529173327165360421735523732838267167994552327587437725054615632668356272463640969155128842622386683080206079517585937941201098977532325522043089182983255102364797535849620210216015165547391670814227049116351025266645278530970100111408206138241098104033827365185566723325467662200579054459479402469744635905490227871333841568515551294962828992559560815034608807375053415061163353894389460671742774123341673159567976471007009886967935273325131607625333701914947571808766013846064713273653835313652523922229568772885636180938552388890368264995713897483843981312013821622205017223361336639906959979373797380598828876856864232855449815440678592490011292113455915099654596490282362510294161186384989634908919234511311987220325784690655517393534223871760675471358455794076987539478491566436036695840506955102173794734747858545034502470631735276850638991659635562339182898447483768039698407233359587164017403834433244208493624930982210302778262192147535721589762037944666846189772021497680719068680998530673436694658634669433855114643324558266041644973686006665320711698954126602105157765400589896996634610214049801867257893956350013901956461647450640880229895484591023251125940286114155523284062929281317228600015140460885613274300995072903003112085849776420694042846579185610958780539192799846360952143854369846956188917809645779158765034621176055173312997256906027982690948896922999197880680040715858642283854805230748233245857935094470046948754244878610027930297453528485783207797317883304943053439142328644325893570692468288858630571900004986650123407153796689749329666731573429618283002843180263894240654072901799118867659972406437608503696070120924856083193417953469619316471945971118302273546598528437273387488728949361128264736325093096367601556405692103597561653649877156900436757710735854052174762894420719248249320502602124329543150857138877025161160466755277488097884233314868300)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2377131425383591417020265437756,160533261359803,371671710276284,371673857825469,442042602003134,442049044454079,116553870318272,186922614495937,345286652828354,398065358510787,468434102688452,468440545139397,68175895567046,402461794343623,472830538521288,402463941958345,68176969308874,411259498240715,411260035111628,411258961107661,44297198286,44834069199,45907811024,48055294674,18524248787,19061119701,52888181462,53425052375,56646277848,455252849826521,516825500981978,186939257494235,472847183616732,534419834772189,468448598137566,472846644648671,19472866352979562490955593259588410,2522255496943147923,305893063508708294593485755,18986613409068727030142968196570045,1018195963801019963438510528216817677310970,526858924987696790638551843675208324458447149805771775]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 72193115463784519482490388698726730444958437911992440114886596972593006048077789624862622190581830686429099616782717716215018837101801717847017585750497598762308888267733060835611917410504023157245586688395171143672513143677612553561655184902367290955535138292832199048019400293374114988379105530996068445567498108415293445393891988654082518746413607722114966885041702632376192643569460231008447310075938233751901159276799373059690033005336830369321067661136117034046445408019748034430049284348099562278058008366156776640609635250205140734930646936518766088195640108924673467019800413590256280289528218270122214527100300325991159842115481490495634945179676745057468137686003582462753257834391381736688816967769189265801655087588008836967569081517403470359829727610615573085172778545649676734957858350450473212290197594611155677265420547604585299279002966383828244668597560575255184229477830725057521362683399036362454520722763241127278780147832671040218420065354644155977431164293079011072518963307548846344203413281333966102000574387266309969762462145487166889814192182050475881655822865965645552283555640622443793963551316539678347011344491053290011084888006336494991575645845244518147561939872444542690358122352261608303208745802363757256260954688364200070847224005407883773973460535459531529304348830412627409680140742676926007209756478431077445162625099245802681824767510043684373414168314443584878569179397369135853258040085156181366646364548609721334704572456261408164559273064537263900211227473028298142056843248340590250362274915488773537130094945977570498613085936000026820135474167937377382505786694976517087924640227786789294082877282292728229704129501814737759911657976881276105172747481380310287045607613111788061077684307371831853700580153849198618656098592980664437471550428845354441232812186297975941998375431221277347970910354379972844003130397784883510194246289332794579660057562271676310793525689062075804779250767174571399383231006300784812583047497361612769456001766837665469298184883168683247302506056812376991734311420121512819677843083091059651991210704763781942546960831180702842488213684954396822974193556461542237611286866547043231804889400378847731217979560176833444062791339054525400651085378161833895881735274639891803385839962723007745064271076856510152237423077926318021143502850032720425604066731876196751396069583176714100663253604175170375821284384846725121121870022875463371577128524684160661351369657461667578916725680504304764346795468249374493284695542329740713924635281578332283451065935232116119109141264655156952606123587428937934624763007944142391501742448984566501030252795218999727055166959082894241307386805118309535897586038031658305783747458224603987011825737706853114755183093343805595804580443532839995174164681225965028940944178610494795394173748887456834123174018209718286132123025782499683661773382008442613154976321389903765945352845923404)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [390030784139645806653872955007966564504466849331533620792388688914,24664519331559785291903621229091859,1377622547885049385700480078019728019463197,3567081821917322270,3386805885761657887,1040027210976441084346375695468097301814306,5836311787467787538994927197027646684627992480383559441450,4341991256812428331,874069693124537313098449060362300756361590390286130284,18661857202358074780626250164051054,81882422385,47611155184595297406907649101412197893318637250669297682029690,34240327906622092483708,2347414811251364117980808158333,1263250449266675570101998883032986697604223,275660472510603720010112162,390031186879512860152372720082621308627919784516838091170875907263,2347409980418512540864501390528,2347409978203678070578088221893,390030985006910305337749340870792918210671949993242113021986413799,103895178472,555407290543625369102217239186142711127275,118377319891324494619650048146093733490927698724685627626197421312429120885805087136619868,378503614676690256725787584484234928894325270246520365605617606113,47812218728289988493229239504018027868364984130671886754586097,391667651306908387666415550436166207279272441844874997782291848703]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 65422945967571734392268943650245365269586404124880026402859781794945803147712303358229723623786260527610085334014350388163041241351475526390219291630547496128572100903239795691918451406007114448653613674211848446525676005559661273406515761494596965298348711877845672940790601440484475254516082460323877515682067896603603826000018819248914716003402078456018623011371851083708547224067518042916888503657445181791373550595954935828788680710704409886176729043047767330135610184077463621585275737263888063429148225123611750155427607510525263885566908586536744392251152799292351334447763473786031238880254573533129933627890178851824144755427362034573965633467287642727425035774607697336898880500655105862408222134960822000240470483356147304676578699206927954810315249515544811756948509345135041213218302078238630735137615279563084684096169438116735403660001002624916357538255511892145763390093473168960530662283065615491682211616984076092844669725062127474757386540492516257034826008511656785351666353064262028593793604613968012583916736849322289241005919234997534104237601749514928751202259331699895092971790975651703256066016876553160701144467917154396719683027442752457599399599947093080540030350740193604486054761786461121679963918784539181182310125976174890797878040824172813100016294050875607407635468857793425885833656662086640830475024268538705113958408723956533733402920654487549159209105147615536065055727774460675858832447644816804641911860716494441491695371669265750126099254396704766717378648023542957017117902673571786311447474792965177799187459025655478254179206353961234245551467765981660926757454614107720596485811248896592119489907618473476411479537211300524011237443454639059809463548905968043526063055406168216705978758849109173325445545401841492468150936069829977540132096889783758963807052879877820484417581636121342158161401723067560992093060993043916143308085555375050638381725950420705456882367552223995557233349997018702712016789808409801734347597078121263887652105628638610978946468401753678918544067655028940563931440867099564333369306023260383839027649348867813433483823705156696939779474383180484339689109051284188006800078764775066255723551789765081529137686647576056211787691313257991914011007277792819561554437399946684579526051660869127174036034670303697543698848047730176804375420612159770321120007725601634610917278603277926651781824508165338343347415357075777548819639301081961031864254017004077961066639648610381079796822222341190281144791752669491257118719013513970198799409990826513333964797434339337261978791801866052471744744418567483065633913340047264760698037757674632465755724453105485572348719616902284128217783910475937312366237542809351172856324365584963850133469862525468204067985386680688943008077539987500231122172386083732)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [712439307037170651854852529842856317169090403577831071,638493333286564456746528647792721202911179792746237921586715958952,104431066793,81882488490,3020697013079051043766211387051,4995922297863492851177140531168956361186942636,35125969793730645171897,769327530196200201637921216201301134534966459186454211,3747425926718463684,36158879098365156957896,3369086192340311927,3369068570357604216,609853796125914654684709537496210761523083,38370231545212155793169519449297939357591839712304741868576655,2521043011228006015813603538800428929189050600376097550009240582823933,2545491270726403160798047641599]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10757308396823713641111243936864886941822574494036474850179769897020785736239556698128268956674353866967560271298953098222097003285723514954688429830773013975471156548913043822644158129180615927924993869249574265364381350703696165271500980377362497018015904756532786622892950080657621136733780847184113680418832086521525449403981007865280721265872390047045937682535220996371594181226758556480593493016018558550491224577270974354581139122584843217688420785164184758669536246264251842129978236366558484401868650957189212245683287335097332030058582568348389453476558080743219711075643022833352801586922535696976744808580697164664807148889144936490815170790234572165457987537521467433998579356566610487941552651508396642878627135156576233056496371999438208294629094937874714237449730627396622510018290163800493480241054314604106102917072543596467179691684587586787077175470829016290343511806865171941259128765154102597708111026289111336202445833880210032822451866986437355369753170084712175408292955545960921783326571145348504602584433921615645962414242959308310615386195425873315211369681542256867518892946998507951055681065733047404066647676070766516408122910662980916853945895502940260877754154759715774695137403683389202838532540327589704674769309958400160478509980074898238830798143734037935591423296314826189040412360003199795717990097765415282720583525165283455743088778246880289757012208286598422725512751402773145315096376759075723109739578711826019128480955106998699372705278579392678457278800986035452911782567731694434015466671300774578805420309404930824892081711314840609928505338055354988942066551642107201384827316562440748094578299017531224529033388260961153330903863443396665743196402908246744488669149300480735124632710529970412747834229842411068833061732524051710568594899454069986469027098264729005138193814500449832797147754487824453228240924187832211956058265302362742097655091988889177560589190676507121130241441660760566681122676290921017107231949826867209319493382492952417927135236499656402387351697808534357689927748665375797812016553471109427327583921150676840064335195156686081318663073076138943533935445282570655412251510974223155699646235927444936635085536782932225628299863296286085113286270936809890024443404347238745822921719689039051949256816020005823954263209366630769135967505672627313778373279139175021524280202381020778812589430062994361855175163161312340779111371069621042845901889404636018955360424440601893340714697702892492150490405384578557249650946903440191071619122537041238915129937252988033931096780077108318291677387401675489329672737205581129870560389519599640294912902389131303779081398784363726457953235632669221615795075306665724888008994605981177562011473055218213202865525907252778723740376890205222488140608)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [523318060505933771131091998320280272765385869661835157433256189961,1600812545495581961326469830909352244092938,4269863284366647307,19230042003675797926036190818508814,37566370027626206045616685442988139961995351567587005685768220,286549069713170507958984734,1290506273539333108982097091407872425861159,4011020030287252114238089666601,290177471097986838151274539,5885498327658716822189437816695729707667871666292138385551,874087965463531594430875026845669702261111633050017936,2377131425382582443562396590230,391726944347363722351878302,28721050838808727660146453088641183,1927470994779311340275428251545154635243695,9563490619620545570668842808583138072739115593808055705785,2377133834822506478569727107259,2377133834822434414351771607232,4594197220839596226,394958660274332441640565603075318767707788296420312771881741787353,214005255602195453924483291,388377847542948674396213505263222651040747925259355883414969590032,296214720381463022604001554,8609116784807812144480406570824369665062641953,290176585582213712229703971,29694547082289489932958753247174949,95304261927,2921676325901610179561560023336,10393405023911848677886103648689919009726079279,26450569896090166683227839615148338,33945594343604110991668,3235577048824232335629063152645109214555863717294519568221184022749512,4486097635643105610,36750111824589304537420,299847549129005195842920782,3614905818512189450881324949841,3822882159716677169009312080210,2522255505534132563,1778780003002119371379305017521371869596584475494166051632836573054064156087624034,104433033579,8010912958694434557145585771100963804108884221407543611818284906557094157881062999242361809346932,29207858387111308275096892048908661,29370189180813875519870,104970297727,98525618560,609859782276839714680681712355828711104898,62486733557117357913848116957073364528207059460506,13649330231562212350559958977737474748810076575,536609459642785,10214759539431396770182913285672811846228320727,23799398595595391075520402733366394309266697719337854050235975054092174611346122613232,7677132397724778453918178570906729791016852273450626139719873197200304632930951821293472996991481,2258237184075844306140561383935]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5923657482233704133000356738632223274812388025563627035026216587583055450680812415144539250329028841507914106874678105992010092107599134931968189571184454502806842757581599154485168770147932624654003375456842454858250301137915561564648460032821017611384934230888316189454057344249140789456392595250907616599857971248173889357213924616118592497927349366519144482187301382114329100962189019258170118765078135008766847641147419628626604146448737277230367020534651001967955614512342801547479162212872571257889946749840093901633137506467136581623149567286689998786314309053237211300823314373683022250206355035176454820309848038003239650603125698045893459847233503153702265631490036464039941432785988120387289474475602926066117112563978600907772843738712141070204829378359854181652504282146409766869726482440036343912477793849023376004901552414814884811010517802260138218726970688933229394632649074573689351628564918142183228511640531176442658628620340347493064944174048849055898899753419682067314723649735838911935122356754871305761024853790638236268878927839766429338320578584679692229363952702144528990068189376369108691129206204118996812746600805669467005805236082365436899418284400580888392520536775822617127666512987674310307023846165831151577179757515632165752346821024795639071062995747282941851285358020229860339506934367102349290249576314106928556088052627035006260096530205183833836520042222355174439183231720617722622791422063651467286669251547975648164441703016414087015116626008748524441668585129646004996815270164139278198995565156892581819716131884509578121923707007100864900565300146662270687321373595684645578169717631331909396876107531531576083844558767303802753196191426932472169074604252902077198734226157072603257232147625993581956269481317068872208240191691068549260790907143320307462873174791202813277948945311336058467166347645188987397827772669150313262729577902205802548466201074137158566154033464984171783633932045547445639265143836069263601241275892122726431551226039753561299230342271668596192174584152155809602419307205183814647403455343131289460561456275349221786581984053211019115228421504223847291374013837547977589919016804350058138397138223231707042679768676099554692389833315252511452091349822084116783522536647371317058710843277449822845277829217869336517805401474052282483896058753787661960514313355069185884562236771464280056051687625979256436339094307039297097080829832616115195934425847036498187567440274541878491267943193553697204276133182899946760656391745275467956468114394865471146204885386835819257369148596572260650417350764900357126323334675396347966353679697411119369841241302418250743646057405893454366808728182425707732807043176006758787621797075906763523590335345362325923010464396075102025290235065576005521762912697844367457264791195582532574738139394256238100221602210843532290911359444836754700411991442099350461032632833708264682)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [104433426944,98527650305,4995971336412114569329162962753077525169316355,129351325571042014435243769446769897285364025991687,2258209381881208303632889717258,3188867432402395659,14361649575358347492673321542263310,1775065701197351368211702478340309507056146,3228681828276089337749663064596,10259399152088188513406534793015339731176792609,68333096940143549140536454178227523081328419611189,2387001090903975884670942454327,265995560162541912650818106,1018240498619072654964505258052578910315206,18499429549964236882128658642379463,76006426567371639189771177008006022410571168686869,246646253002008618307035926,246646253002008615887184663,1703612241624864673082005431065,288958951854499596549301018,2367194048947334371534910792475,124296935866569091457067380150017368866,9322827743446237017891182006090194917379875663,514870956067868577825007570218349883953177549671048033,29207947524839798992265565659472738,3711405942435423089,23690894407600916131512216166933363,304685909243114665285395324,96915858317,3822882158535977461900843885454,3852592719478826588498422866831,48414133862055917963191349752558699920735745460463951694472178,1263279694148663556990299114310389960156156,38771720859990827904323611843942462792574623607325670966895615]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 590152715997246537095621032681786507774244564915657137518310507840016671973182777474364470960039037196352332261761924141536921554143442875169029536478412412290137766123990782651429727212840367862416472785941085645195201237917022491215563948723857483803757330053535567139739294396940114200978369560102911078514042304181883877587859506868263829287355367149212736708478851731416970670706157265428361287967950704590332050689367417275746334009944889389555154049526247985005761601638666258846181234955197587177160357562487625156454313110162098237540788779692889405969497026639970844946476823959153084244178599453667659131018907612174602921861431265399028941970030507714686638562864263732240383560818805030035940490598733851499879322608043701105909872006932129033784256705028103064650452310149979017089710129419481867310758161267291315824758045811966609512545989490517142921182906430025009699195354699771153334517070742289830196463902081383139626465772724152977308029565363641155889876509012846649105130587158038275187066204833835302285709906351680890919729259360360628623890661000863473818941017614651983570156391580549882129884476696552943268758675679362867192662459524794089317660627409442646105213232153039520327925589703287202437373423141988425183010925143781146603480018023890954341326511009652112855127513731249631961444861844265127104359987923108248138503057958908785139783912565411926844834598521642270329066058186124128126453659404173400389376518769301531368624744182315723622328233639763568516533329268527317733415202376328888699597164673246587061173350519667006369730253766941607675796507390832981256893650523354909139829253435753519728850487909555603806801312307010076148851201744070468066583158807043657618379686562152105632002966694369675587163859846079217548265625113442388727610441677903562194931591125246361868383065241570889772973349574534228032331473603934069547763017101513303138401905509475124502805917006065191008813120798113809238033664027470172472221566769005996821487219265916277115121584159548074621548388164180358462175416521216722595897717286242980169233504769282877986775814844375319713795926405003156514663801467196045674641332742381311325015491241920349771075893160668821234720596559061562744833582824651163359137314925517699687682297423733712555102690467086959107931403805645678117963473314875093609655098862569750053975377715956666016983361815452056444371844934794438075557449513509881229984249871634521006010751155547116534691053335690201748966493950043919443678154829971104031541569443517767369770976784639294724333421084834291042604827296900888051402795522396055410221875354905131005731510351907270517659735836374949292879200547121361510685213164223837990407210583867664125065189684832445347583329714547001750963951006352800368789698864253635985096889062487580890918584217906554738286)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4732876081541849109414503398918757665109206950330235954176,609858453048824120306033383259144164877316,5125278753835912489741720781176519754380272757317531018350,34978161647371866678384,9087559495391336529457253513864310,249068089192000993985111159,3228787010726056543801810560121,73780429979631086464286838050330387580,4030868183987613501556514038913,521231595283586,4233491413948605573,3822882158535977461900843885702,156867971275415598112139304237968663728,1285062418415653518344566135401875246228682,3882303280421675715096001848523,284127085985065208052688081,296214720381463022604297426,296212211498161584084493524,34387775485710296327384,2891911354146176302836537763033,85871651811442336806211404657119702258850491213073,80271877395,577186688658095838698851144396364826486037,577186688658095838698851144396363752711446,23934293179215320271280145442088218,284122953355836382491551031,709463692335580981847473562515009643325766437873853808,2901859605011005062282725369202,709463691086537803568541471018639102289858586757768676,5762799892722137086046438774759074492678503848381897713140,9087559495390598587636711092790774,3902110321050241799494387836407,98525488632,3634715272564599660116177004025,9006429856976729847761464507639291,609855794268313991980452718312928284190207]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 661989318404222990660284737918929755778815881307433890549921281511598468834740787285099954191684532024931795226430420033862411841478306969377688983795156634272010081532488005551080983912178509320527963193454587409578545754240970178921079916418810100084289083558386364038091367590518047453294010169481299856393638738061150600896783630651583222292595965408758183757826664710973069623201622299978254556608320424881240711059108846447822337263244070995513665204438692589239460853947747920806092201504150499690695013244590896516321465921886564472148376342135423020346446905386775656368308708849393282833312792120980647215633040601555982314015014962446956243559350764466916017161466930747768705922002237933803395798737187111354128325893753602562772408847201576302636533795117578285821192540683020398910230903567331709476195602043030241825563795810730708759852397342761303541871401445461345328995889454980692760191774971960522487647152392932655790674815188487968793589479719350605591489739963698769775870188198802797614892946222473630915799759514945025877836265857768674929465964914698741921487250815061826260540326367679279767323589922510288539739727667746818896265024435138012952324766454966177819089695857869191050485887283440640656881609456984356330124282891752274825322291811438050007954994937246617043680498217225902297708531754336644355894033483185135419223072747423035857570825661171794831981292577182044950941130898559151134353922914565839315486106723544555630805095584506864021261802347039150735086592505066554767728931166419494393354989619208870874023000722622509372108188040164351223831820709562726560818160891724051614410484747577611229192924989989850117017705227412092833421621911484352688806087685786581709789902599918155654490878561059120736287166488972704922752025096233292997188730543631918051706879060929414908154153384799372022063411972532253315361294427322525464299852788251774236840184904576858379752427170892751690229362718113935505377224600082058341667365305071023525913313829624168134395579047845823097956904142590349359297353257917823497968494776740597119326698189015229880604719121083982353812656573647953166040281352415524166663449805622289149605462359618168839338528762245052835351528593155068199362720260656020029538265161542757355349692376459292721242930453856840667733968859509987678125394542465361829966952181945027233387422129115955901248047575769504105480349670523312274328694871687043095840250355228333119770486376510900040392516849158490921502531880021277475785696708698894822758595316259967609103269585915401759252088707133935848297017813628923669713236917346044821472721688042768497297600261808951469749943447761367073526165166387191128984309739284783145939025961252814370252051680413055753565911034987345661951564716790563307136018558265534966315263312827422411243505410212444122918708525499196540249105443327524315332784)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [86604454478293267023427559070287609351797884528221,142506891888439530480876008134854200268261737965159,109265200744,97988748905,609858453048824120306328603235111695361643,604413935178089104891357367402769452181101,2307795894438383308270211311215,34684076602698079053426,85872365103131223877845775461917699362900169402100,85872365054108629886834539297508861416960581379948,34683283949372452546434,85873614456647021441833150511056377248523894335473,3684404553114609767274931431410,278083342348915543128909811,288967216500309357935175668,284131955313006710340560888,16280823523094543976845888631198558099845752831]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 44945282286223885708275758300846521581454959980434680005393981745836488034684993864492354467326845688134602994890014044925401579339976172873026380705383210420274897692144996111953802669080942984016877386009060858948837321744495101109835119615202554712379541900377881182937916553261150944543794714137365762014114191983096049331451224910047274805610796745462433213198801208098602902008891839906221190408074849725935637399772228482126863008611528598214039496997462380770879883011842916103190404739652329444270702371945997380097914301877342682553766850126023878763655446134783017313212091377007245711555500962808894915333528071519316912823737312861842026359630422410820193209048379634667356024215558821971129228954338836606714673542282362661207451967797705979145591189761493855489206605196053942943867156117424953071928232349392168458744244235710478444611830632458328776817461137188387076096717151689976057813553243760243644967900157297891190745558085062539417402707800847838623292376310049757539824911544296523745079965322128352341027661432916720314987375407743457720883590182702210318574798692633005983602168853523210428028026235342133975162849978022057527999020876012904866314244182867472511038399624995804053596797425847954778420800465344806112019126888377207750441528738004549082347411679397113575090068861716141784283613101324909112202174470941729004359796505215581277573555563962416416128576063292628974820784118252812957006364491196289133573427154068739384256869413261262034593534185101533057003444466328254252855876551600797200123772273740515374424530461823584172696826005229012635848395520917186321417621624806597811917172076379662542110082653570411438735296370628271944288945677502253975180898100204779386021404047003987147664722088332314352262910987374393805883971917642244170523591176668239921259624081011717736940133447220451460813032921517951839576245781562671627293441121564969130881660320709979724453024306257551567193095224118261157749156576772771665836082658467844490948692921846187902297856370664798490298339166381448611031759365322234312750450167781684874132147979402199221926619771379753891236426410845818406437085176565058935964570600366454800148087213235923722091279830974025576072374540960715435497439527391588676035841930527499653022079978186591767595760518501279608666573052251855210985727972144461872004946236840305375154990661619441092125283014752711777054286969889793728024179457596667550479363315687225359571120331446608272904323594269654571470221804794559902955813892583414733613336519816795296730531043053524630045966296986303484031266673371157831739019583263289053133557092108116585611089783628435267302701832946631922569715264336270233760231147500443325471357208912253939780347046200122964617860175369753868212333300439016912021490825983825569099464375058230680980)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2951377206582420273278690502681,104967940198,4413925702325839994,3170782656559622267,10482466437269119859232731847840437183881357554,312272845383923,198074363088851517314668307090653653237,2367219437570534260204879685878,109264873788,24664519370245854277467123671804221,275660472618756102971074878,284122952707414792099572034,85872365070464115760970036655801401404761842067814,47208832237168955921849416925856731718895720895942178073946519,3822882158535977461900843887000,2901854769307654537375895464346,388386284727852675775233607585564620681701226514013661962319374760,35274408492440465418680,4341995669892901305,194086354949419292929154857685997464003,14450341609754178140664050215363357328225643748858953311739474984892025629871972755937,393322999634870777641783593562106667686216102810187552415017019903]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 125329985616900995122721703988832593893667028379798351498652783692740657385751744218932288732485699619900879573637727042098099437238297918182891171716762345650038224285339538156143588954409129344591438238547855506131118262690868829415956478144451252641950251019686170467100481736662216633270984315247665264449231961691876731321392295053700822702316859208393156718091095168160884017914539286099855496927282994270779559550477717474755131104665514786554004105791726495588788787820538255740644382639267142158151229443369270697084336023243641412769602597344879396828912278386093289097287134601689150361560797030602307537949892168750772767706212354949236427572982579210837121481431529359742323201931624625574866662092998492735708933118663721616784051816849278495855049828006910827888004096050639149577934543985800939529735499012476089508287216424472552984162782851223199231091923105411086490379884336802769737693007535170058606281426200331842234625909918720543455229293043928176286242030135003817044364448353129212095951638849265264500383187686874112256234926025386633798330265184836120335879141419931308242219809882707925787787077076112652112659519772760226205072302755741988820424910696114240423520618320307266340446262582534190237382488725644251830268052178861763798696483769130229021082894399512137716678676704876523617920392841673854760437298166017153426169501399690305736872814814578500801156053788521425891725448851201096542474853573950299900257064379223823734611259205898287927027637821436743973822474997243075807779698073267537832644204449672731962246134245658836908209287515554722692115476552460034280506615603570593906340140178589742807285600154611936821051809757316295356059550554480615777343333334691912078743189985914207990509171466000659793218534521350028463780002605286953183978109113607139944216799857657652073952846587518311067579871197525998988350875630574412949300906363676852632199168563453385073238805166695524317216503736742023632402995846727718772667319068429821234509066242949119894933401277320878645258880328950569658560557724547504500169450632917366211788877884468374323947041189115187357637403035941938282272458174078269176025931509885626324009746532118590812552896453557590371597961978215901638837233868175121624516727945076879950398872717570945097635774747987608826191921026751262810665113059870598399843891649821407315282224189663141164270159398702767651502918998956212292021948581755266076122749620103358832020794563292214158925602337241570318643259883059195681174689609812394827137657635405292552062348039556902703546530934839887991836671408708955454294123520828206494522947796112228382060247551560858626860693368586491549913747655291717039755933166366309574441602271752341087537437368351833537543064462807427846982510208291521798122500590824692150319434804978168905203785197790401219344638280786)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [106044041764,609859782276839714680681640289438580025894,4995971336411870972404928971052314113631005223,2327608982943250771373361441376,243267791001425445308680648020628810341,2961275895916295804570336176744,36750111831186375617299,34684076453132282211093,3515873028793203153725861079832,87697859519932746381382008958749973961787180264218,5085125284639790441124183417186153705966349083,1279597953768094164256154549299166419561285,288961460611693621048322886,259214145276762615811821359716282575698,24664489688699131099089427262614362,2951380833802637003732262497117,1960177982008274801402928323425302004116323,288968250022391634489387877,135597239812436505573283802904145308534,288958656688571222593973111,16552397438041270077516798373276552,288958656688560222377421705,29694547078662564900162276046646155,390031588050020664510394310398928827587915114590744506795007585209,3565399101553335854992918326204,16236902608732927023748874032263974482871593919,41182005305787244640187480300756033048090688025895943325002696,593520242270290977797853719596240197561290,61390428607333684321512636135596363994939430972367,393317575041931008486867963368674757579746263263510780793051098065,4341929684162849746,41985596948521963397516434759883943195342349436750908290575318,609858453048824120306328603235111695526872,74445611884986397590707515340496546777,66140443038033280691264122972789988655213791226853,2386238339973294803989596123175493977819891415437848983420829224315880,291288859958166903140549697987956887613116639715480131047944006636,6241808316866828452134724845383432331884234269472309105698249674171667577114495109101092002245631]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 974561178825197185513677179830335780392511790211391594112352722865364400630613679123737589318582586300937141568319513781545954029497120047630361247805026963230328865064679478417517037461125807819671877963435799174363118278304361982981460394053216354676136387518504298150265194171927326907866357392810395935909883711196376004642493061863999114516664028232355684758333787238436810805291599167728465643580759359727693660489502696279969996314472187856322197493459886047221138091876635906440086540463775756235845450787742160338142838850069096483228736605586385834689625975695727394390674824487481313770722084141124364527416228466809194200889210689949124401587426030297649021115849357321309193503422280179065578766015237755736902194880470801591037136270973233248730202988225867446475578118123774685481975601452497240180965347138922410952566855031656383146376134766797266847216139247861554786960819924852676972745171591841606625277695839625627056729790678038433781646851525787282793298795592092948306502991834464843291131637361443774038993840274968604728802489043520957346347310154828570139760239973549920559135847448671626301132707921838205926740179642852683031225469847499797135118639249077112483883432791950722008386268662822007807130569501313183972258392205804154760309311970038997212646139949914022088009692947715893787491339975820872021643640651684228301257640628984450254717246978835655261311561210570375971068906411195463500855014593793886178856205217985018093479810269395971182267359214583243131887604452868013493063725162289346135991944393739588246237682209246007320927284057008298193743007759098703652837837452170717123446953845881061606739105905596709965121740423233929883184282517886138575619813525419176135004214290562941155173942610257855138839592015738755647263669618072763673010420841014711992322842215838502197044941595848306194235643645010385822683920816919060719567934907959375208375951672839551301651931482750424737670714775013811715704704350535592300185649056087811454628438602366779631430052133344570754394837021093290953163545037000089625817479679378529126895446545277692502225991366848665914453293823060506619690381885705515451354641350969691151138619721167990088362322873883704942523788390315910216342995337823929831703691356903130360244859115319663527112415349827936924570619905419759072061862036157877670634179053099565133728322476453700391040973295243568893185242576162290881158826992200571053376339422176854981415405834894268817013922244142347584688955385397268397009474334252150836500710962527943423240499131349603965500565473284063075558323937026011256067674705279402536899168650480613962147906045621661346596731081789913990072564153232994156778092754525890504744045298495522270365782009490545083952858898764733102512315087823130395881628998063590196486493653327510836890553085243414627944928290482914145893970486601497356165)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3386805887372274703,29207709822216597585184125604867302,2367227905069308401208009338088,24664450045603654296171729320914154,1960183963615078460390925900848655710301420,1077622530421386514909478313697509060387090780969512174,3386849873207274749,68332873899981249965499402230491987490342392999177,24665470142045948398727863091047691,133012706143513560654070894842278833837446267055374,4862134195454844453747721078909121958668053782,31479577400448786079747657803509015,141775829033565871700028924657019377839635348860190,131545719154449161965208666113904082289881582415138,4728329710302628919810732862632814526316490022,286546265303549398585847081,19229675505723290573466839349079339,8680596567435263944726595486855722979210648708579169742125,2112550702527119886056902147281760169307446,107115818295,281705101698821455461100857,593520242270290977797853773685615214374203,26566320191781643857249,503629211118946,3862510755758499188484894436707,2020532149369108612509820136804,246646252515617659527769445,246646252515613259061472614,2367227904183306168947412741479,1775070356335161168066662566409973943971187,68332873573310177721398477305652364355844910001526,34388496395928521026937,715432462524577258039360898364800054867034929168035235,4558164042149014948,4558164025772223909,10392740782757784093562874109180879929119780292,288968250112516410842688966,210802967666349238913978777894279744602388006658015262591300942777698637491668,47410386131527969313039408017777774075399283060092262869708260,214418047053999654183869977197006339403351181922564007528661719963696982306303]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1082324397998956969156257173756338343103905674661486650444412125798319177349943016276751552192435571822176291474637728147860792143384633727132505832856436271807217803449727075628870571545110815093705993883435356111810834143328632638645023500468601970904449868163144197992629623455090062943909965047714791485458070052560445898394085996876177081151590828532224125931805488681588850094800067802258467868129989654603154935938677876444903278683903996765896342705155315837199843672724390575139207783427961773585981809894885789927977086092384628849773517274695299833610708855827998462551058471387914545377884104365780974674364705939142408265400219289980516848482720560688348865454301983294699867328026138387323671058043629325098980736459855072195170647726693911997872135772699808095350671620363793090279801502252766101129094787359972293042259402288376245582892213895080198535557557213715544889916818604022117358591497555890211774554980238280563048208920867575824121091574092311695311544297139982986404871398371110991785891276688687056035568686872855991860252422069529510740220177432098900969225045024692330679479713605711227490238162342532451024158591449735636327296162204013987789035081276336236190347666562620028779093726507577956581776024203175056902056001263651858863945496869103281486724662961015055827979310822561406147389502754745288573327044501409327995926011523128129490327088092965202445850178148170248756564999184194989244703158728522242840857705774328669877060116217620607348295669891482979806123747973942041140278852535020348120241511309940922035938897294181556875353511539575406744131693236958774404670087721205573323664734957463582817055435446143790181175105591088916279666276845773875798331463612467634051961728512404593180999316814781105569332713847554423278086372850304176791827743791095360359467458328543296269886939337115358004220438839680157192286864136937668284989027995424947750008162864079915089673048634265447458641547021827986693120738362780333246721337518799055766853083143145756292938590917383745147899525646177936328906913368570596647512467384474212731071073365441978288389644560157227722444142958908042630908806062404789871674360547670501998968932161474047603213782750595401162786092303113932520783155464392405450897114494737141364668942698160009936433825895105155448607967048689165997327233857449608656150229588261547718579153373580077453087402696518847529714149571701762012231616691676920003623961436610895424788225295208564113866753708741084110730664840657662320034970182427771441090372607770305178492681396614391527361936037491447973861080257711599293398218967170314515737920756188670742508906319348410182226855264780867692006688102195632195314855414640398040437545974057826354056792301256465865576192604149069479503562349529025339841791632231376372005313455183172512022810312681249957559136511632671552066113009486505827384885807160)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8341415229119553316490280451891804630765710891,2456363214527776742884304399916,3605129240722294852091666378285,2020526100165019718735083646511,21905804642929782867002325651861040,35273363595746747952690,2869166925731156303025959705072199134693188418497549610556,14814569753347175050430822124977723027689944298850753897889278971790719192987393830493,1089576881859694392614186262111910741373866494798474948,20652343896540890895305912494695974136370418982123613175062346862271049461,3614920323850723013606147108621,71621921644448018413026008284905328650797866725303,2267916550957268062360472489334000431931707700920638299585372311651123180186283970,116387480288412334972030501389045851086528127659852799862398646890313728005668603064135679]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 521460670823033388131122561963315166470427494401821506527656669760030296456868519096189503960659396280494185647180320533702663208975896189839947816469017912153817812898920075880773508996012877274476119667344329865548464562223485630357140640318410215549622335783498017235303173643900916293776737433763685682783186789041802932136868110500377887536251587147206675121314363656382387279058210134339209768176084440067615443965820938508475368144935524664617950232722221845107451116992054167467373282059469671626255268954789012134814482582938624486162714807595497221941669055783738130021933311781486141473480124434303312981352009023293911975235331011140083842794864953340469261183718604217340259828279421133561828815435824393860844653246395022451464379456899283943478233267145174780009903950324458245561768453711633504165796570118816069504071532146133224917369297486977233716167291979782060706414655625220464646523259824288930157320574328482874538330011051862858389725445490667928270925519652770314234801280471341100137562734024781348782802870989944605740054535159564258883899166411802317257130804547476502841380383625468679054942640742151620147731825272146833318474868328719415576094285036675120306304076238272306699312970570077838869556015577345983645434010471015475717849420485011928414509135299319472558844351321568842193609375940861632763153333261989485000896510290225202540580725631186889001511794678352613676197898691323328966647886368367201849279403392190791569275715523109571710461347805703315350140797520794527348236180121618144753849965030292986347053882078222237913374702471705392914390195583862092020349699747485523523013659383403460671131992431478031231963163338184757870294824812559698656207085896382856359274264305166105746300131449356524631476292450472542551437283380654856995714447475804172222328548830899575296078070282446311777600510828281378629980174921302891918398227043803374060248022167811008570628675667308827197256906160407153599362219159067545563741437408294365441140487530412846279424573322386859268814780502543333892603392818276697196751798911130302987894243930232686368516072037624557810199049196666969330109567816165634129528532889651426677194732088239783480347728738666281259196053718364035251766763021071622198467766876411610463694576575143407195032520184948234112351003383056901150446859320747373294676062276024036365273488757741730776406755503680381742004969725416204320639301909242670714813087284519177768160241551826073096050637653518218501765820401585734174259570259027022640686670065009412593156018069061502090448352538114856812754484906431100218914017290797624745862764544175549571619609370352494896026023679446186867385048177958539818877476526723006024582804758583066636656297947938788770359002051051131958613685355710554052349)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8742910356987715154455205942744064187481370643,3405132581544996884,226094365521645071569694742,83679310152425309032214838323068855948838749515851,84775436380447412324791730433318336740665745125616,694480374828608872866949379624699518553204009671504217,24664519331559785291903621229097306,5860957435223414178693812636803758960523851089418549113313,3020709111635595287660892402146,609855794268313991980895548268085097542118,958307596694755304536902715174478353445354,21857648718044713861652356377470672910421654537784198488712459018941352778852359942655]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1143017643127505925049148060395849628377246745575276692433563038731415358470513894223497066607360344279512055949324192215457250467954466958267386696835957237220051088987669648523590801838527601933428080871290437507569284976679471751883392400578797450662916311434068290864026741788356312752005560528362880764161087916358518963629798760898969796970667824141874569737840494124835867081544331803938242174418312033046973363818563677697236919141134304178697691341180397342774974197569424628188835551203829367312517025245920611914654474223394894901733995662604005261743917834906468432669576489502846640234106256038280645523418431725148816362858015082046118441732949888458541108028892183918795479769509643769088564453405953331634643540824698456235745073939448714149764040505207041215184094023477968306467972131508795049011962590395232318206234446317141845226961121956051790709644149486755441684362907440655711350501006594197513145552530473720867311162579598706336259424415887953516927618338832732283660348827170478646460222719203670006096380477077662281285645079180002354757722024226553831499535620097240122204481337058877872098643161524834974834555870536721180417341936214207090054181712232207986886941162944975259875336035423858726276926835624819395830924267538738101301132654234404246677345762257715123244380998265197880669579770957727334907566965444581521204169371652092949537878269230310368816112162004788879060477273407209588790068372971292950732966835536744572500435853233390651245650060417723851391787229998033691984819264500885103727848586169860912872762365359745146237593759371130725612698064892835765559840857074847018019898919292307805703871021113866872211537015572097890561343055638520550811750537796897664324971669762563091376126985801430364301945994099945378045078657369909694752611456964291630263558065806934278271918646907290945948899639308971019604014433336744396913968905122291504056708767763437730508234897092811636905341411956335155525666984864435371770156960651361910165126537800541744557301075660197123676764602209361403699717355613798434612690361467390858828782522580253549959618353062659094977957988882263200416582126029484667791244280793101415177611061419955714218546347820589576040093122520230334444989411484366536265917200384119371155101887982621593590983302730611595917635018311536412570258209744014350018816701286248102115220764673596441248407401401532337117076924623881105961329337725753948339231606107017121332890630487676368545890357744857345107155004702314060099937455970255542181238749192792885593461024067572691827884500166647298363294959799002327059094764024512499831103618211378380380068590542004657534572582252991892985974763198346839497852777434479699014726529610101138340189181)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3208541397294961625264156720484418998915554361140456051757878014587540,508019204633237,10348564011281920020645777658374746215911961310,2307795894438509415662484599519,2307798316570279729158540473131,1095580000950204484448792707232724591654870943410893618,13158708370736616708605349658075923395382620993,21906101760628469554414594262512549,9144323770561266371002848871651734694589019126,4305819521673311224,3624822641880969147807547470842,4934154064231156403609969692348241545913445241669346153639978163450879]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2016019479259004783831957622692987863464997112756419498329443088429736829934348778193272899977450486811565298130208771278761308330266331282826976117360489346895851602441197358475777146738147002147421373201426216944632265641908157963703353768627649463146227481687598570688414789116084850660266322274948384899911123049579092883906679264379672807232199745020499913869494446732350410336994512012399905682807259148681633832169547571870351759251408508924743624962641314582920937551687968648836414598448668994722478680323369547206210165712991193416760210645186332925164455092803004376129727830142437965676057613350249126978436470141830721352772542918525397892882171568228123076106513867750180913107059346677349188334548208107596746723959289980623221331960381143451467957264611641747576995583271630544212685893062843597227635283113721511134869594710888721329257885237358469403585234426087489287716612152439436441374038668348496069532746300057126133044411486427905280771118992355035768555807414068936862873135921805816672029064013222437191231884758194710315695954870887001812461815571483192150349910239452661011633699179447102699006655178038310199301922952629669111722617048986700045683908601073076427500381493685550374639564520540366879518899210731066525417216342981212486928003920390100596700560511855586996523517424595433897784630817128229185583315081835648890907239260211668061837136745347803348296682699210249887999215685214645965111587130119130545158173668471315845218056829777090750718622998043693175619041891876004167507178730145918577163663536328534701516137586072643308955424025919749985754155252093346276798861671938006080547287376750990569664985490799800611610691014376641112367372411053059083126818410722603111423542355509948041027428482445260863062237881177814437651127096530750476141529836038311266480498036648185535065017161691357842693238713288041963589423662015103025215596491563733348211026076240672737723827450870364172472729410208639914646653681971982915020809427331344390371266441592781171925908435736962263209508867540774855661892519314097176857505836833795639888442690423377643039472704655513429456996723995119731958927598812008315519902169336381308077801412564495042938116838033738520339891823788022563347582316425778727932211483750192791057768625699616890319144721420696736623241133618023793009718237491041313950322099826499938828323467474919098418671864999971780179960783030598649010966438849524637225283573675350759737454972326557356678270557298694154502662228796768932281123577435634714752275329553428742493859080159092122712670411396093175001233240939346190696263524864743916271048423776667528304391030243775648943013892861133092169106485356925464336305090844426540297245074581693433903787709762458988936973306561445)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1018239163710882973204379865906477137048627,540990592627786,541007506158667,25532834059112305374346,3405119385797014728,2520939331786036980972829479545793175669152832786730423340200091628760,1655292289323218420657315315126426575222043,3506139975875039956477483758876,33650536567599693706555,3260969001001006411,609859782276839714684519121562500809831768,133010208460051325224229475667365941754879609681246,1263252437103927053767056361810302351881652,5860822728614155896441912050016403265276847363551077250538,281709381883755343238313451,2367223068479505178507815597551,203386569453857812040723536508915103217,359169422951657928252044044995556949937994606156476166805916129302119056586239]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 37244932233609636267217043973919208122234130957724563598270710571358715220233861512971689246097926821281153403671111684467619247619985149266933992414713510826746477527861074854982653096921585419684353312221784694730369982290776533592621288458514623355838439598184789087283117414505821064917373298764367613989157755395422627102730832625312744942080451325530602439851691704568585684181205555185696247131353428049331728829015836860976419227545708331866873414350176593323335750663448723255138706691489873290900439407634484898502453509222390404820081651017278755278264907519895121248538054854650245550104910992571318604368778767593979854099255041559442177091722050166588582380326354188545922031750036131844359219893611060925166675069366504203341793655173870344418757711865213557274358061180492896199818870077147211373880131760424318528355068547987921023756799033645497803528510140836084224378981612437733848571252709050112746353892612099215086966989333778860405493892451822612041285016889811657866252165195181776089951404593023559929699623721393610265997765901409126425948638089993819248636753372178138595108577545238408894952835302887093186808686853789736145056931689554138784512366326490942648040166705065455070458269058695044002092431497845124980333969046185267240966529621471409672903342590355533869627200511114047255594913494966919386735967419022344009715735862447369080275729990415673989463799304913230715491308448185362488584826354494899460630603947841240302428283112465617462857748694640111535866771006074538982600782185802526471354186966803354096837316889668774831328596941181193242643796115182102248483397829553878930486804446689244433711212605835672336356742496565787336345428939614332262634807563403138369543788847489854764442472389335197374722731415519284992165409241816797044261221073480356855010307042511100031669113886371367997605387018147935565667024772976153384643625284271980102874007567667060528966832697468707298628192253913763386743173567833302042631641773300036558943205561973944760754403711364956030451666710815849510043066354424405472399858099920147314936926454136609010748176450354355110815410437580958660606482035304824095540503626111493957215699574395478509542038657315078754520137244250458361176918750038076761458502322651982421802251585759379277865783975464283628080871335784956483343370923225565689446352614915289150233526565121050515037479688075006083046780691600018620879257391669644846575476679897849893955121202793839092205604567278613831296229211664489718696435295650963425536077710196417784578838668483866324068975929560221227856259366396945702252262587539639492068217877180487078099575389569462347682375022152525546750340431555063951258884723512807363124568076702446347741339450681875843695179631778075446899007790370622938431900626892987198260425815441647652840)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2377133843235266661868338919006,2545504568762881039702113662660,2307795897389267768347510355662,2347416028147168047940930647769,19230032102581600432495534665086689,19230032100159173478239274734696168,8341404381958063457398295420779847528439003001,109265467258,8341404346733521569098024788828960431009871798,8341404340083811846459449181182509045153708008,2396940884306554685417334061033,209164976666291201046132716,181045450771279177588722491130307587485640004909726094746716515744932124580984466018842623]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 531460303695418354776666251181970047530115050580511506569945159438520667271469481425363580334306003874654687164745319074271277015138578207646870839289342947553356891860413236096440401760457516608602359582869039360960328850891781818601370811990753075950542687625090061321055241715940582913710783148480314350242514488260276387964809344573704906225166878719975624182572757752052123657593252965535054583194122494784905922441613717008854342888402727374149301690524029047812296300925373712438239844155285577149703647391027503218934843607057553750577725403536314212166682575725467603166626675604299894025756852115577344785928510236993960200864276156896307183665617762534649423338928955492758107114772239453930712487187247049834719487644435895886878282788906408474840452387586850537644241845738025059682092386905464421497143472699003840181110201141536542386375432482562426466849685081359488329403196530696929567742440685530310235726217512531821930669286688979659671737276381400248638446704394206307070827929904237209819964619227805859233021099507757671183270350241147632767466505708525808564363134141045003680333296678799746318997614186983107741694765673261106423807698574022457574383418517989355963532215982146409938383561701078956030032476433967387595482342559786456366722511703551473012389166158763114173877111073325610320783823745266574104081364068442880729028516056922089854500520672710291766247053403527227410137927401256850390197505066126775915112912879447195519492754762016265224752540089393594836577697378603455750348442085786963128582578407208535366527658720745420060814446884714721184887809726870409622036270396089929836103832735716136820310340552358939061578066596873550377341143343805192348449239048456646352042582210952507047374958585914076376474590880409864342676496279887723964616073911744064869346850208875902094348276978971808745312991561861145669799752958606895020533746066960164390689491245548670618547177632397435138618547955896827733237337099365104603043918111764510697094225622713077956766102407224450745532019103924898665215690929315904994897683883995257762979887205298626029485501971235925209905943556596859222739560714584940662010728892214261083506345354937003021920365974528961919589322054443601478514754669154736018927230921030334002281976688308138116166512391898482243980914172274494642148030891071755402816055047551459064772249150809035938328117442251216601003273621451293432111480810269799352708671401309676566414456127656788766194094683912149845269752628511920547938882830273779991686011716008695024781388215716027490180837881708061032359811727421130829643214325359051783382597475815936586520657258747168124075930631612448912976987895255382592555416158441246677548937684235951107749298588447344288646976482264906116553195953696359888965108629549)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [95304202280,292595322719265475035248688,162849334967488134677863077498723645526,24665945514649582385075982644558001,3747381948402022626,124291093403477391009819023578750957846,3030692421790905804047113599255,4630248036276844824,282914322756426450675874073,96916846875,288958951854499596549404956,106041817373,95304399134,17306619755073958947757437091921310756407359775,3565510323761812158388064500000,2545504570829132553143921096994,3441152581399329060,2367194048947334371534910765349,37488107939041946056999,503620619614504,35273309552551219607849,34978161647371866781995,34978161647363810474284,95304661293,268409574302426528945617198,2367194046290823014957158152496,288967659204148316717922611,272041074794409189421529396,288968250022376241325586741,440067299527698486467639607,577186688658095838698851144396366168668550,207956494163222821935167879,16235879055325830970027336135829063226859501961,514874244580357043547676107945381217667536021816031637,2623678706279988832097205244640846324866520310203666670734841272481007357332240808,593520242270300884945093125553090505947566,48011859822760643970936934360754219942710732457406349036435941,15789864169301986950545896470638272206014069229,2972668253419518448,715428077841221198767544222922807652770328214352640511]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 425191976902898161422106454845946655288320621996521287620841745773357231441656811409378481935128655290273471729346108283919211057090686173884264745089798698489389994296236078479090862122877219649569254240807225747953920151248511582219268458267822739937899182204524190819838729592700163328713505856415505991266218244215517604802202539628461194605898351136812838872900873466308659953563161308067419702623653404281381217353434226744839101651941310350775878583274267923385194261736079962367304876480531801852234802295890557349994603317468796360570996809625115937337491300029593392905684341565138171904340747483866618769629796763379193087014359800351900251487992190358379135252013054664498553621008440755080331485774952340837369112932123894537206684985341828552123632010617098410640795779583106559734190833767045283737825920588201812315739622498213242153559037757111625054917619755376915295537308194285250333661197243350501763202693575018177674842649910007399485881978651121758912980268676934685975585236944690950683783110046548808179038736988568219148005318603425079131436662221251509001374307459478530890656646626183495113827468096337949523785955345344218339708001381121300686597039643983137569072474838789264555741801611183631389674716234531330838903805157662680973447892232698400947396233466163029208876620432001558851381085891576513736969211491130240939402308486586814530500428615088140897647169526420759690250150843502441142155854372817768440111398134597534532530914372520913273419078718356010942002846765825477736452890041358584474628775891324662017774120727227288342132542797940112890622532615274414374941514674997989833935591640347794477955301476927492142366476221855174681903073257505972723206116766120401837590234020524249545300908307086235942766518583479649170359921190981013017211505300611817415271803339688705566105677046175051222098987097140748628939925666285387624317607049693194136342545297405865227886265183534353679346953462460089364510564492916195756496749031500188963223144319465939344914463057936242175728556692055147143790046871202885239968228368140376776993795845600854911988238723079428995213136854480627184744565806238710413370775408677982677320148555596660878411027192928854066138691245009076113955226052826951984183069711884359940870330323050231267341495848802470956363219050975830722367291857367717617463561298712859687105386596595038539685430243994464191500829498998100702773360664220083551079982375537920434502805124982345729728309967233161332318987952029468101573635025066271401986632206560985820546633691843145422573318450176161646113289590291987822103118595477438733809720199828472830250019536067241943520448122465406945737930597486552361629501322861030792390957944781997812538581412097956982732468732844286597897004222461255435868478471355182314821142164579631269084957226641300613711204880066299710319768333501506933857857695130376476413)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [715426613618549915117851464579659171441614273426700800,24664519348486960465882469293636097,35273327428377437714971,68329885257118691777696680357436518470812216539681,715432462435047610829105858509908230217325169883691557,8926023363745139356151385252445374851602186790199809423913,3634715272564599660116177009196,15902508546970060092092381541841453,2521043010024126573733907362067388393202873549850752565304056369855107,2521046302841218332054559888681466695173341104177099521460963534650036,280497504206918517126347445,2521046300831074395414401427822054661450122351986119700448929284045528,565769213829301303073028580872877078292550453662268128,1927484951673425538217122270282441771006696,16235879057320078701052644766308839312267295466,4217921640023120976377022824213899239570455437168819256065,1161407127922398206490100093919308874410978648148687620,3152895788779518735,211587254749522996928920336,1655249754027353303349382393300497604197138,37566468265979882374434942132686438924348852747369358773402419,23556246278098700969097000598437940592305112303899494590167145715934997638274523282239,969850664205637041012380481698316566140583519572933451,287756077215538666023631692,158196793375416806317153814057280813902,37566468271985558111463206209393347125433666634044610493758367,60291938500347121749001232394669144185140165393335,8921207388342436207904442207089542759260339131,3152886992686496701,3852597556953100575479828659135,7479072150985821691725113659284790788755188112127500106697,2521026544130397477795967540335908973164328230844964146560818118605774,20652384339763149449355362924553203641567772240229110152025229976028789750,2372758367041404928353997056251236028614845241907923976634942931155962,17262029159699195734816267441093887206425377791]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 16632676502252353227587191398039823702598516935651685718823712381980797724646763853759667949282445368943358122735367658980125731406013564385427746875011993576724810494727402068814594739405749203937837033330537460050949788719189118507763485285699402538023058704994678434124494710470203803482828682825377330077152787282410298184573537221171452224751236409006771517679497270529632360110138628507015001946848307515260774445043410246649914222809211786938580947675374887950200079365678809586039407004642872953538954601356837265241287487406720345885004119323692938116852931184776363348379956383509224403215618374020764737363599667199037221046414917518599979474412205558667403204364227947339863791734974528937904750910614736840182211254641590529642462883701241854596184992603749349900175980006621110477028770665203328775883443498290097267008551105689917033604583406882318182061974078908661293352762005780299220609979983305837329135908032178244203125173626138146365480551839335525657233238236241154207977916495921763483932298930219002014118478639045770861753891134653219384246494884695616209073760596904246452574996438312621670015243489146310351540792586845561841158564484549543296917751994814009489235586274167791678800900271536147221658033716128147959923373379091027236889117972201621035156867792927786398267996310811444414338920851617135702318443702430006795517967414343106685217793270053334276099546379539226440724441270358283162775387298300123848336060650503494348597689700368720691901721262326002696114125843060362631839588987920641651350215436447983297287105200002457655046985339748151186625812991212016354305995141892402067315324159886735622113645936069977115424460176510793845304539574036163247221053257953115141562001874408183924113239073171585796525695116650361100077937554392656744824633061208048663709347797774814580773533971617804214500632706703650321927050620644820983077299890688030158082270618067719993851106910206703615482260692133271126531370762674906830846184450394977293738309229603622376158876685279450739951925536714409662314435096970379182837819358073843014866243525970759585503434405850970137713380520054124790084803124577611654480148736346485936409764997200247372707357829972322674859569125658238789297244145624270399428627013027886823894074526281096293055918637745859039687514739737734931937746624236216812605009029490187118868203688589615410539252442815614875104016927240439809962977880747217386065078138400823404747525380249377993430873022051247053226779327309143053181331706215694303154319202722958628027945320703270491032554762651965703857014402326917618061545274972925945915640562143308301230060083850241877059151671335002220302187267927697954620295428994970055407527890727394728565176347533240871258928820758527582606653464512978387565677747847024059024764460384446481604854373614215418990)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [9514247201806626448791876157526638639972831510406945127500,61471216462785285796703358187259466289169365673337552486087765,207960036370366751956188292,555407287947159988494397196888396087311496,559759881527953653945809409171743897386286695810546826,4585543970010936572056541236505220945784939720108327255231,84775436396761692699401124032362434613330391023062,4612222612585889240,37340479683744881327579,87332618247182813941464148722823282841602190687714,286546265916164301897776613,159526589536193586007483950116000546279,3195061424967292032079435299360929084185222941634683416635462698352112,310731128582974769842241010,10928655649563345517748570472472477890231254527]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 5741601426072212683764757190636238695006804213791406861409723138633543682606087774491231935189540410069345288517055980598641457296275635376943509637168515346244686692052557501428788161771307382656189825990020870883912614162756146136747401546711054653721426768800380475314831249987116805088858621656328087742137395822184832803597196366488109942852713376470425018442333124696155964812718594004191023376362068945308659148881790219203544742961917881668347861998457822011845392988079740150963597345987016571928147073748489101192568960708455774288650175818473143150748971359594033450292322896884059115859639707400707086633184008660308247423046658408284745236811624068979567532143027752287686884035330562247047734608638417902059789617626683251136360103494129471590110805148621907460650379520081014214395020791658554946040561332820900079618569812205661257217561828473187828949266226076277656296535014192906722117304538311215054100507256498493637968567987081839735538974162504370495020652080523355644368832738732428131767429853243415202854266704901682065740673521419140195307743724901722061011565870693704794110604566823524091137165201253597495671300961676610674491224295018990925688111065051756097159365181471417039215769407085617819190705663930020767047754165505024030425113053511791994983486615053193255902801061429170962168132999160894253666277299413567815457694192954897132569424893092847334596810734974864113101448510156340576397071609398880270775342366371295946524168298224175125441007221761996893763473812740370425228548691755591721103949131868010785132966788876419194892073105607981463597323308863666590190938345600076101031215931194505861234302342491352107735702858591867780100655887829536764202553985933823319991297671442803462996571568185489175953798934442551093010914187095692159301465051219034458740858316488746940773359199729234772031269560955254675923932213694765035333852337759078760696744376300632686229950418164632861682356215206255319266588649886290068455471817022945401625870280697295995651784804741503170113286795858984996187575046904344922717050411055223034027278641481844371479947571945288476888183418078827466631661252363761264461785695014744907717900240149682599749362962537199927696444535411804887855414818965436525931441333236398569074591287796897444577905101990529404002487269027961426538217104942077868820093828729148309448287443064507825621689966475529504908637836590634580315950421930834877694049604310345062044328589865330387399171260697066855395592592956015271423837299083912055901971072872339668249404161076326243047910308372925591879977573544994844324204487965119498442208524091095722122672891829075144448038004831261954085746978445022494882412067040704780952552142423593761981613744016794853234689234429560441109131657006302570199650253)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2347345900855107472567846682119,3188933403636350472,158861975538301127480429923278476590602,33650536567582243307019,131545718849572112913859935467990498428381453106903,3195036739987053775271034461165869500578686872294441224006160380804838,298640394647302572204015338,3405119385796984556,543220755021549,1077623262465985980594838210701907953423609684481556209,42849168982433717673316481085054342878401613058612307731849953697509621513,4305861304184684298,4305826089479388939,5689183231693517672596326161658321768258679415199081119606,381794623815855590256338091198381866351091970444732737112114413474,351021165906306402391156500758771258245680976824684041981299551052167525908408,286546265573826955321982911,131545719176250498102665724611568191774056558903241,3852592719478826588498422874058,42849168982433717526196909161884411013517349685454048144547553056892600319]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 798548816860991154543896338832114642928615913819334606287794787520918628296935514705035751203816996746674689983953316210807025772493224852352809735273501876874695645434896223872692470076959594722608551209371138001220392633749545793914468200206968351946618268743403995751262797995659536945990376902864624917488396338200799191507878106171083231340467582715672807873806213672963826484297324818208330119819220431969593674053141600323044150058280814067869976282676461252104838446248480735664065688689905228556976411879721165440289797866594937106872772793479165338014754572848408712775747259513029429097017686303043409459525291376782499562850145274183088555397243309976844424276048569856631238772880126871535711829085998703428651384231050346236427728380990712149546723958720352574318484723882346841848400378016126158891577444615298198255093487375376681657493378655009397926282322225873438982769560250013044552216082977761494787054893337469914616865212845273664227529779429816588539354629219291333818109531508896197794476696527662183446091921677327641842741300056316899157352596487952145561513470079025676373068490366112395032015567175958050901355305621994807603556140444315163252495987256768783107346114575911376273927854769678480152355141901136529700095714315843146216677276449713086492006535803847672133809986468341382176423616702233308484456866415645086320291979092933047339026818516968059989685591222350174167969718938354623106955271190457699145422770183586475085059130382804020704482025316128880766279755720720849561590170532844953325748368743551736925418182920987736733756864670838230675008868101335661070457859289747167684333913712670869798425821904301105082096108897806514053701349985875337186591527361464456950582326790582384787868334758682977002845927690455201114928327384647462194886643620269655047541738752445751683484633235034516431851798422387462501470388940226816870026454570155353587929490996835580150831960924606283873220910570867569447790007553697010089455608877071856138901405820313760526982898924391204912041111032962420566307530720234979100360808498701882797441974145707193153332673170511948416627982871430029161307946235589849435181745467695202408852875984183613448205737068560201336402754060734869561686755521251630310851840583883273797700912023030807487554790695522625591357020173916787753149688407613704725932966225704769647157839482926146476851156393846996011322280112725927615687559162118095025794491877072302319924046794913836856760946675582398759457400458018405903109659329742413010267944271118944761027471414835580735917084518081471255263318334097484880541882776687928336586872079280130430527879420419804781512014063804109332036891075840230899698352006748135694078482362412649862712727075142107035272026897165158394681687699783251490847953380519874030424)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2347417236777497439831895064600,620745494623781908016842939673608427094070,69064026132062937001969038478815690723539265208375,508006049726520,59261578727865579743515408598115369463110556142917431538991173,4269863284366262402,2446462112212670789963100536965,26174495888693778635308014082842291719517582880518187471323916738685518205,694480374962565827777709313027066640586826979567944123,5689183232424491493234020027590433368113512627902355816937,29695507726177827081370708333806058,2875563575227094610323526530641113371342319892634624898402087452329370541961200124,13559805982333622309096897629835501969156260351]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1085501890532652841065591543351750044161782681618808570715376149106897757154847719441851960339831034214600276616706384845371437734851490152581400279097265698671091170018603858576795668887241404700493249501164620703739561258952855732298618284406778108974721138240155789175276671629963048024762788165356746928527516710685688858243266386388428377110241981096340757392951988473326002815395407706191884398404421344869424652259738803400182001631964653407659111415856083918039228210718096072802640828136342430664766900347332105051605269310481201123971295753429312055943191798433012965184316481735344900849018147897362612696452455095619140886443175535658629166332388956382599962113210407980892068291385360244013755131005211373254159229780480535645080641000127427079497398428878746291526835079450725088409376850073645447566898510381586749213725731255335972585074325008998799408253159427610610501685748142663138393942042207602103302378078858960059166027324586284183320816599065062893053922436116278560082406981029499821457390611200733124415368202577657875569703014346954142402259784478473789615276970795807557458114657596916885979892878530154900751080578974144032201013639966126516714918791319629028873287560823787406615978236551183301767207894595010032098918934727433610826890381129532380322999168610004038644222243579474107202591721903823396586679057435144661616758549885275047586998932768286205033636227434958810987033400457358681408330302167348519416697900941564084537643380630790823573007768911737586601229642514508302336100274244615976239380847137708386721938411093207024865740047953787410370821761472557632670204187256723986081300558561430463754776480071243725744259973315155129633444020057797588422530141990128341030612640927508891573533144102953414639205828276654013367416197371785005215115069025928921995299401426411342081820327773707117042554008507975747446003921944534810660055206198333152171403378436467990070181474757060773289582071013176331598153146780773031461755141690396284629027890256924326900191922161745240263343555725211982448423527281616655203239419182857284637845303518576510135609654262337938516738188948179800513091698114279838837419808790384329783467315122727353490859797048155402706793649747345146904208569001212988599218808146831630887802788797853288237073012043955659970974888619202159350106488438928283700915681496617984786496919898522930420797959639587863564794777215351935226037782434755339232321346124199601544270320088534216478442844647888888706173460632385618334757917428337874003131304623160912356037809963386494104387600499647350203204671208105454140692298861910709609188092922926330877615478735471759745463212755451809272764757351761590591589344388866370893423890134342727995342858870496149408009228523650794625761064)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1655249753702834749690955666517341583622656,169184443047129294178478476864648620704268002766665527365240224873564998943266,20762974055803352484562764222341530285386705227012842621333582215800635975,103893353319,694480374962560348034809911880892954552046239816565694,47610125299720716290730142674825020424991284084841936106767297,20762974054155837807830832620777020998319298247535429956998922402068120539,83123338014447148382075516794559453008854361611206476562147500069769127008991712334848550229032256511]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 4155621053264311242756708277660771924284467068017049843517839765718703887521079803002540471804794498851421825503661944689002533928600550321177642517954923870530070380387037567708460317600814414715466338471205810525231336618976936923938311442593696471277675353441506025292570119627905832745848266913407255135813822862074725987177635090668164066362035887666202762246108728546703499294335400209952556948121699255052139156189327643241496025650553978235164997028609549537520151324274321440920472462609002808468080685929142310579954237624354049693492320760830872871022127774831332701280423452231795252827130730471659453571705842378559948109575144830180867392616802878297862155101043202970653732575048329761886761136352676307416466833249513708829010589928077717125646241006132279712167155884866393409802025318943639760377086900855942387612454109259232584164277074974592206859441927337976230509097263098984027301380622840541684777272326048162817998931554412354965555152597839097186918791467757052230385783983826236615452420512148134749623175517856399188124387913244332354215950513587587512488814114139459029653334511244520661072357014186825338309106233496053677164835742796016427963425406107810139008180912305968684641902491791642836051622127391034174534927712099753664847275378107092436107061457856498717266068362936349879929180101378675513584452484221521077147367736264615646644341283732475171568163833152787004587023418887586260663483359644747283267866246434122870204145425377768214811574993378869866785278293977437265601375940590608492287813038782505372834239939682432513806105943752495043518823527712159887166876294339775268724750409967692451108741715809394828166270669940708923689758756759249128775248785735240398444979577118868342312607568178268400017149127353312871231378897309457195317810515137965514681145998464085543145397868594568685784818147466369175517711769467783516246981044493276368937645429047475271798437523980878002105662402562326930618482780205975590567200024452412625134459335946637043898989052190432345446294061465395544384362275098881691013148263218244708962971134752129642227270372397430287170108425728044324869847635301172243687721533000391458421199167522343615881435294016352193840530581711122143445290712517717705404787344083672674405168044580367921750361512204043968911909544354375457076650713056739422735396418916087856726440076296009787614830993754825615520197213483464986682445001447037660773503747816281191102497322402975068333012175099480025582490817220243436904380571272871424633017837467510374475459846596772217152925517881309666938279746581665838005280302757647927226817718073019269641698117118835678337170515425158955576112345677909203533174358400404095768193448123203297583102758899422729)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [131550936924464858564058266031822549319179821991021,59260425958948640254930683520291651004275864633740084568605816,133737971458022942796024643202704390095424398541960,34979134486471009289353,34979134486455974511754,19229982520898695463527275810833556,68329751441730550739978532839584989034194091066517,35781848192300852148485754348312657933262730750381561675058939956893533488,30108185147923906348339,2347417233973232026268501198138,2347409980418314338493452961106,65086802629245248517933748642609555467239585487786925594199384,286549068650118669651985753,192975805004440125256964080434880578969113189770367432894334477877255850816249730183677305,198074363088851517314722354682618004860,874069692901350190029241981976622457466310192678520189,874069692901518970083234767454500291271596349711402366,874069692901518970083234826878040618904889161924429183,874069692901290297674045645960391944364396502902326656,874069692901518970083234826878040028609078803218777473,94275196641932180722078954425369931804238420329858,4585558935787702965740958205585463098624432519997009642883,7945016641172578639970762450160272477476113106840638932356,307731852024674690757144199436822245608604877949679508978483283333,4585561930039271623183858025842462970612128403478513141126,7945016641172578596414619484280149154164163355574307865991,6571900636555671645542724486650752735446166626440201848200,6571900636555671645542724486650752735446382799222315632009,5230619685014832797071148408202239025689743012989360218534157402457502,10348564013276573746467028246997462487184655864,4197744124122023419,2307798317013127692115182306812,281713661690707966694016511]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3149215819961992544483910216457493945986206740925468167550597194831671462927157707653832274384545171629937241158776550202537036079798579852563596551518585139084581791266818863262015997512081195416452204657618853236444306562754287375627913933447538305618415537299097107857806431392074594917232311291048622641755239002492615395316846601826507046205390508118953830675516786104835913379365576718988499417099501196152826108674208973548025749835274521899968046646472574690871927321887723961123150449967045637927728071112309534740207191507497192113214906431769761374652110286563398577602728155859637065563952068129829251620476085016945924124191076943441975251675080566582223037514110503351490925406267346836131719389936142491312987097997663731216722840157933863133533850888142422166744083172019254927076124395407973680080156310393303218308521664726344156974136370353379964324882933148069837333004458304984049600659608294571804756790385677652315323093650351812774104535554421069006793157699595939292537407069093921047672575424050604355011120943594549250358472849928354412834357714150905136586608538610428645479378626929795503372213423993179892032198831717280044582833009052215944537504571375617382187890984394806948284482756903499303965900990150009983273561712962788210480790364123310265146445479242202981464726719465657238756148397550717423356233340404449011166727684306788970275402627107723429333530884058195334742012055143813744583348188741585071361998030378117000564990568058702038204584528816322778719096523100442681870047985868126738113176259142852684669354902731800884118269638186919551633595206671143241771183130683520863415891928088233892314626638613119425096041769514313787819518680156990916524327865430312712260107640398255327495216422335489086373823827988775516142024882037701913615996171801813910861088812300994918733557922494728041935741041732196990835511849996156546022202751751328238576194046199698715334307310081892106046026974414539687717603290681389373010389262707787583848307874857344134171146448366601803340118409881877363392069258807457480868626085986085219113026615957818821034317635756825199634151022981905125126196715126243601034152529174736082182302088807892553224809374349331299805682470514777323726225169554644690750235929473734865785205307553355065354234190288677550473027750354531641393371848373465568399132742562779250134412083429945004415746001524355153719507270087005853995435893771913611421165235415828443748983164908388514938593855331809881579074281098250827611113544498511245952182670477673176687440486514166135056183294468779629785590019365610977829436958975888155971558043336733959907634744261656732503317813676211267226220463189551825874137812845628640781014616305314765994485316205997702618972815455152502620604087538511126008552274358555786900584625661214504161006604587652004494841620225700827612319040)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [34387703568862873568776,74445611944436538123331126123158750730,47611130670676706381833867656949838300831787884020411912242754,298640837387165952776619588,5085147064705439913225127601607080248665884231,3188933394511021643,307744508034907196411415647469278481423816345709327239839310104141,68333096961920289042424054464390793649435474872033,4030819759595455170422234035319852088943248694522198473047636785186539,98527790828,5713673216368488254196888784526008258165048671974512379661,85142729626625349258961038091026934339407689795356,3892221316701348315082473424700,351021276347798691716196549515903531385290402608941631382046325128007377962824,2347416020324181092481796392800,754362849689964215148267536208672593209301185241237346,286549808087341027685746531,2377126588793788189912628447160,4585756510713957944530578038400736502428666098235207796719,37193086147853547096050,298639213893532476998535155,68329751441730550740037956379322326516647598442486,30181453671841023248136049047816183,559782535472403668801137380725058934099495294205118461,68329751441730550739978532839584989034194091067391]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 35376517185746851391090954730126674239130862875092819817123733056673543463036827091708820893774297756287892411294477043130543232865400590015424719038646055071328136604393128590341022301309481467645238863296313613808250916965344326089233060744978882630028164002537114022908075968163375975307343024291372484194786445012572409170690546804657950672822385782837181430538120369364978859760585819704518716630620328994413928749949591332693507940473005054037706437655022879847169357824276513018065646961054759059577188620716747776860277349714205604528131368389099807267512483157105043737612137086668291548831761838435160906741893755363826056560190238795826528944018896298803146351787265922218032736920754924236520835553022022798173012122451642732105886762963121534446871649479678908883929401105320516933933712209934280106454263734998758975367786796727232556254616661836702574305884494967564118220373054814628477309120044161668901917394012706988726523063991292901072493852912838862929855318517050085324752687454710207897362589741061956566250694941778796058524755495633646590289899034486897921897430262703816881176936542151958735809037321326630964533709791613502507112405263111627363803773461917986923245757546120101650266352693344732458990950557550790851117200695232596459981339419368738349253579548890609665300583726148666174921686285160800493096812439185294434706183251682802792517044192247625735676658703949017385144306906647792366518063748869293948433802071992565552945759790585508220977361955680821456104806472641426789819944012720149320609635211275805249221621027965496135546962631086459816341441412739754318675892007348656958013412287162155713700009603221487188882399537066220735393597931302638980038010855478640031154445274412439857973855870592546222578596197766044618500152816105709055112449160334192844845108176167219893020315369061150020465323958402743349317836735484595385499862559423179030729909285033814331263662669887101675658709222344048164606310637997736186707562280706049924805746736151008527209497004751808013571809169526386643112836347608110574720568861649402904747089273850688101594299926992237523402797029574316210300528486719156481806377175375047953388236095113377268106168960998507241581245533693136877340575560960177367011407923947280383705761317306938495443545923675694552916120415353721896123190002878121415082584614084411927886925150707700509262452703414192573730198920543541601228811276014473636116142118356675154648713889197087801405418916485990113550087237801686620273561891404371159755500781905879956465038836457738760399049538689483616109165368142134338806390348934738716469160127659126405669371674786723786782898181914021516669594292161526223702494872764133399256303013388746483239751598013053603224381354810247314667252941715263906405699755153316716248553742988510598054865560065278973)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2545511824531678258694675417118,282922587906628366620018809,15790201770621152172117153717294135955283855482,292586910049059594053437565,4558181647217739967,6008100964083206917212978497624480996955041720130785724610,6008100964083207390965126211661521658077560140925065447641,168167220635049040511571419047186843867,2396940884306608728612862511324,2377126588792761298818643249373,119123044489179094396678330129956923011505248749805,1393964742209898920824963568952982367521006,30343762466272103174648203644193099,46806656295553805510074917213937600569597094349943393904445820,27599409853714559846784,8341442500230110313574659462521920868732586413,620713589257185039024618946954182099421614,3505984024444309669305356241327,10393045680415468183673412688616927234905688521,1161407128011617520837834791531697989482728819046762954,393313155668034223957412075017860735349250802592688932950649293302,2521043011229330193730751617736613164076562532345483073074201601722879]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 6615013540600419173131048067811219282956889568266644749027315688234298018309505402893382979459723263193778229065279278940280587076084849035668909658439708754711638310941095611482674296529354279959532496793462854346514423066246506348107074080335479550665259419559216128126798290871998731766175153111636344496431447886205483936602061912517308110197609909041582438050523431307931670395665289932401912943592434430670844379058945251767148610964712974941412929742590344051821091554034845597511712577839615851878748137326484817932239292863546849953490147782196993776911509020091241155038915090438174031836763802974044872527367565742846794400742496612373546324636790074390210279796257245542424516667487769329520314309903989202276979902931238521611708359168164669648418493377023077359560471939365596832316153965260566344502770643316256611314056417756959202983556422898970061737814613159485232933782806456833684108772462010689197572666854713543634899382003831965176253130887777787797349651969122134678274605670915002960683853661444629583250818856382290619068095528242891986606854955773871873974665216147083895519353430005999586703308450914658451863822379324108776732453749361609518181234947681721031185884178569328706609530399787057905816993208485088551384165479958187769025460410539479873600052194235187442597186298132348467878642157836170674247612250407011457948704535900655379115933237021364263392385270097991772242672466108918289748810900519235353250407641803721783397947118801441260663324750609805760418387362018397174947243848682129807467078205641788136763457967755687778325320793503773460774842228241970759254237126363377120749803797429298478938182544354036846249676153893091656197439035330995627097772039325893957282534634498376499449193339028507201923078826707437609172044488329693088742673819488766388926536060109216795626983236832171390318742662304271683664038498369328583341568118680038502453253092370091046380424387549207261751723398381784536929927184432213737690632917741363366624455108015583158204531609219356097109414635241680112973507430660012458009536371552069969194994054745855772002642696950688389215162637651254941685744572604998503200629368727705556715118026855021976266076245980295685839248549662885379669214888588822273997839304485692882736384406481711732517980664412870714557324925537335027678269106475061447658432119000882838299811009028385802697542940877494686467756781923687564962756898742400043560838837695937327748370627493527760183688243433815166407150707234690354911274630718154554381626663733121919023048309757051721233396565784075868332205532147928127903069158647691885735336720383114339758347978140669475474781097377568972850222061295711482398823793669269418458782726683452433532791576194544460256102155346451451598444178982879391992560381059056014812517886)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1161407129260459251955549687457698212751037063381666353,3822963164830141073468485225049,275031392030342066532606978895558455069223854005372482066254588226024190986853,393313155667875584531124718029822497488076449025034126723584838308,577186689631671307924128450328029546367754,3822882158535977461900843895581,1580853318687230999351835127491161137168230934705593606836942218446483931738829504034143161169,86236938034092595374215893621258672545619308137361,492052670325203072406694147036823736530432290252701918933834484631,7160381948462264914818832279047353474695171216101576231833,653421242803839160090889090640882869685150,10393056571445457335245799613084334618655050657,304685466359021730514193318,290176585582145508414213032,25800502713836938029812494896679850,3936558699233706246923947158535037538237337368513895977840713427798959,5230636142271073766626716392831230264917358871569166907078149098654646,2545504568762881039713123421112,16593061266869483604932888209798622722035174331,275661653282441019546586069,3222103658111242840909448304866119940371536623163243499800646299896798,1002341072444370337261847121038625825221264924087493716213386517291605483356161517785071176685,406487637812435715862864258097129835172350634449485990639698136063]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 41305404262214572040880857105048385753188729269819813975347597172246553512761348808602880984272463279576863970275079507012488632573310712747956425791611370812068370700590752284395124590104189639021477913711926357587508440202481486576335102480918661375803198440189068561957040600496864441400188316631701181848694897348641902411670166720720942044324644702304179412834507587389263926776429814434879051117304838416379599884324187494236357448646461272544403885956983512974426371288648162246495778570180303746983024107482370224051868849005658160146899328558227722733243735298159778622153876070208943318088580241941814417063560726387469673206364336933663319918048527426423581134116571055398947815239943535981836953808214350840944683272343419096798847960961290290386644602335823867264534316837633296003407267687517590394212437332036492891396257345116647979773859858379375891530770397755276655350080275893661306496760950768272382171816919206741441990898652693643197062023437756852102563164238896194902086423163889399948851664083332427721530632128796167906684117324802344026821331232464561370038949275976657794651215728801358798808221197717154514196736013969456302349138314242570577402271902399394024834963448525480225774403827790128704328292859498364664328845911561277821524133026671301252333407001734197439680246605542344572883950139225280682167907770431475927090377315159275396614089774796573695506747170740039912613343773497734419409090142739581919956196669714833745968169734897356524660318156850061401380572555842551809286578603422986532553227104792773672415592401763874917733534882861084816004812002761923358560677914934237212711154795823693922229754055155736650079799926135674782310221569310012082285586343773964749782351942304079117960525264157531581867912615904875862061677423143619127096671533948886982776098205436929803795859735849647664888622336153529317673913772948833039180754546280735128641306044439587211125357871071562431293822265577369592580197700614762883322969679434555634912914403644126156498520787508907898615115827313584640311321798038365912365627836852715333699268521756808755107900896554820189585834113566544733765613603963990849324314379236567495584347696855774880949332753025007686729544957034420415874340345888687030246293617397883973864698107801470135150390395276457317048007772172232147793547988755623934363616588863724478002658397543327666252847215065028512596432856569220382028710810263308387578288414850841302841351255105308510027927753100208768259420836930264880560726960501256894503751282942939744509018422347632703832582108667383459446130252685999351253109539562362539298906588103603662047602992765926224228085477033069263022621968291834657807591445485444598632837309017566306920095109899159787461990619808819003781566772911461716367920215442880254670799156765773952060018705305748254241593085)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1808389306696131080525450874348305620586552250967293832126809415826663491225472171,2377131425383591443413914242220,620745494623781908017433379627747075247278,36158590867989006241088,27058067783067881248741042963479016185029028827037071800221832292935617873,5738351814047383133285090571805959540473996162670870613330,620742832597630669082541921043231653580122,7945043610627757006550776545940709664288588370144099781979,874069693570552215074894981251422090492925265787964873,29694725349282662428428952717970890,68333007415895656026017718255406277548201660861931,256550253015164507138191456315062177262,7359970114161000975850354306037402381637996022,28721050848480724548909243307216375,28190030077195246489081,4585750501384333018440803515992374727024543558918845189631]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 27791277884779736737210036563643082671482972753717433360181733146739299718134806599890681866439440485901039813941368138547585469770248177729337158068430425452420748516500195228140943183634777354629543722825143752317899996821137933003727173910910912842882102836568174892280648681694279568997699365735685973488015404378636062325986743756990419161127336215200559480937437274803708766097013773074403758324013038820091441846324038755087525949523826325202818332307054185025893416905834044581035847743227093121424883546890500012496680221229338663677960607110058999960076958464957461482439303529748561154174304422581933551222517039327302246870318822090988892880997717218262788324838767094989491965768541407615877488082003032184913711993050117694348562956113166746356168840089444474297653179732433857168098713770638802545953949294904939530731331457498474562243931232224814265179378857933196426348426690095716091909138216204428219304633606022098211427348463476021176692943438063962737626014041311124980041956072563142655273136356375813161252432502834417890991388318487545327675045795743794351986426673739447285893188510841630055981931899425345701614806563172347496335180907979231110472486265946018126248656190169574374764762846086077828699013109906622866388800730075419234409620926266443119450374761690784425060754814477308119975639908003668091428048179796566634476167795997489380400018652428761234643374832245223853004258383852584840462198683021075128444333681167629013223273076911044660009946522792840188947011453216381874870328602988519879768175618830053769663003916128150968873055084582436289819769211389546676371399466259671222565196686466176650293560419579838423786039591598995060639000757708349462244328521808793022513479932890212299449077665212982227952256779205475357169411169974724191257417465905924741130579620411596631562792966788658061643261469201579078986646593300481763367394296774490339731914683001219300517724075889050252133300273359948634532167691664457589090023889719925840712720862794343618656782691274542207151648252601111264152833296820363816865116442110206753053625527495012213693317830786263896666061201716004481294189714523538343534538364017926460546688142555319672667797758549474224388399231831653884834084258142184262024418657081152644944338217158355967856767993443712925618249496161661296516853598774377729338428139569933182034899524301228980457851136896262414735338552568257008186480276793825166147410380013615999643802926651397504890169147014228966768047661099040389700166069516245513633119565180992938001468274605614426192839746378747303412771600383279949229877255459512610825757935319219464383756008209566278989354320392952556255357362093380092288849159384565487228216736711645385828396222112349973231464868293308652805027247596177051826597813)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [47611253243381212410487697590695349607718512882944347754024464,3505987652402432195911771835921,4269863264768642747,3208546336823432580218302918674465586165454229175063200712570758713071,19797999001068951329547232742657791,686083697486815658125580708948123398459137,401540678454658233563827081830348502107290149979573908612128657203,5983422375539589921959797646484902672081261359026533519249,403196629629688284713709708000795694228866354948432345476825829271,403196830496943809049056516205374927740645417805279218049157910429,202063426606808986057456325711746224033,403186183011982432761335304702082333709287850337492410399721738173,19879138543003871951914876933754830,6007942304193399253639698979775539393883132602588023967707,4995922319131384192462914797183565971975262172,19473014903357716342539127767846877,49218338428163847730293332193138648995537041173310897486254061,403196829270773772980481513106079696853099124576328339492471787518,3822882158535977461900843896831]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1810119342213928496593966944413449848716386822939616952373330411542667034190011979835822375679815228385344862849581365794092371225205413152575036957311680134562209524817753385568334804376634709543661624902784605843472061002000684059635546764244769545098553986987018056418427436299042904076918516012657023763354580717841573801051695808901329171414654267632364709907380384696058367356245027216619737408855147910120730721914064133079063762053602216562614821103909656556341256074569937958712586829665501256321372612118468133418289126164900049545835565485329087847341477503056375642536632437305388034950013908997374622500427020348349704718797085038139212350206780681414528067523842399395994334960304442720865760648881771550317590262323647074939846551812461295766183442215535910185898839149763571389920284197183161498119094108859852018534639663650254669741251307320611487721997646158013574939430328410265717240803571864548762835351552110902093786616198774828412971239804738429999659061923713152302481074113796325686149259953659033713477018391319789902338199519568722385601931344904153053379394828672703595097587274228852474712210829955090295827848757055057528204712139479233486849993413168975047462223043861719136288981199347426168549152472015752606193526572915658351173512113226934562484336019852574398179185182871501551462467678675338643184499917517170180349210865707911138472168288822702630335692208568926093253365539762540334578863067087839520298370540335980183388064220135962071912131252797474414750506503317289005650069111666579992081890402536922621406475559240262660059273351878029363315845072410042843900824291495139231465682362772673883169291357158888751763082466834708535940053897099426787168900232476599177374727181029983036251776518527714361293941829620154861754199643686926272155381488488331530352409318860678301262800606730099927534440502746146604821386315137887946545408524335794885592864228219916923211719564642614069254706049111924061550334381740850011874376811779403818039110153346010724479652791030567000817673224143103299758798768399634608006570809649126292484352782399996915171465310080299537041479423483142899719174339233588409286932484987299854104298582782828514395956470702557559473103024947293952249994419275203174285370061558374440521824521148862611121265051452777983384681546435563468916214322925547806745866177019606872129292269581541703852109024824827316723923516787272320991396858612341361852070687878774087951544469441614151492657067426646839178628322938457104512763715140135434121557359937401751087654101280643652190701448378597050400017292928851541311159131090368024615129190918717297143248122341708913472095940026949274287064253634032857732045357572636943595413525899189740299162444624818707355551300755333749736487567526593522)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [68330420474975542400142809741961155922855853248601,68333007709903609054650218824519718523983368507581,68333007704459091183915203409105724805075077124377,4585750501384333018468717628501643408516713354990113214748,208084562624748206251085713544050643140070756830122332449112531357439155720537,559783999427455093782573642871124922944200901279306236,93912587238271807799193945024147840765340595737087]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 62436640773608641906761657870786352474097947181075476414411652115869579218264359297550184135285338736083942023731856380458764805650502291392806640238473414019324106172373320711784935339003092412922942691435135181735061674746058858111399513734138139826140569963851766677026332374732354279408751716109940579721421898693490846051885633952927537142045696480737837535095154037143898394405111875851628857692041230096428115382089921514174956445951526913510385060601942297965092491174690318193183010548679954170688705668079143102245048051178322736953608169095193593692014607947277082178618001268498047936541330427580742788747368937164572765125372689155252791072914319326793354924166977233179771517053788478601957584213503415906113957999076745614329519782545218430444639865813760154634332405738801870556706966350987631006505106660528252815207943494957021028232915325924199528599940498419715257564390382108165177294908825825502777370326203616113758081257986148344493795715813061239952893829431237192040692153986430937964315377386743919213603684182726032974715668306129634581594965895758564670427882298075531625370103431148481050875302561002858231466124314071462240428004355775066913998545142077907489737062979111160022339268884370331170728842649792906839915160659941254346843143406561350804963962269882721983147894748437190734538140876531486215083346871222912200149197974728665641919304437722171330867916570137050778630132402042799429764032834861151513733756863041309790700949925067771891793994604529554082329952724444683384014753924421626413059017193089113686411534360356649946600198825497649645373341302782945200684997133594054165045820183948314889505526363212362754838703682591276587126220515698360182164764061234083561098716916197926081217323589955889761852798453389773571976827009528676833874170895414750246470383643981117789035638766741127298059266380204621449364153823893074468134279549700850493730197694270235281888881313488157889371411210206002145286821926877622839514354836165273254645036609223338245160821045320407949007298218374394601628059222464469931425524927528896063723422395628955329965402226743135192463727899118112096589939943833972409277275292850859684625432242959022881145031401853077093698351008481092886175187061655692605209951564276296320383090611024636741851502434649537591653656264341715338398641660087518021210732771843331513913815048446899532020329872905645488787906714269240759076984726556962741761321334560133086817824899749122146695220530051752058666664648450011831445920637922352918060408588808314743712332072109072423890868945790136707651889724845125002700000170953820218064257309232192791017699382871711186497469782699571053164178926476501586915931242970281032980030643166913377386702858718707410497448550410604909644)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [8341431569323200198488490997974385919288103728,290176585582277484705272625,37340479560588304372531,874069695666822291650886016303232898991558422098563892,7160516640455480962227415348704480406260671963078911546166,7160378929729963974567943123254248737314802990435679818551,7160381948464361266536594854128111145735168043306121909048,2951377206582420273278690448185,4585561930770022376505789223119908417261540998144455824198,77942306929435991286076851823976609318715311119098691878867795,22585927154022867334879152894381134272781864093151625958854308413116532935867167363942,8341431569322875244175101858869623569137226657,5713703158883149244816506623156785920069550018460299514801,158861975538301123053211411543847654327,3936568573667120974847745220900533086390164694424873335480664239330236,179464684914691975554412646219634660293,47610223427329472451819584793097002186580868367260746590147536,4269863267989869521,34978719823204457108435,559783999471740795493097581308138191326328971835167714,14571780648504376200577172344412534372234932016680087286653370159225119779485720466423,10170158049699274040371340194371941786119033855]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 41271547092586528496037606226818803727097574827968580849358219200654770005971406515645455323383149271294998094254565144592516793954983528648404389858932375639303011663815388055198157319778498632567920799959918744087582485423254394626636402222368862130109379761171581892521768738490685028504373985240980909766314317859547619658810464240360366241153470861277638632034541947612817494944282621248328627514979722806285560158382992475183143505753704503552753499343271221528755304481386392899169458968399180709176883753366710130722822816813600641212588506843248120193272244791672306487654843042260160959701770868258513441904078803088724131739628218248898070971528574589372426065249016630195402169786007549104356109727915373492297417677242518199175454706161406032530077094198582243900961776048802921742771570757999978434026135350041525197878869480234282651916455849079129761952500735055383946465399960987808997102315662979604104905708539177449794228713028770796755822908276290221269980204051549410196073967356895047458700503401030853305190100399944883229955955068524441317077570897697158586709465143185125039651512110630670882101734027619877886492083473874793995729291329559040598596353341668787386217563618298923239561099907617335184683219325785037951285244362726314043240447122404962330626303132828326136204831311992771805992055630765515613744705809467466602754205537139269681044364170962014004313742213589147798976918504053255928530174861795762715018948872303567860059882434338719476199116077935123669814130517624863085858054501818404929311512570957611387680505705120665182016158161779840221160297387898600860562540572969185218682346928716703606352455999936304275359619892553575448182336993160457832357102067570984159677360250591074212464609402943846542535820738053491515696891320442090117922562747221891568478808137344529040907653137567385562604995588467188049749734887486060175635092417339897868402565277954956300841271955191241484601917772024296053963492832249171826964881314609909037029394061870142282863936822916999984107228305956897640973562473725233615952246185728731111526639581665866353243663083974391793119811431366317305647993368169193031386628791390247375774049031103405958640731502764950047156117686270944752318662680254819899076887802658409265735736930238072915852356437841794960909529209534254582781390423711182430619059601163035024647843223621908138047962312673816568766395348774940076212375276514017996643906975492342576814974243745112374613159290800507854444627018488001928491950650268864622044208464804117733596062627695027209102707170144058544272838853391157636461451057302711548351990067545553565852819288269284409696991325576587527648925911318605839676677355642652914582159139558014446787893702445712288989197200963156187362597474754114971677741418612)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1018241158364608794454968488622748409746589,4197744089489626304,34387919741636398404802,577186689631671306714759890830232616391879,168166246584135886601262412845383275725,17306690520512781600532459644576149133025629396,3249050431903530489314419853035425365046262577050556353082691288257755,4585756508887080897866946388849509121086125608269120755057,307744307339467773570153299354777166106541883257197665679548044660,155535335379217853321027224708639544701,1241478360202122751245522261738661657105792,394968703882407131959104447826258014977253987614762845497991583126,3235583622204679224988154606734695240400586348551276086775835227542966,5885477358396637271366907492069195971835236755739929662910,2668066872259153057570423290372357778722426497384939828252472993950113431319434740,217135457664379282316859094892332189652057347925715067290406215130565805561343]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 47702240966292677631218618640394387401994581745501765396303877923210022214690712074531834836492375826101795608072071994436894448606739517138537450564486096484548224302981643756299306832214861033213846573608363365338462969524801480348842309543862553001880546935204345537996729709083837631558204645539421643862758981920698132733604386308823016043605364598078386462216884279023881264991644069460998301836943135843267568161485295083742751884762211142469184389783804619589919963146301119709027111145888026515485300551632607154628320281165436141763453156925562778586188393180734238561753841045827647924151737727489408386463764795173533611433127491708706833937098370510687357918710370183488264011935426216164640098984003509584753021785196088172866360426435659229243889035266327163354791497553293440461565014186924013348743126951470417356697370342939138270620748040483560510271381387128480511801406801778366715912397455742379702149873242983718477513659520081201098673944106868175123510982346055146417047581613096449745057984209148768586930821022781407031961490585550259145091976421274499069251352643012257551393301231711470574403593335131793251029431705556013711232685352597575136461166888952112022634073724471857852116859003983794661108147653283294831599673780940354961019389621943652356088563063087121601466122805156328164517927321343693718760209991811663812727620814093972025876103750856916070547764732257752858010156476691872150412665086674204417892074110956254615602425109704808712544868235880330865835262801096061062210747549101531746703727525606657216478861145995038393701071668092706206433898399390079527374481235760166147180699745710160193292437491105866953022814385153529386916514488490263634288315916884732898931670081676667411801592288289745636350124339490133951610072110385295028085117271721352009006423605639582325703029548813017530272470840525563677898566535096815734491605373413773019705923816578677183706203077697996978413549418126017863318025086537023833888397289887794368052249469792235349101039675820738351354811796196524746683690392989433419902414670565933137861076179115385737128960472264926538270715754891260798377449164101486979206157343896472943078980111623134532874734654955411607104906207195925747779153291134688180497461914229430615594788887874924137753182766366169685575376540774805116467092592754117387476556033561170991698613690071022985145486906974581377968795866148034119746333392141501280469408603693338299404465663645522959735648864556990042473642154405027242404869446340809220643934721967942608788765796814693004664924994328673693512434840189594303842145636178375193705686950624099508983352951266077240994864043359629961690691618130605750092029508177069217402431965142645041720565567348973314016205950577356625660412133417804642710807326173685851556369049469062354441)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [25180118695795928012441394961682461618655468166228723957527545132695639619,34387919741640693438021,126832786363318031767461125090483887233344987659328045113071510822374743862138033079015204,5910012251730685518602499936581933584186439523418117461803,559784729910349028165533646984880486004329084539328426,37566517311823500789391232470624335824464185417246661840951232,278078619405901543845844929,159522532489706910156800034765010294729,20528175592285497824392820529059786,87700357617229521025790219751987123613296700512211,276869693658353306413815766,214005551038392589060593626,721434484819728118020036635574664698710317460726437859,19472866352978971186327914584233957,192975987144479206092331540657113112594564090694616260570702816080680089397230118935681022,2521041365724919992106133374601985597148942728894180812954718840248319]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 468597618745031708683756436600036103989192368123576835913113560808450138499739150139271811256576973921988868995625283688331616729678941972327160570640472645104307637070457916636605512928879817462681631205106565913916778166038295065203817970636176382470396198870471797654233368457519388718594964100096869607088460218151590755368957647940718158526766215024323081686056833681075617865740717122294709506863124123492282239064640400258868270692665766273618900682103998595317520443241912869076835083831656363329156086945059402265595118869627085903165166183105509997574913489008847847361042272140401970193647391755477450361142510122606664046420639137061867222544231111208199645831971943857047805001366189447054032619264439227527881101506962544185759301166442290039844935612775004590849150467142399024327226268849256578749036846855425607058999749195898066014509223680823772201043716894671584393290178089678782874567852195436269708987912384212233867753200087571970203845266285437133806287523037894110582933375432270759699153227672871025856174428008429267219789347591035108181428224545557169479787447936908960515939413578247390401267263105683404320278107790907941137673562208555126172218689353213557181335357386273148545652881384669942425510438995305301986353317794328842952223022181489847030968942279159959113000384025501426853506204846417572922384123268552484988718502282673620425750412507140227594253553611812288322372057506349667201965894688728193868867818021580594973226752363086531362144265406576453097108949901581850597382862080392578969544978283145325310481941480204676810322608375550238636231551264719025960560997830138949061536615040948385008400792559910692400639528020202947086242956801565048763817529056290000596932924615327018988759872910665203551242429808084360294839552366046527573606420715517326499851942196915926808047509356495958966462816775873674813923989984309060850381623420279229503375243100497592911892248661680493473196815960069056102152492345208784262884018077274920570882849938451384720971250412130875744184024968419346665528058121407368224239856970052019924839371890088402509914729270809248638417779870860962138332567592135002543161109160676852085389584589930824778232806481833662722437905063461272121114319505467682156075063619809835434024187226759596429852648175110730321779664214083951483613319803434571023071664272227751051970502055076302631276951032978332518020725386698124353014725041807136094836027716042063147626683804760112831718075424674501059436788867512593807278984175993839020657876048528894472399619524740834616445664230880833771577142712960703553329538199481419811730197436207037506090261853488105206561930062957828597543447395975626755325265428845598221503820976379970898333259840168989869357888181664337356944021527561034421471368676007264041401826437952)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3451274724721221513347691349859020467144462685653239931802069047138556,286541542846814190713559300,296215901279343908645591308,1960152059466109557670251157799530032027924,210377888045741373277296917,1778780912818617297315993129518433882078721813877360708659678510090624960863361327,559784727501835879617001937606530428595992592145144279,214005550948184240961280479,26174576837647984577131777338011969578913607083267089220414375721666042341,217136341869791266086304054846839972284405546409784371279538085381493199395327]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 52848018764382158106214911720401723582581472436680184612812647651872377234151022831964029568491738543517291359953678061323104924320898391444376814345135392340669836409800477974797509516852950302545384681697945184297430579437662029781341722293692591182125041627446317653004755075182955487409480195739565924581516247927074643156937633939931185149585738612423064060452791576965460859474946389832001389030388357325388151465767607335465919034249649043369856012714896845137114537964921094657281034955617426705252586321153587145315271396579913157320224739513771888312760958597275039439068420292382076063537205474674331766228940241714992830145508109628065101741699827727832107845391403184575641178195043483982168918085844430625577488522618890926496101662544080806528286834416741127791634406395234417400553613915343873998462083048345207833704500369421039064248160093288042199951468291229490867322411365284378585210887425197388291023818564265126206021421633674371498504708160861111788336921671846616223840100142334713359698845728385161688849980011546115454368137201027502509391900155211293331140650863375694190100305702329308315966476540789928311761128743105976784231375221118443806418896915651832835104561288944968525845678747287466660667006986943109358342907253973092035938547861424487691470202990335895617554897455215782564826760891716484427177107826089544468144539677428011121989219803816415239444338802755841995758769937551059605111904801548504407039107327647215435249378326675891887049684097931887150566647233490096299612567364322684276471243283110437482966792219799896279005862249459300671550449923234106062104397383035232534532822996908780125767686351832602756508835133658966774961723888057965465373744506297892177553965662429490688243916982620320177613695778021749931816281229120956246508573907127722116845060329138140238661594397690470861089958443450604125317895265801402475649982374468054840151539270998193443858865121815894717241437655030332295933897869460478709801081261028948058987047900677362501378314468201116624116179349166026066270497133389447036995127966304189183867632220604100935093995252063468578391211383106691776841861106624926748814508594478078465808993400651218367020525104366161960634316877707671435460474588511036785874273038378170855597130130940872142282228916483611353339020013028201406838097221114158650223226578940515123900244077247241668331138539686041169099214675330200985904053887809164327288553518101288974837221760165270153243746394466341724788749536230769371667062135237099905865622509445538023963194777620794800397155686473153661725237893244250226220616949244179743841122598814524664912399133639349341996705992638815588428137398531530518160168176171965306840867727333502493954105999172360477928498662957619260972)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [68333096618873788528462816396872974391755923479116,2521015032026910453446044335110512714783916147669546348252720233929362,68333096618878443990503961772088723852238105303749,220755176009741156208144362784846927903912743752772261358058171704160056203991,228512365599742365335182140,16057565671146612885349941304738898972859718465,68333096618876450148510284398279368141647684787131,3195064717985079238802762709097210058738970692275160826170686012873676,3585247978536033229,68698918397010795772287393070352195014011568479229,3441165780905188350,20690434871532562772834090239876095]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 12256601707060345144116696937922516303955964756157615740837574186966800706812129623665187555313861899411003875880871226162669927799495199476760360636561555002061813154642220681619051715755799657775054558079611899600106385189914102692894106457177731458187656912689278422325538131510378541591362162458310351451082665674177933691139970163956706480312388338105875204965507003645558415068207073918772059521141440292124669028546345089322630767640238413525854205097083132712634053202726186268729311632384693825088758801030054691689655587941408390896469627023032138781904923761956786445147920986280048447745900371004006858691101340512350472859765815120826078635120841319411936581749347967672577843824072951713719152450620708543534977330701099857334727783510517086206085337682102168975493941723982544644555107913150839953457725823244478448252172610381889249365793888320285960177102585437097811438456971440124109906705191814436515065838675799725766435570267265377614453173165729835153171823308646968735452742188696315728136474334644352081678048483849932648635040955608709330223004743887546678202163932353897906430508702253148335980261496135303697296794707465707444637252159410389105058448736877183051774057431752100763959617357059325347607698563664115853682750508034553294831048477804391427818691924250614135351589140793742739463160185808221702597332545272953545102516917495035958860740572725771368304892450300855210269109052669742155769895264807876141672404034011585218362137435653753278238950451946361441188881041700552638107865855149778108300346632993327545076231386931511659603746273948864708924613158539249697942900105016285954699374694053548443464170326062160298623150208615175422360380298751175637823932561351186047549607417379712643673744413011407930695327733670087343433456095743899811058988387937926741425062049758468168957761077987583943242397903352869556990349116483634329339057107074381724279872244326715696151460243745185362844923409568577034403038950084757542846573250935453514068421646201526580321247150342884078875896796823047267205791128790523937717740656056156624249789385631831823450711902452043593875510622730363000380666401443293705707565360471299771823943010424394735985603332779490941654555923556640027128353654937441962271363103838397577650774614558516356976535189256688143346574469925522235869489621969529705159943464205712238980708185486724538447550497401011433350533580420600975593738873101713762660855722385678602987300526188163906172197381898689544050827074559686442767949541017253254286405922262059347784943202946090186192976548005416225814286437899405363951969634220937564098478760444903155754428743106458187963953183333753771490123152923851738149782289662438860468803762886314232892732974541466562518517072148320604806351208731118047992175643508128509928)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [620713589257185039024618946954182099426350,5860972411230691527305865310306860115034018521450383891521,47611253387060340733603162900094052121928090684008479464840262,1077623993216771958333361452033466234304822810552589415,1018199286871009425728192859792062416116994,214005255367933490402614539,5591109502292591856614263594101828212273074600515558530348,5713825884832423269344346364469319149194111113808749616430,239280430641204768841335005815197949239,6571900636555671645542724486650757571887639113676328492344,697488876618262008081437343300415863318739625546308934,565769579070617589874303515314299081527247005144931675,288967659168000770025151844,2426638141161691225218866044262,706453727661617099474474335971804616623094701458939389,3921962100788678877941412748799]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 717656259470999931413153686736022850519986331490616220084521511066864464226601231156850311937781970933539737940693680070982135970866251418945146845453064875948973753304766212572611327648179033043001477852637286453795065849550270968844932794360803511874267118120700871058473677697409936660502145543640744910984150541147754376772268041216050498764652619934743246937674366867805450356259211186956056343109028287755708248769100516969358377312012935337248313411878263917638855145094421351499850820673757905683910396837199771978667487771948577028514761277841724949297419761341280726113975980540925259058076835246268181853139062008326854998585256197920323521784836558081265374485036489924945058970771238862739657533621259184993465256198668747443601415571210303846935190024125113308040331129191890118667991283035302198063007793121405395533079947567275715872397662171059337534794943851790869529150211383898496841260340160402704127500398492142151445516193084484325398445952590895305807543924998097418464942550258885179318564861098884763556507648003172614412177297693603826941030340763018349476122574777216063831291826463399818570501539387201869031446129857228970400145274998845103379421561603636607807767843196446102233422348658611170112501338366236586490386553894416832876020469394083987930491707164307012235133833265442214094487023899396799885396998350264690145713658918605291710448802519195522793607551411492789163076806156255752232056750865178585936257457721108815655390090802733298562037496745607496033788486381637092202114245841290403100205650983938501572405699316577121084744102648236916214084217384119780208386509293200459579085865944444067906744122780883978833241677579305806390641523745237096805105858410925827564884604214990960282167955389743523942516721412870176961537392639182433695232424216770905878257581571958480115017445390225105080206625845749181606881116181940471289210483945605776307550294367814010969408100557883767933700089658696234159641097933116471202297541742668508917762476189225685972574700868984795433582952604654713066878336131492006991999516363006716901608965264010172051071299419678072317894341187037009279032767644480375712334891749174305828819595406332219620299221119402599805830554999717507090338592385791978559662107882848012098318467927422786860356893137533178625558087585322603727402914363100666670946804164384928311019371571596855918338404807867101459251506147979285017778038352666777619014046522788774799370313064502131430768162176141517142723210983021564373100533222549313990601885205009673759182199950620321626606411244751012047666642187680056768998413052729917644475640897043380176048018888512462688040924857715931617599617001962738884593276255261032530123034253893430909869633684040158151166100401130417803535947059799618483259076553336669428328177565560611364873282000195689109)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [129351325532930389502387648929028153771181575593492,16227888790322041605967730433220117,35569520102706621439626,706453727661649766581698746064297100585408151207239430,35274372338281670106889,3423015024702512999,706453727661323090857156659892166705798948942743035824,133741941028757307113341654868523321543571284385720,34388136041979042783169,34387109093712060669892,5787268937001558743966944517635798491790122800566736478164,115888335748041230951422833078790817571492675766790709734834253873454666491056238241210367]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 10853217617185805869956104799201741015940752819258190797604035930358911739316301785557019585114279611059570622822370927505510477489744713503028920085060177654718124003934287466769984130425022679328598732851459035070921877734978540595601862135412279633724045778045712554726386882325244084814409000148195543285073246792071636930760014627515640766053291364267094826128724233625953979611837595575585669124813044490125147078516046443102470156013974267214173977824894770299692148009489795226489986918523524513083946168442002840944810302834255691420094837050952446070645993593174980876215948024163826697526017835658779606170912111463628528017060503092015938253095147385450917559293297857835809362432588859936247004340990816914409971893753729562981495793386372389769981846514820231217975440749017542764448843154178288381899869904355605466751984688800232185308938163356192446455510742142591761462133596657668675084482807636272372766767426955216588697537884463930376237403337485774406326737098021869497135434759160997327408423813354374327432584282190787554296031484517293073608501936106700404593008759905101889198168437863006398112455260217294175852935661553526558153994282544056143901749973408667438748216055074711682165185397449540051744105242251690186841636991427342248904938120580354925193540155274895376425253988396003627197140081704938490913272872205517048648672859750323647658267067848115922503060691852385580257949164544998374258803685491648126043403550055059186440558223132366360240980816210604739667272659203323286203910644415497437242776500187990619894902341340269127642947505762858975605883520168133725263242355720958368324233032091531915532411663469487065437798373121736378951149788602172604490854447869140088271061767885032754783438682074174511997595146970095945147227636538253266961887667900017371873579877489760889309702685277891050755224455610225902938106485195635860940292359973049184916070480244865387443475976706584223327704774402977299016927922022854110450569901382351683293325498015504591968995760402696796532470896324995516644913580481058703893211503762477766535939714801941089386494063872631651111223890716363773994662722142291219353229762053304265208454176569697693827768020655810360363134630605155646041098799674854181284179541022490929910505957596485616028788166285780634874019187992438658124983532060507385118393189039260814637668942228602807582261794616052616788331456309234203808995703628738500463175993834648084195776697368569324928264789319468572218639061097435198553834361819968132863098904193217847025320232903644219212660367937926893893994768438777156689844059140986408581421992378063389859490467466735568386596388437283866189366968380519809419123780030812199131425457089136632520552724391485808388963756112770448439720840715149306897)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3531053024898441233,390022146602452641364064668271036945538357294115070860917051973791,182042161967175204959981659956571628729267875662220843010088232133066039001975127776911545,290177175878039457922244835,360671224193443,8430699884331446556926229699884843914657751487,307735266841587508000693123357118676250048473077743047049037963715,281713366380624823589200327,577188685339676381812833601395607242006984,4585561930039271623183193411844570512675676499948372976073,86236937691081319483232970485872984855234444747210,4585741541648812970310759948289474869962933134633730269684,3451190793542204954884747233260871000939984381896005815317044187652607]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 91893634493092474795408545866651062833114708630848489239345314414920752310145625233406573579689582637484484446818242402612135168560228371614078505438165315975492854451322191837099515202467282012819732735639962737399235484453425204548204606000943995331004578551913434100923047590707599224562982232235229992117290794504161853039007692669094854922141550207157130883554153450848738820897664490079736270443178853993361404830259794834753320579631843885628159097299914080101673900649308202531814641957633099677879094847124909442980971854178010174236345728016092511189990537729495988799096723124825825971319559938829033132279899377781676549660581939918518070918158304583472653424393725383489414072978914292982039028100690932106087895583165959834792271889484965746022704201255252565006679544794373528156132502792969091136188996519503926972016658598382754677225046801175210626899082283713952883668070720053524031126570498130803784155220740540578261047189753961314966192880026271794756392899785007631735007346783408518703847818062965451797723388954114815640297820176257091177849559661191194342372467503246489094948941990294125014745629788107474249954160260525618789842053918254684745511822834316514109734723668692902164189003183670356719624513495498483374493576160354582374965737576807184944273647608708281879010943328251651142866762563523868732227617749287054682960042272280905021832414165211341972308749709597488932231197278635750672648090731773684637429810239498327992560823140276231328651163657658095874491732250471759961739450975463892064307110023849025168629128848653722466850646542482704440184650833412679951954450324277557528202165073786039434498085660906738994239407198134162673984992885569436307440428529944461488959820544395962916830364192264929751328323593846792583194000776851627868106470870543949207891383405543177438214867506427873195469890332293007844662508920290284805684614452557266438645943022609720506259569894737622731434845277212181710895342713230245194651352758431109555091251224227764915841672965537011305714114370881090664285732669264684821811330946508524274952991863126409711550200260538062301434618271100831549950087754698454853924844881463372322060279880354169974771101771600850513358014905758635036059605456898497586385523955063598663263490311911479024178043228668205509056081151130571350287569565299416006971894636912422308302630030586462559723407278683765491186908403197162683116635938506764457081279277955712313204130429591676128948568247491916433649738155406847356461796195233739386258318348218398366504356733917645627571031715323056942332605213297268103635699167019611335839400792789127337322533303509178730092549996346831588024702336980182771271776932126969430130988195208277093587767855615287737619969834715815649891440583624403504289754032588172009941831721367970257661529393905017163345)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1018199286871009425728192823763265397154635,288967658645543624120394574,32248154070979842005071445358674359503374048184395128396691285250026988371,9980170719442479000314504336335759750009848909834131563349,34979134416093675184982,61069555694110168870619807263670608598412596780915241137693531,33649401451544508097376,4305953654573228899,745379726797959038814624144907548414436019122548728690,5787397658030861321146469718927236933659108246747292590994,48212727060331525644096888891359469146460431742047300840809376,25401500297854239778353107717283293574772648351423788453393527755176633281,375213007566251166087526960307049598550904904898930970584177402820,42849115062531744608685661554915961225763454446404625259904492625505510345,3747032277394580426,5860963414956917286882797438126496579808965491080256775128,3222098721397709004703272486360637781113541847114576811430811592254440,68332516745052118391227381572192708996266478232553,1613525473129899191057500505907585561265741094074275677039916001409827182105503601677896541183]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1638856673929241013831392700106865364432696546807341509622368611551964037178703279744746036810118046711886541536440830871895087447757179206902406713367211390517469151428214153593298832370017049457701008922768866096256465209364943271967893888106607974064744516470947110371708500416870950581081360674880029656276676980198457266709108303834519182601501821855589565629908312606147567227675032074351288837219638867065477280959060397182801623933686161193505970731220216230682655334110808202540637319720604688958164994807400507104780839836796592742168372527802140521853969060733100442092736857876762319942283806191946101548149360778593185332809821239184365011982327772119601042496655307360250417152870090460720526546385412415221788667788640667455601989367379549914248104647045725820585520272977704497838027935865325495583414699351967031618750415336354292969963823583834138977904002453526179461205389613951214740652691850760856416401885196573526826840695446148351874151483581584561320747041263005740093459510183504088152049011334987278878692926493197243796090982851135178283163324207339717704029801166965918170947567455911392863830046116511563341464152134110599332758086786064324720972396926837902884875296973157450962379527374340888215618000464665890898968364475925184339486532226757228388385110282510038870178691774137291654127312892571866509577010375552489964588326618288164683008325955761379945203083434773920047829898192977543733772136847734751725998589845922502169900900085980527303270522410255927854334275423417349870153888698171995736152703935846210143336792053806783508188900640319750815716813636233743390738047531162043590364260237886082229931964632673367730957588001305927602205883610665903926531227363218385426090592319284559479568411506538745083407450403511349856328599933805604012083459816308979731047408053426772406793273783987745524972612833029861265875386559029638804209538308050664531472119022004334335247654659097281327744313041443937755245771744804717410239681323424676308176512528364580712418986835163208043998393174798682547735313068409803440893997903998683179640500134839151259500175661439132284247720489030409363917408663748245734349339594341500014891507462769176788282970838315977309196822746563508197938310816776964086438042612946043048290344062899415576472110867322885015648768380680641522075938017302542883540565723784080213703738272590248123582441747996356995550460324273798235683617192561715981722822408407735240607116512208196043361793738615922492510230833336911762398813659139530511562116861563342523855775992429116423987803934089967051456726671237945533441954772127229969235854177039274954886299104459805127414355993378561969720621918659139947331375914274612929542476918538873373911469610631275452929541498350169602218868465022218813550157032781913120318996770043647954865095645)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [620742832597630669082541812954640230343799,4305896479969010808,298639951835353019418535033,10348563971405080563050991555144497799916381534,87333063919079500079370171276997239286713809069502,559781804498577551367779531904451685143782205797131737,3141141531432025258593454020393202714160099681727922686967112760780274,396604164831740438592256464584450271980041647812348847349293082111]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1472044330781979110818082182202805844109868914921541488452854136041755676043061250819530137758492255572429326110672803253537906823015253614793806496374274052407030675540121628446214637328001507892438436330234388731919868269950535285462050409985570085776492659213949718444461987602637338393130177657742326775975154482018937457843673725332973046921805557389060915797339894512372550889877678395199705331694672505442612858639818380461272948642912725773010030376802736748492835581108907118099502501135578152251811074509545680496639303792127982588718799342693986305738879746912358571371072368474251352479635209867232462753654389917634356764640368000382295189744853379234788768952806626018574254850357320512503914834802043148513141667202886545155771482779834538390160393904196254118414453909466402158891417207236671455485188973785982515003252731010153395845160936446324396265923667344636189146357231338077761522252076091476690634266561071654489899196092628388303887892170990824958142264535223176416022339849096154729781177499146133995820193660316040457984820630417293593505070563129705825228391862961203621626346733225437439214076777671511667221647942145683302887926042099062231092336738520113819642155450166765543761696229158806501997867880435356438643986071064970194726619234975567809505583814542530253958140372704014966841802242058185607013419380066612964623370268065771689023686307301549374835334189105932393346610290767022740196914786849662845620560157281059778113117122485786865343061406711485678674816937898968796679998207439720295021261211432833097610187133735093278389961422130366016077846821239039611470304694867771798760328910001028040533719546285530340648696088337499410257897278071540610422480156317031523841412288305440533861080120966088559892157166976153361244579971491619479715601555522599813062164671138739313144044726991274996529421063650162103008666516047508485523413593212335711344226749521529622503549257954939397423476068902840077550813737063889881807849674735500034846845827815831324118490438418885811102333501949151725317630639877931521489815160828573361072380938587948995143866032938526958995515290715110200646254740056419462192332828303136150945772018038284724731136890436402043253923278920863534866589439101018578273440861053370699460877238517538899328116720143715866630972142337116952168994869907249640195231679161125265776514796139437981459348623157924729338539164221339076320163593072750499670674255609713960147827276995745308172347010644346878576091324777450900255039596905047211268447176382501572022899195598303528292828010247711403100188798748310840063050067617416020843651865468673548676704574262582175767395240533996750061749992540676788257878061994981436648883565120935785708415294824480134218781075319887073019346195066709720908410058421089074056441690722479891813420)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [86604365177361000766556861353996215480884480140818,34979242509050390734374,8341088558050716700002522199328862271839626815,709461132655845689215503058911304787140053694842889980,1018199286871425378418276635658061141468933,275664604040793704572053255,53837010014665889800181273158950386111904968006875320999438088,9514441763844401253291228637581468005938527705947162502983,290177175950103655205988168,2545500943018565977942140544841,215355787981646159299619481151480325967,9514447768427178770263687305648317085868521013908997367773,9514441763844401253291228637492336323109980326154425559024,6826177632311242080449796608592798284739805374572025468181928660090353194517535353218574823998182918679914495]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 21148563714152999963857836901458626860585082992234111174294265478814593635408238017345617669402699355725305646641930788660329133183782113835646988106020907241630584322819975708695446996426544591772060893471495641225730770904183892751524053190760725229285188864881682336965116505317715261590770692132499186268452118773437414163426847758740300021270383554609352727465610739925867963778090843207817361653296816967732160104272271162115562748276935854594101888444504366394338899198986944033272168172361561717424571603904956994939457862814714807459120614822606617080941676068546738021949721177886494903552202452008287316280107697041999813462032391475468262705673579167541999438656445979375532246856811740194216423222926630955357978595457619313826147123881041436272462344037233899619036535659641713418453643314610528193670407651749650425612805588980904984144094887172276435177333330238138143947362911929361267582773125553112790413184333449538604333126685343867851236281541458827159029225556022204561428454217855410254751695629665730631864275348839327493857745393535432047899385742637436717928441266863162444346564383994450306963844479735418602098208139670940756099011194351523678575063085705141487666988694440492497769437439908202585881310920467107929849687835323717107002640654516232289483024324358885325440208325450108869905111580645137323461456996737225689759602968739342421373945032494651531531395773282769743989359918056321167118779182389552001406261081508350114542347153782474152046193900683468384781988813514384599477807001078779004885396032440199468108714056702564602798220089388606774097557268861961580634359994760460339617432595482907164216848629132993560350812923212109883595572812816100124078832760555935510548967017539726386593746794359746214078924440633571959871166040947680621165370914508260344687055102987839553695684736340364673127723330209375400050487386108203514862967546522505894942600015964306344339723789706458534693448573060103776040559757257227137581338076936988333661100151538099549057120444396597202438267854756925079911644023110149433500120297074439632626991243729122285797177864023773567593283745707554457371333949326730793594440535722302886274335147426081875103762544816663208557856967634989288475308544560227755859487743127581034626163988985034480853565443291324082720416808368378606304276254790428031327585523085381895645993167844410724306718871763931551000343683233537792475212245089183006136277241653065071648622334425622509855483259723181056005337533029663326938540417725094373571490401944644540662124262950901837819453534899355734041287986723810348427596890211463481720663510688326485262103581288193002964446630268330167942252881308033658912675354340664352658408907062766159396568101495215351621301828081653114060705609952002335070356189)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [8341066783302709833354953971454005624059422785,6571900650441096936940606580267886215648039335014600763458,1312253098346626144309528163807212800796740,2674044787859041417347840829509,709462959532712647864855023623835418889834718547896472,5811920564493855437243763909996332849791906184815779735728,86602313432575497669302077431467099866783983823029,211367779475684548268345118127998593207,1320133604935331920885082401863142978818097344357313356790558847712069010122295232070812920016,217136562793136768465539005866180279550357171936927387978639444142672553666926,536499572391250727752468500206671314366659123395251313771792263588,6228777328812765129439178603280502817989300305456588351958,101717973350972217952331330746880717847587634724811013603387269371626108586492724649615399826325989860,604800260203103605382532911760538896999214927778653469494370358700350202445758556571745860117652178168309,3873832914156692798939699399496639453358795317888028847909520191703434523544843630649771508888079404719640540346788833791]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 914076250254438918030102964553991753812230770083955645901685230569291928460446904173725702597214068776970846506427669237462003295632959851752709100267228641841706193235741513175140912330340556602035792552389370690457440144648859420814611374767660281090728484335513455196760391865768538801616723723628287266937055038516579715821940965154620720758562355639849553579562693531971692685970893745351001885921461171559079533851636191888471159545335988193650713539750936532365136091109621864004013189807239276045758493775709198626752861935132430672525703241499128289551731234527057556578747882061401350586946360286773022822740038890997275758429948584371325737866757644359699434216548114956256218515845294595332946984426372769026204228741348392687440518234400364284862581232079279738001968095541753453560503461256365224049676883141603777014713790004873212113986983115271772812167787349623374067889733774916933441821043220845120166945945104292640596323749891382436554299314405265174224778736414452596728549279245175479967258098843030626875654443029378134202541934601795182031910703560206145828408507891642850000107977739984178782811945852822483619678002069630527253191996907828026652199802307539552394407649167229988405885183937169868501558058267917675044862993203326185733271175895620629080951811921329581696190555653657320716870846468329787465146947732802738020725526701801158868634341871262231856991793946065969647136699034110368023174232432269083410430315130123418322402209492229399262430483910560634250990645456092328665936835224018560928505372465864494537628167817678726095476004096948541775532576077255962842410025511094931985494189646397726846024332288510758832579148654713979971517699743485717240127324238916363803060162119939706518368017335602632149331909372310014901835985229690166237240683602245327967344785710111216533008082097362266565350986547167768594317324861037699924865622201167191037044964642600469610959245023390428301112626234494894639936127045240977215571247872831776804971960377799023026630872987665862592231262399436786391015659597751414851981625892234189061453150187476324230250265649681839058804427072745049616065266015316381596426643577153553127962866091062040271140147511079693011669704381652337887729976114898473994750093610934179712364533657022392704667530202315714303433713289665706781615845692886591543202785385470107655174725733963556494824942310063712084134958838806891049106045855085940523359875347703378460996725498228779393991936441323046125007791821841632785302680088284081964805888083766374662931088728160064851657187830339021574816048657210392473943527721085622642364816223106648409782325691506784209840912159536611507463911922968575888130662025217963212317956282920039106328719622826344246445482021757679566834682038953016728651043114063357)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3704224910375070578017262332488,2674044788302303707072154528330,1018196628821101807700192802607283992488725,25843212064034974376976656914352245008770658595851058186773460227669060390,2545494897946691990631124462375,20852694203979300787261166489594666,3936537307675466448193544074316238115649600592083827272376513194060591,34978161645170427620145,50624360299756910545520780379143704571396238398490485700389686,92085308800044459856966251978597728654447337499448,10393405013938419413630791208296500071546186607,697473530271245211262673276344496507456842810247048143,8680752233073592437029800786075367168335384310951781166041,3505990070696793282939150494682,3506143604275884340844338179035,286549068649995513611152350,4197814501456145375,47611253330186735356941716094175501596388964397032685726559215,26505901108804186151473370657287638891684385900343175236696938547222113270,5811920564491000729486926189284577746826115164595007220735]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 5710052988435685669785894511940941321310211526977830703027345157352275565452333652329263206032413968542694570111213276573951722677552380738373793742839458742698329954819513448427512255727105383139609862472925314807853739726755174002318830454372502935877635545670598034334660679976499330535868490044291068007436335406072692228151239359790455670773806860523550757580772219363114711515105603516731497392837032815322601620835498576849709777763841743412762835602558504781719687413273860118568473080689052762119751601927234277155927196282976831865790779228080043388377899438858907444515291808721538072472383324730034057700062501039874639177598860450035509090520059253166892226945367769957742277172425997386988345418473728732034415125818300507868424776736201409511142428874213023194694714476659142463123493221364298226947030737919760508322730676094356142152375025886491708997801178654590064101271159648617953375419305088322140539896925163717306656884833658447206224152202247732801874193182920619039974635765714382309225590993079680200014590495912703590702041516871762135412379046191399944438625578774105375320086763931853345657575698383836269391339708922460250180194601227523150019038599770698595931524692356331659529144575477024617095098724630648180966233804395927032064116704920396417581869362673134010901812129130634137861030733856041116206963229207939056640081782437959576864868918976953166118247412294804650281594595227482889642806456049867727935493670905641724857525437449099209289212003674383075309608811462372878713127408895336781939579417388679590358336896985747765008705406247133029345348604984213597976982790978170688551595849488514310363743355799440312840804222098125124802002611879776051278043949017070519993457736739487682022621810468582252962752377327960720913852642985493936367746109763885786962916531382216106404077903021629975201797771365281048286734095172937904692673280990220581137617608098610502411930504615866169739266619639178278319652663354617373346853389795555706169238014761699811270371791376031260932200716984857427255753520236358322555966480370299006993655556873300549278174990222584571645345057356163313536850966830430921478428306602730311009934833726305814394383783963890967669593700649769377801003833811229512261280623727286365444441120115501841389199329107030792550825998719028217325934019722154209555824479974301926643596724446207848651199547339126768169714555411978124573001736591110352034810737446061229413554240903230931504745544336410840075819411486198261266320620687941124488958595577498664642699816740559069157450582411466665132436923003980516089157416774514940734399552581046887616733976665741930320036511363063297497857344518496261587062812085448498988315781015563376860494085161926818234869727754789725913311812806875547005241558388647297455626608238067190885)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [85140811800647241533882231360865330086462913473586,275032717799286612556444171985178239669517909136549009504433462426932728786024,540991131610217,85140811441305070811640148826900032459711411612879,11107116064309073668768857905928516527709351122,5218951563149205129323192409437965144236977363,288968250022402627994053845,480534941868456833510788364470382552061195267781334554597803650269,39095427835647761449654817955336942913251627635662339861639513998018964705,697489242974985794652119346110595110484191949602647435,4772333502970627290749484185616085928462278441849261672684320702295444,8578300837263188230674103780822846376699693081668271181061127405471691677246041891185002081906175]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 25185015232108487080886125460694181669242814554706324836424688838812134143073619058041528235403530110491838663782167175648823206150176281106704208396595782570550527022265283827490127384860385252524530043765765090999049199273457266250235063087126476736851416770874877053637582566516108626605884062036095732595247392191394534625781024813000046685410442218464623318277720783529325011646450113882583777108920007880954848199352873682661267626100424815647255219533809245244314167809960898276148473654650436315840588264838324631622154981056838062357717860069391120874289865982132212863392069863688472854256902838194803356181530080380922499734500999493700772155569292222853119361826608946414827563533103517006597667022384598623071723574880141568859604659318998111457321943785963306127814355907322503966442945965305305965338821100288796763318666691078192021994493740258521969304551064783203714563676597271562952052833700853093451134230195705898634281620400603890697001816175954662682320648658741914005811277012624985867027721485812674741792707202668554898581326775862470969257597658464252902834894060554805260675913143378035187337403350040390052080922611696888102973074736284337655391192089123124351216090810747850232702262958625396914271918132420152685057174571597586652497486309748429314951212973736104351522799694737238899387240460141534621304642000826216318086337703808900117829467973864070900429751645155176125609496328196357284641821879995668388449641898944820921096432825681157290231251784587727586829997814376395006140080432200539731560428980174520738309197559486224572617171247447318971896173296258314478060167983754899187658309016673943862098974361277855476183515987209708690076815955014199686905054117061013669268714432100059557822221629727251873627825266270627204568075575398972855652465165813627368835478245137984364741164275626496044343197796697268085189844675873516050730836996666883458994303598595168118636934569067642116509339515951864486304825456554893255937406474626265934283960160289350322309367233349638080502626631192077811018793778949389326454262202127764002990972759056937058770466535115529925082693626582317711814289851505699630597988525992908734281683793592270624140277807582032368847166113281078726595355492520695710786097834531505203879974337808750054222580403711127860623887610497021436875271700351237585671858135073088528122000879213554030392279940141069918061998186533948034546778256728293475535999689149005759283278471299589385582932039127726985639871606916950575852241505281708546872536941097774505766311667694198435727379308003608349629595207001888430297903722456299301224558938316295245865406707821126983539839453595217941868410303503402409829876733615886443798579305127648836255179066557555244241767186766484919325539667245)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [10393165459143685401811541604846186571181026868,3154697200184630042259394252859229133203394626765103945429212186504821,5308181769191299666666197858163054652206313080,85140811767980134309472138867938627900845626453785,320273279386474311511268357803737832996213732585230916476567955200725221601051,383448765959439752274100058526462871960750425018959886168015204210,391676892353159391448593716939867533842445991133270360057398390683,3141212290337628128641424352053412993163035563362461829040096755806157,307733258291622846604469018080336922842429119432842358435841535950,566723505960694094383751109725374139300667976901617055689028387452970612403611475774487949487034564046840,5338704653068219187586054193969360858704661997350675606227138971398143]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 361340555269782699261752819240466520583261290550618807957006258233952764315392875209696753743065233511341083823052765877402900516851092255159208704504785083759291718917653851783605683280925319149081976179204452549270296997066818636775582712969218115244790563619497652739382367963696499008128822274134198687683239130190703754062337090036255528565123519068127090869730936622294460510547412817294165872346816505045893781236199201603315585518606928847371205564096366206747080927079178319741012138282453706859347214756308284554530879344095057514463346813852200712220909442619792687956826492201345863663620769621629443459696184929160750236290328000107129705914020459966307026562383931133927133019480365377372750359110961103213076729067381103650367340474711055102477997304973122057957251032057404752415674418443453027299290431490763586275302054969711206928426333653103113566605472531896395609295937995841863259054665946705220770924863244257432465968164551297960435296415451212529692016664414290898221727797116616876337392268675870690049423989387163861045713281634962847309976744739938342272481865344655310497002275358184914214201185053178953479721057712510421798069052561845607871024024188409236602988867513327065294232372666424656587758706391633341965134727169091092384602926727101867122143374755566700359443010388968434457597269487096424770456663032293034809812915273291187477297947840236320810198447698438986226233768119985118213278688610600262032194105899375739563047417552478394469359595268589958708920029538879304591365554160254362601282529319270068147121499605970774588280798064514692771941280402792577171794877622569181975079777004262299687342595593077990773958183693010550255814048067948546221285011987734410787813330020484475944827259087196227942808518142135348319101047442727839564571433550841538966895396459541739362132843485842545868364110530205542328146157313377814799120486509842505596727057082702588720462679029653871668483177365712741503565726342105524586229114139662540027423903902531685274444415649840379676450116186943877776466013501208688606766350432381664798263592839017017726358477533853655095426549126555309458111099821307220686251047066351854048270315975577895648675117774437640487165028696916336382787404416460363872258966247331303384853095583968595262761444514096314616876568819663328095316617841156157193282332156920659503682485725118601069650760644565365972997783938163771229323469351956868552754152828406273601796804543147997041999887756431180833579805658840237897274956022841368086803821693481182971079974833968081265024453042642633479894979484610236030476142024944672194471966865596904522639847549928291383323570609140417747700456292926315128453741636762443664246831108829954207751373685580850820319238116187254294184432)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [4612143445601415250,3613027822103220728924493854002941688530697933366193828045663116685661,10393165499021012488949235701652651343194845642,85508238949316964400317374255064644949877186589154,50825301148018226314891694855703255912600401328347240037806581,119372087803182817771842321462300037633864482114735316375411837638129624254902050148807167]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 30852356387733509730867094864109336857605550540664685641306557783334052376287957584004694259832353301466387706226691376224752527016471746799500150202799418528450812342624481438159154094720009738374776056471662837034372558269355368467260234852789247278672435427561235830564758304972995722837738280084917697764023748758888896285387025468037626119178267642973576255290157183376225076586065073471951349316365283050556372203895896201060390273378394799210401622912227739758116342548874432587638048640370228106746116848240800770324634284226953670571241493476173693276905520423403023306430977652846347848565697481500545504901552369698524066670359331704503266711931470944148848402734669266482582636915512615516986815923423859857026294104808859856362242858934239183817642722729700304245059501618200987736357364425921980621525048613362108094301806969957545127888081252765114211966570802159566608257192971580957141977084268517734411787719749605560469871114584817640161316287060490445344528743652812487980057786690340270878141769957643359690699336105823711020159404400750500395924846663043579166956018573340997065873597434349497625046643324894212941057944943711911959361300070038327754395439924446662381878689743978858231535382885912275848965073903589846004572124329690421492499302328795196153239266439112732698234215225792027911863725986680349576808019462242805115144685382996415718700091267925102444165437037802166267150827413769766522717478309294833286500368927846188822414966949751829133107350225397002942753675742025227187082080863200752474422171659890411801011454325469684846692007405874463807067250286448966420019024702922987173916649422746222796780521219279012932861036447952968530518131443510550705912945023198503942124756128994578030895264545614568181060922589018383614644259348408894381543647461135596547863372248782206859511845969137148871547024261494206461059073811457636125256909230901411858953551142157169300029328680218719760576507690577969065633262814623115505184135041654341643858886239650144023278847669816140901407081854459319074694378407856141878296128342678731358543654231156749400644706869326839643830955420335946121290346468718515906149584619445071985933534591724570911471869849426612284841355769671921980883790729148716606350309944755104167395580615930783867939963575466071311901650257365545005170720738653094041891265321168764426034320290747388793659917643172180358023453727728256735300031823012906758991761174371061098065977584983731764643675039235528058201829677327013286549537049091643332930950644523847714569518081700290010085612930465161317095365395336435158940162024104775963886699567977255651841368425740721135443816456576152166537436038214550247340136667188193546045333658253534602030459942289578813003360913810000460)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [1268696955461875659400822895751735474877123,4630256833441723076,2396940883863796735079611462432,83313934770317166498332671565769181567653314261889,16057827045225144837301781560919225768137225090,1927514864577777329697266525598465381200776,362874541339571,5591103513421581051437168840762085244853565883013067404239,51628770155178655192422446646185922455082522419474906730427348,108893112863574148320735710600430111040345564345303,32358851643261557980950718199396084669459177848536386996297451650966320111,612179324093658795403101171347364428794214940347959856461549597695]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 625075120471042505875402250750185388313921712195384319052163685094400422090225018594969403125619267171734414888975086661370512590928594801880722521670164270381598604898306107886508806506873802683712975721534314077139255648882627235872786888780227963654537324255947977629705489468086933597896748109911707116969797006916900613689764798240778666021799784553605564620644335620921058994492101774109248568291380375551674697834637353232342229573808413401296940120529494483418617186212971678781337893287180716517478752580096575178323795068541521967009282408616979659489019769347350502496909101715390205520948663169728892512060975846386817184930915202969171727381336759038452260924472376064368031346495715223536379775415680667379179658566538449956054072681536579490663172789484223101153532385806155133791347858339657778188733245174703769954873713518118916934849223332163014662371192206241708098676989081595772919870778646022804678323356892359648666221056542374464258554522721268515940463852445561924106910087076382837467845144847205603020743060180047108190347975688310368047941159887286012087284562407637897488865840643483541061506471173458813032974729975221455567011144873406448768831880648571690051108363386144428142750131556102525842444476106965673152867399891451651056678619255148202921925309667808917240121776923860249658231545769580593749733788874138671995957455395470268307227213365151981926100810040150000946675113830016047786237477731748516932833593356940304677853229100196945013370945821740662710936746372240829978062003785540848678394070062468436008887416330985427142573066885522026074564379500024963516350740966084409940572422533856339284487215217059740870163714901874822602502679199137786224756279984307238577039173667839153890242278547913623520097896845858869669929804851661507039809294362331170476642386190003349085907289312099379492037492840196816935710161905169988771632919579776888707418977102104867265169094284406896442355728819725129964290748747551329563329566296817344691219553876878813267493931863127113006811827508464247436870930914795202836290400909263572068087456150712967296848987246737367298053551905602597643710767211870489274088593583603433371530438045448468487834646931410154342398307292404725821012622584308345333837992301033890207306138633901756130953482625720540220146999877623827491100167651727734897263791017352696629951813526517452935608073443801340721120061221565490020336306716189637177990653594196141790426935919869205305807233730488520396087739887332540081304574267759646868804947114503588640631470701907439008789181879309316378144752930013205988506488995066362859019770605230021789726958288332483994886525251118238988506587262998722307998923934731899718679307866318489156240696156499346264036671613372091366654516)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1018196628415017855896447016149144836469904,89525316380526354502864613110479610255578960721129,7160507675970615843299882989942457087933552615725490992389,17217193489894056083121470953518698625962833279,6572023386983715367483137962517951569747470527122311968143,65086998857517053859232232009806063561994418142608058222867870,733407473436867715039786334858995512648762232941016529,733406375481548489683452271640047539500725333630612979,8945443978427029368271089756797285214129071159841461392058497375651618686550992988330699675366911]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 11272809844702937386862968107802256003638535048578292158849227156684111172312464855039940048926499904990269376619631486810663307037280482026408864246204542531528521145683938933276857477937334326090132125382650859875912030086236244739381994883845131174879194846546962025199251968237250185684285047508684748217794209099789591978220384996845611538604135143107489562806403052430960493616204586954252868165491826764389606259579334955324034257242990039885251538732285314091709678539167438138920962722752277966669570949007653137297075353317156809105281543891871727598127938230983362377748763102608471994090349435565070523690139688537035327958010644014444532590180999406596754328385217851472554271912644237706357687181362920011469142157550794749691639488902283985937936635451865065116491363441528304111299610248379493985468823770709331824899331222302625314933093313657581639520976290003371955939675984912955023276842516573176752396246094889625179178662607440898004467542327032348976898322344248377584101470625568421737315146856796616712739707782146489632903608811156399021591274007098354688145497609459908866433319692582323154011735613704790685540388747190678645091346006362236483632772095239308850187355433169108068998192971615688857592747881808454706798488519924337101266730481556885987396487210116659971572347416449099791868551540388762102163330930771864354615273098789678788022120156019382963853286907990595320420636053714177674040221471230521221928807456999234374456696955337481204782779410314551722271382809622272024544650966692003947862943247326124901089841916849137081262176715932944502728912105069033274100462828471468060655709584244337644377613359374297140247503250029816298467926170088115676589592061473582574746145655012599323528484685894429675261463619774583656950814602739970259171411803636671684668726649466740261799045937843376681856149663528560018868880867665996869553178539915045015511142081117694537032804302802197156284902359567386335583023181745482015249441948117553429934576197726832951330245208440987687156528703913344910148230219796107440235022065935245374712594401028427677269653054027444900246328718844581871514555660163916095659397588014482250304114451871037334852573151974073540656596463910274519929912516883975078178924859087658989726282839191067832802835953590215625704663011089760251299080222787819608692992905617392046332688008353106097182962485694390276465363106562624294247397125765687026851410740578288250287039495723510912303360829880764978306641632166408303630750783154504123602092932223867552448118775365086815018544639550346989325622576797094891696554145701371469776204515413691159093850075865895411598137503072802474967848983500915243369756155877949876530514424000323051614442932626919654127106445776875387884772641)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [7160378949460905111806044125086076740882414882127998055971,1018196628415017855896447034163543345952447,1018240493426092348338605309936062249006968,1778780912818064595369239582917261664187997161241341334398679132100827029147187180,68330242101710304720072825964358461804962321233919]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 3009054266701763561286216620104214788749863749237727983391908926493766092080685414332561326164696862323116429100081372680106332688270880343844362366577319282891798545455297936533681215193404257846155663579211490258952547350814730203696604594987442533780497248062987259653866733881229869172772962811427055262657605296208950342514354505723731101996068176343908791724289879823601470018846245089509176429705291599275164952551154847026178839186776951620161348057629491523294723816286208883256347343039786691148282249631155902257994772949459244020112817140761790147617570450030215877309496634877459679032006856642189246575621215002207215832851440882664381263088792683990852678880006888607647318237387810660773380034213673903415625260112391065924771032529606122161205961849183034507655355804792919302913390407597826812834092601252054315562220543853301930964101506836920037902792623138243772792324041979923553623161343002016218478794276061673957521796038764571382985001955359035418690281275379968764689003260339296784331765828144944601512743968589845210758782786938013806246745301816651807527091396799814686839369009801898652238382778449152921093164269158761706950016158726744082086900501871337452949380802003880439187375285649118073141449416664539182126457843858814741587787444840141180130311877317821316214325178322158768413147093237249555642447743101140013334710278222224849358621191626785690640922941608058329235422225007084863068633321979423720202312264181627058232598010079547808152463057180237751373388496042260836109779295011123884994685288025707985908362381122734505154198649613384011573878076784339394526224005727592129567345706873594917045285698894096322693525757981682779762927573152684263519293263960065342314989336217399751391647469759797417896417590881514989460013052116790244715323163343407620177340614284639851401872564695873832807714183550027250988057169664196747665660524644595120593982675971036777784527234517491631012431058861627916156564303517350175258857642669624954727224218274255652014457834888214947328429829590972852541194642224890980056400050870371475868926451924179629852215146227984676548513253953883367315108332011690833973929347230727328057894759518433958507343759257247070495935831865106943330530594506966126501453508754925429535419561951632809234933642124191830485374903867528483579504033364497205438105125663355399592393455025137861349845653597924817623161614597211326556592696626123228691456271600574434598285356503463075100719692695801255286253742284203864327941743657295126360748050094687560248592798951730989850431761461179233817827905638925177724943972634571611342095351428331573385566162914218427314083947071798860861243542670975960292322335429214698718640351086407359670765857988)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [124291580617067609362359246103582570511,157528689753125260112808389941997565968,8341050446422214070457447714312644379829041397,282922587348111632539187630,1274141473089221759572416844383276750830034,1018199287114834100702725246829826542893525,8341415231116965053881650061743156531791362549,703474821280299619354948695909517032476996017215207935]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 2260501005114326777688049169647186080687828698164865123925314655848043440884954768573701633976910352852530819448623249913525765181618089127859615077318335735210700591695988052005511334221996207765503933110111385641470544678788789217371482975439744449506440173060980711239849900621560478074106882940693505140302805673208224871697764575015633072017533979958290433743863842836577062947124861120033910071880798944461561189755814416166241193961463820670671551359164157178553556347740339401393830653319914713454826008452851592498226540851341524167786066654012080814444977901596667775759717985255139012296472661233787888964783216541848664049196861136758979535234923024638640882077792024916621777595973735631836663265544969129805145775592356242540739367891874621976455890352125557611362318253641262823855025479770262524911955018235904641025385136002742557045712224191158466943872080496967931498126917407378829934147730308322935992240665414692119361706680502337169795247710282220522231964200490648328932147595383849129724419990535518225509471065560379333963025656220739835325653849636576444652103152023908628664431429633042848034968879579644268814118973495693307328706058744022032750978827497083289409206902316304028658532272905271573736301189913239776273249940729567553824511757141602092515413768776322780533875243501537968714518856801552565623632723123215834926429111588871125756880802027295245652321664635285220663322445939832267007194897792372030782637697874523143178822827356434945351910050800685151546810113602575354773984047396883066352483370756532585331702227443112981824370929712557898607722290911337482761614763326050909018013292230764792138539929042146283475536023055145433092819795943152531364713849179794852988982594460246618097779242725766237294024915590969353873294643985311131296370010364998060516642488293399977677008509907193117412581071248738386976250732349383669925619109225237634408988521308022495798074380960952271988328600001401157887403940350169313112122118550419500845658549240589451767339453332587080629699709692342367277614698186836323364636831425530157373663401930949753677759849584625581765565412372905043029843423427442945737111228712959984895733623097912833125054737432967944355753051449363270031166903659526729325194175689397138798894555209337122523557996959881685376206741631332138637009634067062312122450857750047768638899424750408350628281350408890508822873310934790275261440494709143994245390919388058067525253846953866182358845282915887330715235167762494856459699702041508684642363346181185775131496110333768791454591508785136216327029645227854758582411361467849567059980593018975606575752816896768646962510500209148932179881781589075856731930477404918715075215418237663516187562372466253709926084261669568888547900451475538119446580325232723803586130953)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [154205619763662970430548872291296705058,124291093492613910722362594397796924051,8341409809195970435381527342398067464061811353,51628941812642184357734174510655439427873111549326339590027934,310729652735307493553109665,533190283767876581961272950411821421692032660795703461641789340322,10705610058696061990816291397412591600247470839,10214759493567594170047678583760242760195734280,10660774397534799148441226657300929635697261323,3912018677067875366600410921834,37930991937399922752468,87700357600882669616098720856912131539849256860671]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 1427444797444743647064978237775250296427661575303226343251163249778970288493195593756550972696263018410985766318755306286365227637535786816243672869295992105594414900367008172523784923753533139077361911077510611467789039428090291729100590101444110006138262987465342668915871494866093502864499388752077263805435995456434715815914138292613639235946152074707761983673999399030923854156403023496438957785102006891939966469544370202554399126644506337958362358933711114552394287143064563702062387857846977877967139249967463811586234757044860184924352770437217283873029362281636576502044502663543709045954978429255832965986552020968990340417349225186877803139469997652878161982061224675501096925564801531222943639129988837904090982611957257041324720564253462033045372407374630633022718841253825615369270776961658884581526951403131109903219221220772422004210899074527147383533001059065775648182139011293925176561247220785163100430795939103546621844050616450740640783951640912620598973213674581437198351411248007248895872921434140986181322586300366487758543635365594336118063993303365510732550458890255859528188073013562358428933443109682066992687739404878326128212150805639061598657531770836355160575224257028224235569250899460269469412139465232642913730693597244339018731936643493460047056315306657619598422959078565341861983043162289175536727074801321586929709488613003793832565225728957053754357453648274864387443602049784587417966449088868128792683006994740096424511173266857008932381103893516306665591500568100487530478697599512052512480283524374714886682279091957732665337434783007167762715913552681406822763381914276756013895051302870570734995980650222066858229421523548248931938539433281503923378778219399125965832810867587229537802232075753026699185170560044608100312438338602808854216544022664291040871101033852105330470510815416794595729691757914347877747327777359528657055337397658159340533646365845956504950356526451945028654236206068602167758850824286204838062787786616581286772763298170525269152227044969217990241999070079456735473061866057804037319228008102943055607196054358322678893903352477676442442707740981035423454929461998421857112545390403518620391031551424174208529187755074874364499457417005371372074929644855446393848298819673465099146179098292076785328499303251678126522894082679438025985006345643735945988452470067008091043004234517906568398483044571791654573022803149454919567774600901686225567086949077995353427218973944654231022735444140750119751799649492674500562543314436840024023905485018009977958074044925048194298869926816720527858774789464652148738806123335466713237889350637754870999848047775879785846298961950524205325383092780973590912388050961483516898298893061062828334216214513451277177766718651491843512935693480894614223504545947389)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [2545494891157263232034050440263,1306837165368171577753916137603220948352372,1252378029766865681983110710440005090901406,1252363406798578556445588498038139914518001,609859782520228633555706939329507681140213,48615589664723673655475283000463079339551287422042490420035071]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 58259805611133364564460343724261044504893718923496251436374795417948156133917834485107085149970548473561268141435656638342048247994667341261612307530280303631028370873792652179736558303468744606342635590857389771545116411665816326814389899963506372970403296678205946768740661021964234441922964877454297205951569579179412948138675910405742531937381479470659182566750781728684686069189613528274184581631124227213898346087811343578573888301991279992736542566784725818323515016540141672482189040524558244507992856249522667948160649564210241023045683510346902541885870309903140092436890271573031796827673147211549638740718402724434890212624790601650416922959786005660478802786943967573523097081977164187804532859811431194642302235232794741376445011994531556921721337774812488142689509569091587595398432175582270301630351447821481259276705149157348925330771577787316869320977115598181523539789140233472057413409710053669506125705615530979842356832097987383346528048649982991582933634897401625323105325212340958225375811885101680091080786557531052363636808208712081988453377130889844934170450964699871487760229196961995709116046619150555124780338490932206433280602361385401038359035093857544777225225507761715469034515344237862659860423278917073795302576750884338692443971207713954262390562520434909814707996921680045496540429902538297131619769553887513685562580419961835627873106013340974609286371249396677499684070289550483549570228235143615885223603047188092700019862650452647428859797143100757533959544421372106341064963837070113132938240085284415937281526459796855173204514817723059653944598663253318138699078839927241697701770737807566890293084353712749599945193957066633953617551337631196443852203907775348122354915793246251241647392952557061078368777610548054292390315459073856541334764074023628872371470409258451626879882731512391749105811522605604616685039314084031204336156282170902632493980829519682240577858002996288969590649550880020392928257767144694942915079231394411591220753475761413033609712339311897119581059918119868327442010795489978638977821072488643158021079592772163690770446550128059503021272312023271229237071524832133300016894247646566838605797667048246445751830004938011972944522243515894377802956352863991464228177211219124968866866335218841398221338086987396802606492664917814422854459184182163807969779004686679646551951100609990160341186190193927028186367937809619444521261448030174461413325479769374497997545779116999111886865954754459960435730413844960627179479491881047276794750747730280160073505627150835276965241082246958924180137541665530700082417502662334615549051910341810323140190492788372035649056962172119469093858741327009138544504332049152988787726610682070316027595696027252409179579936199042952623972051443773)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [15172252612729173707253298776735520]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 289 s55 32256 (Replay.Compact.unpack 289 32256 2128816643744378659991800765563741291324888360461262198122519077363328471633864602765088646685402407040687647146315004380805528400151277990789400057057794313319449842569633640017966041303370513062071670467578480227143022252643591160916835757143018604882915400656645379942617051066545371865248309457483589188345604555707410896816717892517775707949048184025813875281190515009567594686950695051370932678139540267696252084466306300509560130637196191572702506548942136589762492271671266060128336515483364379124517361816239878957115441581080385684267245315054801296888469437911646320004205046482997910039753414610515568990442678338912016437290597132097656978935458418069207915073426198578567322806111728324732754951996565610780763456852291676566290681991927282078255814910043092328141258959230634620666577490121206449553232370398560219327690692835101069943818584328613788559641446774232279489768943939210109180821585374196492698999748225726343563322928975312992311303578461413656421497951670485388096156521665501007757312406215435302681831539931167442284532669775760692161974086645390617405501103996084276210621363843218806545370477320016723272367997975042873402172398044543192979967157938805738810118858911172911528413720376069098984570665237750183217243015763736163927485149573678166887994111270858911089911704872587665751521425820392928859598922689949799457622117729564470671624475328576673989040995660987226180520462243156588461624732544737055095959761111067854402463429756450643026818896651558625597577536822956155375456600815234104286417342471890833356063195276001104499646606805056938329)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112346.Roots f) : Sat f 196159429230833773869868424545841976416422529336654954560 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32544
  rw [show get s56 32544 = 196159429230833773869868424545841976416422529336654954560 by decide +kernel] at h
  exact h
end Packed112346
open Q7.Orbit112346
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have bit7 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (196159429230833773869868424545841976416422529336654954560 : Nat).testBit i → i=6 ∨ i=34 ∨ i=39 ∨ i=46 ∨ i=54 ∨ i=58 ∨ i=102 ∨ i=187 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (196159429230833773869868424545841976416422529336654954560 : Nat) < 2^k := lt_of_lt_of_le (show (196159429230833773869868424545841976416422529336654954560 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (196159429230833773869868424545841976416422529336654954560 : Nat).testBit i.val → i.val=6 ∨ i.val=34 ∨ i.val=39 ∨ i.val=46 ∨ i.val=54 ∨ i.val=58 ∨ i.val=102 ∨ i.val=187 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
