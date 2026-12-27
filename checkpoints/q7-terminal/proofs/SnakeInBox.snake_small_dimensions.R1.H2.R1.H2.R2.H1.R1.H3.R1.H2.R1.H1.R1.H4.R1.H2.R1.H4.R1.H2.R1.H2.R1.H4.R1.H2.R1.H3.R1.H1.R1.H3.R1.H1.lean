import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
def a0 : List Nat := [1879216128,2952957953,9395408898,17985343491,2953023492,9395474437,17985409030,17985540103,2555188035206958122131335024648,36243148809,37316890634,39464374283,52349276172,37316956173,39464439822,52349341711,39464570896,52349472785,52349734930,234555518615963271040208915,81367350284308,151736094461973,151742536912918,362875617185815,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,85765933731869,156134677909534,156141120360479,367273663762464,332090902286369,367275274375202,437644018552867,367277421858852,437650461003813,32988838858790,94561490014247,94562026885160,314498179502121,376070830657578,340886995439659,376071367528492,376074588753965,446447627898926,393666775060527,40538247216,43222994993,40001376306,43222601779,49665052725,58254987318,261155133526670056934871095,354085430530104,354085430136889,424454711644218,354084893265979,424454711578684,494823455756349,424454711185470,494832045822015,499222576205888,499223113076801,499224186818626,406868431900739,406868431507524,424461154816069,406867894636614,547606457126983,424461154422856,547608604741705,547606456733770,217721826545739,499231167189068,499231704059981,499232777801806,477245767061584,477245766668369,547615048175698,477245229797459,547615048110164,547617195724885,547615047716950,59868352599,67384545368,302264220284761723038928986,486041322950747,556412214874204,486041321377885,556412214612062,486039173894239,556412213039200,560810798321762,490439904825443,560810798059620,490437757341797,28725907558,27114180711,27113132136,30873587817,28724793450,28723744875,3505984024444309669313946652780,63089840237,65237323886,61478113391,61477064816,65237520497,63088726130,63087677555,292594584795459331124433012,239721723891829,257313909936246,230924556079223,230924555030648,257314983678073,239720649101434,239720648052859,257312835145852,257312834097277,222119872073854,521231064535167,538823250579584,512433896722561,512433895673986,538824324321411,521229989744772,521229988696197,538822175789190,538822174740615,503629212717192,244120844341385,239722258862218,244120305373323,525630184984716,552018464051341,521231599505550,552019000922255,525629646016656,552017925083281,516824963059858,543224518774931,538825934344340,538825933295765,543223979806871,560818852565144,556420268920985,556420268658842,556420267085979,560818315432092,560818313597085,552020073091230,3605031317730906067123415716000,34979242522277552033957,32469656621936588230823,215354408777781021729365785292040474800,2505883234541126942918446223538,2911758289621937579575088746675,2911835669138642349454229213364,34978215626779613565111,23691013249843507026472080642216121,25638193851706012204881109738459322,104431194299,3129662335413331554783706058942,17217476687908117191997851426041917708699013326,37782409059734381924563,18499340400146930690436150448132309,376070289690840,18986593602028098464058569273708762,19230042003676093614494286234063067,20690375497559374335491564578771169,168167545173402494573325754582850146533,282916831819871849322549481,358453945340140,4197796909267751149,216683068509422795756713332116247744751,4030856089858864362083179499761,2961275895916295804570337251571,106578546932,2495977296375276779626302705909,275660325044810118420926711,2050271725121960331562876932344,4197796909268078841,97988940027,702417250936701974988209596621947532742911,21905804642929782867002326725628160,26449272380167453095670386950082817,19230041938393656471125609018855687,278078619405901543846154504,103894913289,3822828965799986484607287890186,86601688968114580131137636087935479881846007075089,295013763843558199626699027,1399400619368435157759794894379635205804319,431012047917344,3872370745887289523449387749666,104970096931,97990775076,518998212317477,210377888009712567668019499,18661540254645332536149021199667504,278078619297568831311221044,2446452440215818051571854414133,2545503360870241235998044787018,2307795899161452429661767340363,278078619405901543843270988,109800100173,1344955440092583180821710145459157659324864,103894127046,282916093643857526792819143,523413172359625,3152887014432805323,1344955440091969156509921563160804928426458,157532016722061970730430636204114678239,2258205755546849496736717967842,275660472618762708097339875,286549069136639392548819428,152875418895692979481152863272009699821,179465171484630738680352294095171162606,2446462105866126093489504063983,2258231143874613460996606988786,543223975580147,3441134982770561525,421298786869908317056035256025395202744969034151982586774546878975]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3143582539134980809521779478198467221812193591527550738656073647357353171136228254258111698761854209283317595011654745638849469843646923860168942921737298211724259150514183550143342241086725157902129859986751677624587002840530265948418850912848272337888773775100033730561057987536357479527555948055973944368274154994557752575450577740934935026179850795845776163566428434230916448679987753733823699128591244448280522374478943618631677060271581139331664247763059254856198631770258143466345444570405859357965511096283852591182979897362499586864626956131333461419949710076319707929958804232045171340783675739533639408163712286760935909441301091581638971722641180893036054399093508127646887273439954940856032616549285549170106708508129462738561857099107768200756806327661851858551182325066196036697848729629013273234937731939884158967371404157428667021044513397301875135211587889935252732557197866287863984790569581021363846821823854313152384905054521084102518665524265596783598755248917132772276876149197214380486281342676170060541448994429869961124925727111807022671020255634197298635883967939084257729469098723370752853310854283892687172323677538127871188933670848010270490180522242318830756048489032550355879146164285447934172512835437235136001289025380704122690965748343954477977879293496136480315484485377150940422385577768979063756468347849395514549554512523612347502228896754427158669077833707648628117983130715045171400748130805342673633200440962144667029654898091568276914932529435231467686915234449224622928538608433624975024039126182120905087749005751510022302262431713831341833526237011345435084771369379011029845576491975611223788483611421507471711979581401634756028417284656913297610283517202026571953990751030202417447594611055592374524972379662479499430270461377418624207154796961569867721691057722333226831052059671808331461858243995543552797618382692873473272852642582864140350924986462975538593278099095218855199676330939796982003313553338572750313459940793833401485237412988727071225879248863629033742363021493938815939375306204401857259012529832549549221161741723550370132067753813121506064308498156599184726351961048422442746585505387682564804635769125097937254034646372082839237314645098473111925443721806651349216662753997751231767854028666951197017560311041930487264184097113922327398521365820025610902311404869346460156278162694445102512061286818063453840904889087082500249071418533665040473453563889153617560136815442053815781566963961460345127670218452093298832196779763190993995849339850752300014393699450426920974902170847634542740276381809477928914008243808296267996518288692339066114252432246425156057770645760834526179694651502852899269495390677264620967681910252059847485118908571761819710398713148416571049967929380812491907717797495499697699466259731160312367029211910163358184335970746187456653535491190471848032086121168060752937938909672930921710584536562093356259986850401623865959211677333210581693854290072304206592691180034763580594048473690675605883290380441724221157367195078850551704193887496811853328617404693405792876087869234093629467295569022524200823711929405192698587785611985797527356253019120738893658094243189199264488463383678194545237137507845962318588556415891149607919680265724203752896190272584388029640877043647683104457724330787927298541200614277328618650501170487864266628205592003207311498259922084790893517285902627675630681860566731955245013409717306499327915601784417631552276153073719142405985082296486413926066073465829047292342482362500496444421606256920322957421767677365616180723493193492621715317923914134377751125939190050055007396208885547302666975841327652079113542398710453594863482739387006978)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1344955440091969156516857629006713438114484,3188933410080264920,20041338390247981262306052802679515,543223975580398,164178644092911463533666685688544301808,3822882163258920475900126630641,307873188057948,36011431536871823512415,26449361537237723854957392355857248,538825929069409,35861569474162102276963,2278040603535518488360226198372,371671710274430,371673857823615,442042602001280,442049044452225,345286652826498,468431955137411,398065358508932,468434102686597,468440545137542,402461794341767,472830538519432,402463941956489,472832686134154,349686847083403,345288263439244,411259498238861,411260035109774,411258961105807,9933263761,10470134675,11543876501,44297196438,44834067351,45907809176,48055292826,18524246939,19061117853,52888179614,53425050527,455252849824672,516825500980129,472847183614882,534419834770339,468448598135716,1344955440093117970918682276425639411356582,11017874971224511282002621017555543777957155763,19472866352979562490955593259586489,90258431764272530113063849724937303519839330276326,1006417133750685940769295492617931460301603012344915255909292116119723754049842653115590972415]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 745428469054063347235673287839498455666863999713495248839214350840314403243257103958474557556181863307228189215539459848098912198957516746399435678867576526528276264457428420081699590388252014665892794319504464791683212693480107551855806451375340947246775867182228863832947452721230576638259760374640509423998191232403709352432060203485856679916076759259564823009566534770325460671451698053000706134208040773079678519991921087806005134506115985246870242071411218261264024020527619375308372305322315621070459810211437573182525655483923322533451789632859898907051491663051967900831190206249454977441091173004190297900805689844858463131345106321529201283436474129810212220944750963206276086492525123671005152166415594846372476844161241572686037466278522951929153211114666277413942296175238155772551936251717414527066183015373795550747939810964867882539241300276106962549535889020629652548785290612400127849013356709019123081613178126937466276103113468712812004511558183834927691630064450526129646657270722917688819507922839015502008681211225875134096874079195676382012532049468163260716381453405085608838648827210268646209123361928457937133209110400185105674923123306578848673795665807785338705838996649474712595632960274553425060310724015874220421853263081206306744149675200085728340206040698528511465393828496173426028818728088160821165575242673917841286524155623468759160779601122174987514481501076558349643509190510072653555866862030795265034854223834585643167940828942427037520109541118508138441368793037298299703268767624044835917980208664710709434642324177451115485658291263016684990545730308744058359719295625256400017499884151527103683039654766108071920833734481485249645394723662181671018881971609158198231165814431090566251458476190158987326846561733763932727015461886148316062576295134385179982284700572161724099155093041424509646602668172366880314871273781063712518717664139105173532473062844823505909593377758558983689456384938442422086624147605893636671734884140717002705833624773083520241806993950054420600603191443364844050749597425779883698695890445018464538704678127786646155013679098345653049119215558584879869151278841653475832109367097856752488163251932912713187167979601602534438822139701530392237908299821337585773155073532225899290629631793010566100004356143603640821377268947449029626577768419636023396094717728145379276351900712526518782652559374677222625203778391974536670554396112859115449831556412487746247684503601524967458817601617106925982019733193665048387250325040039731272724626673269599409234982479444275328184004418782366921745829782942545462309355815525456433342350733174118920013101175708818520851350705074599568867161436431193483281963463106494712260370065880753308494307006925541170888440939056306122618591444340112911583565387999604935715153604750629593265292264352337278320656416704327964092595828030833989764875498281003922040172302240100436600328030788550570849442917367424009717673166669887444580)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2522255496943145999,18986613409068727030142968196568081,164179130870601703676374222290858316841,24664519406513628829868399090111544,3567081821917320257,4594082886392419394,3386805885761655875,106700637400121146440199178886871017221096626099272,81882420301,2901866861222343975264251548750,6057140821391005255150902764644463603850709380975316898903,34240327906622092481625,2347414811251364117980808156250,1263250449266675570101998883032986697602140,2545511824531678258706755097748,2347409978203678070578088219802,104432112795,609855794268313999237845117273763951613086,3238572046569433847311991182503,555407290543625369102217239186142711125160,90258431758826678470300818755458929426183682069802,292587500344869952759076197,292587500020575570251814246,278082456887174595336443239,278082309223018056953140584,104431064493,81882486190,3020697013079051043766211384751,4995971333749114763343270188617010279541544369,739397072968346298877294808565566777143194527859283386,3747425926718461372,36158879098365156955584,3369086192340309452,226094364584902945341478350,49620097587867314026659812442770811073504895638156058823071197,33945720501576602424798,609853796125914654684709537496210761520607,49620097587868776063536845394538483638369613335347730001073642,3747430324764972524,707839182125092838534477927288942206212064261407516872068655142573071804139975579443186497396097220417020,282916536365715289376626175]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 376822663297683088481213224023964842640197323614978395579336410374977884958056472192989275906442896757871397234383490810817711474614041346854106971057412085165804946967134662897587313283870660898250909319358348440234291512899738291665227935998181290364107785089788781178626791038411615892972993383774060409984551557714270734613216231060466613234841339762997859281126845827296134234013056917800710927810632742679972842424257460363847340500898370299149152175419220367506654618474716944217905484130400651732729092516129562413375078002168431781813020151749350868550218602075258136977188123886077105747031782725658242874082136807686216405412847022835333569722627324701054399021437232767353843700803941978404054974507504739745724358834763766849650597769117273922961609031754746825445117476817044476965019061333567842811500378859175088217896327634137146872645096400166641687141879819541953569747140874360902776915707198673373015654083028988407146601982140152083271665247185174789465323558473773702393530394179968997723910320549552543117469365408496751875408178578955388763129703646340415424761607097292217924991088395833504100198198740736624510220247468828219464764129768157882888289600920563878483960910963925103493926800686926902361411487064122450901951795863463306317784860048421757279778140862264701000550496533239251017397628577603533684269177716620211019693890215223592528778486311276088625948870233580367155879656387859596285764313926907216744880649400137855433709795057239791897063561594597866755057257286179756551086745203908080322842254116632760307430182486718972421506333164264308115859110239592865827512053069401694236707990767649621168262171239527444255084525341383144812612455630062460483583347384454340732545486117823782121007870455470999109070014718767411565801063530375370333097664215977639924392186266480677456376717051358839060120488659672238368390320008026049930469092204003986042891020479830996179513250387614285972101452213749547739613824687901972037008785569390387130995355786413183444964818707974906730298847613770160442919984158930827817752054873464272904873595590939343851826648709094369151344456609716197394064614238441043818065868928898130674725423774251571756274890046907475047885403307413435266499442772463732727826456522719866710812704771581392163004912810386413970869286014879699680166118543070061879342680720469126747491087029028613847115590128996158818404310018998587833909083225587447583781847135140860968219456086980392476937995014523531516674086475672063313900317547565337879473330929185403037616121904634200207736370727044937319452913649122277427690871644007858827951117734945711731295770606412594277518159268786284644159267285231031885669139445064753267463394782100908514745597435720479649307550282936011792211187840373573839636510768807962668633141712374236355089529275209741563590165801968116187648)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [406487839439773117543400417884939281491609758652685449731921843760,2545494897946691990627099743793,880077932288299887090759951244797930836379389668857402,4269863284366644795,3329948380691920980053080219724513106224303547822785839131622210278980,326421482892980178360178246,286549069713170507958982216,1290506273539333108982097091407872425858641,4011020030287252114238089664083,2377133843235266679472875083348,2070084810527720861452074161757,106700637400125808312175091279274834686675160471134,4594197220837758560,203123889361114398736094825,1167418288527898629232036475657121345833044100955313778,2377133834822506478569727104628,2377133834822434414351771604601,4594214842822301306,3329948380690670334975089972114841530082736294810031149540042596488852,278078619405901543846155925,214005255602195453924480663,49620097605841958091708126379472611179072067527099545334093519,296214720381463022603998929,292587500380938336491607762,87698707356634330362931950529183784464849160017641,290176585582213712229701355,27451980080101277275888,106700860407577793456295801965693290899253331400444,29694556988227655855230210789578493,26450569896090166683227839615145728,33945594343604110989058,3235577048824232335629063152645109214555863717293338976611468170401579,394967297492847359122426633466386985803414557010339642569438697278,36750111824589304534850,3614905818512189450881324947270,963794654729232784597480891751272368117581,141041420397216795587927119829968808637746007840596,2522255505534130005,3423047990721615703,2446459695098937367842510018456,742392785591972746805735784561358244921883520975214500,275664162039641641921353637,3343439874566119266292027855900949490897850495825419658187841746474957,1904771752828464539806846608840512532276868404550602437136367173273972064956520416,14496143243476189331395371931759585823103719400,104433031145,3614922747901423133505069586411,555524235503901993938240526185742148634470759527728428211003486049703155284513241260986311061712912193535]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 18941711441157837120427012344482143760576838765573556867975933620263690925807981515631665958790214764863791091659299012225478839681930562501021921701697384110206984024080467461294895704599723186708308933455469755287257945292227649733030052452902242455685475938136245951645339637881891276285021771725376454290487565994533452835497405195621705903393666864477186755762135202397531714608933206851110241557853185868784693411016631681827042661377911702622045331882652156785781928328331766811795576715709551621799435062849993571257421677634068971798526030812917790063140234595669451873559648806043293066325308989112373265104488654755268693429392819136791201165624998879732820486006987871225909592792082308784682745023673793784535731662133231388071495537220964125588605823825714618845382084597362205881544818481609107454275301061877906924968165773941110427277410938161711159287245761078722441178270674814110607003545763902023878119501862060499285590103170497427709755048405759755934142939529629359864049907934905020268198683205371349296499077600195698922858102797193514031147129331214001967080392265706615989094558203243012759693811717277421000143777735475814237719692831563995324999536534850700071613907388916947747260451581163866149008022305357214111360376945086725123476614602528932770048223542606810189065460600462862822383467449874662515516154781406903398855427378057182460009523617625839608409141674733085700501058590642943385754072334728959517052583633678239623585096118941837075160873668129319053000992302203050633877294902127297116855018131381075136740796829158511454877510360131105187210597453478582808361552101667946409359465209146588906857610897704884336889534167639193441067922155849860592383675715320947909114019313403696465378536550033917047326687934203278109070398054841952193436381529696182734711802545368942744085168280291331740981298587561656429310017024307031010883076782310025555137378922060271361533065447641351637669980675207403893962677816778129686607049286343650712029028321426850935638603553539329916162310146679725591461514408326936458203984702137364534411190601344794217523890991530801518378633174848420016225343624740939045312883080790217502667284500335862621353097978544486359443874932905338030927741760869135485073908481242986734403207781287011105543127893429251029263707334805866126393665260612906940233953673337681609739580347149296689239526170194278453547181740231345542695350928102785445531376161836500959063820920085991672351830259629739849819118374037129546060543732545866399823407619865897264118999364219939557217349455682765847415151886368407012557275101447978360795905645648843998211594017802812579717410797201746938375723936444201013901847310787413238545903078656101092377627048119566998083198226324476650974337049283721882170501842811325943777541246054935190687010817324134783686501737467379392063425854358844010510288291868105160654932261142425367424800356)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [49821136512847529153261229488714315751248507980887807910713385,29207858387111308275096892048906282,249064399356797492318771243,136925575451531962354390578492117588012,292588238376806477053728815,900827690231371837,3624976175902854167255290681406,29370189180813875517511,98525616201,609859782276839714680386546416454539221068,7627775092421552479717787714486494692846835813,1274170061470987932844511955774737936357480,1252390658001416579855296058434664718047345,2268112902933793533509798107262,2258237184075844306140561381508,104433424517,98527647878,3405119385794844807,2258209381881208303632889714826,14361649575358347492673321542260878,216682824853192305689905087688026069140,394126199740733561737025687,10259399152088188513406534793015339731176790180,90257985411767904949506154884414174164576217831617,90258431715256578611059241201683108753171369367782,3441161378564282599,739397072611191332527012195469789886181284010006059269,18499429549964236882128658642376966,1306799945768028470772521105612657751693587,246646253002008618307033364,246646253002008615887182101,288958951854499596549298454,249064399717085462508411170,1306823209935262518895544561904502349273398,514870956067868577825007570218349883953188545324489029,29207947524839798992265565659470150,133370455024696684082017492313318071360442668226894,278083342348915543129692495,33945720501568010393937,118394657511375115238000193647752682250079204088152,304685909243114665285392729,304685909243114639514573146,96915855707,3822882158535977461900843882844,3852592719478826588498422864221,355453560615434433665964398,106578483571,97988548980,609858453048824120306033383259144164874614,3235511217995288335275753210885207413433615407015065325496025056811395,1483081562434224218178494552700191134623006972005789977464257575528758447543727429795832207774,73322433734709149481462780264237121965287325420392380529973759]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 141918031344508431937257272050689207825541110928404015277680459675963954120712384130272644730916007063396681847966726581521814796971401609472597258286046074285204870801697150693655942697852408016419942631246116411802533333263209992819991910270182136304539122511466530454127296219491037462787431302254438014872190781092843877056041321182084200284260912951084247192386958524119862076403195166873548774790608076397893659730866197467450921546597809442399658284876075571645299386149504304318058082990991396923332829188948917581524850538864363560657308725230399538071186669826299707885960801622907256281701209287878524823703248632202046313579893129760298242282197496846152485124442211690458985206942998282247640573207997841898082699048033160252573567837778428405214511214506094045622445826901015295826437897071023978189988001308200757166118347197381434117341331866742181461301139091092328187973485870973462414976287487511494872305470194307483025085669671224287412633919489438790920742244693622344280231557416069543183489610755315033002318571532642273377321235885534626507561645596294750078236211993221970660664079587859227861196643132194919607564578015734164976360422524271712903390326537135205307358345891213435154052220571746810106734681598763021541794951533783064764964507779811376490025955598364892939943166936377271570883566796803000739510911636991927845015469105868709569970553239757448121034647992176954516395973127530593458358272503022804110729409180064026728965121654112967473585407348374712985231810117237940848302014550869068451499414271418417783305146669799139012556884406482433927371314376118902228490410305393305890877485884723037626653336719139041792899216160486864380693286518430869977241026525280908145313633738205292261380705047681443730018026774274161376112091235202381030069719853922673986604125038996154408931593271551384935081636394596620747556405532968587532075141682930540023678970456178511081106413880653966706409116930017652475111383355786648160715201682051100134099608483554409051090257053928944362681457432867525597352975460790509012698635944926547270704103134723808461647328719514602947651091809459861344968465486770390014592029743170447066070796050355082962257510546996735269416338328230884947893265959592383065052830374274199460408127339769237450271592165160557021282902691398617578811161612278741830047221932519777216421923553608629310772465532209403298492043206948937635567760200411371350441885113177126473867758335542936535249512112346629608758207902959671016140633114519970121179647458841213638918114400570403506158113152023697349528868567701043585091766833558340603488699238465912291456186285904845280501729289279136122156975909339230175168125132701785557069695834182367588302038367273054667412596191118422087001132448838702591376210425469821765787460936120357613059632643540272759857177146574351884659739186675918766495051042380)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [718441330447859664079364518294836427942996022534937155,34978161647371866675781,609855794268313996819993442015708583172679,9087559495391336529457253513861707,146231956531589623778846222120508529230,249068089192000993985108559,394139039395270574194563665,10259290249102295932750965157961294840300968534,73780429979631086464286838059188755034,4030868183987613501556514036316,521231595280989,4233491413948602976,256549603938375400917295714581443844708,2495979712897777409545335380609,6057125853055495447106757824928536159211088309510225435314,74445774203715785483445623341852367539,10705642757715143923495236249982978449046936282,1622661731000854736918270287891454961457883,16325397857373631491130738575193185924463139550,17485063850225078685470830751225771978067811043,108894986098900372620730493582200523683541288196849,2327605356313401908872532695798,296214720381463022604294903,296212211498161584084491001,34387775485710296324861,2891911354146176302836537760510,2278062367299774973199473908479,4197726532469791516,34387775630846905916191,6057140821391228284459391956370896434740656965653789776750,13292561832623321821926236344188457114684169073,80271874934,577186688658095838698851144396364826483576,8600751886637446860951947336391547,196071271692399347427997306682967595909,310328380010426254177764536045668085494625537436290804755977757960082332564645940717235606008390187752373201303641058,92085085770815732052401666395133384571392994221055]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 105561318848880550808007884775872556137771291399448635147519427173036988670709644846026630140163546105663744579635566800321578722706139470500505581030543540386703739117696402997531071263141904238087659185479295241488412208557786484482455070047714427901605976087550572994997408261132077386583186323336854499257175981515880818487180088696939532169604034229258789156639956790364821354726410252008937456323013899939814456830681644496216268959562196611959390456279293831113783696025312168424925997975466942930605459208998898182165030129884635434640685668892998854022295628712719198539072462927680804114035683787274514263751355884665309591610235824024735886080946993638716579112443082542144280667478142070151707451812131821807746415219517648077214146092025144231610716304208576907887187592185850457609025557079809710845228135064925428306553012963921800213739992428102287044143993954363026974270961256573189739428251248741709416960791019540512717244010175490590828491273743335973038262491244466098755374034791782097402254363109420151078740864397643076358348120250747984354321457743552711833213323267957621882969047488003612667860072215750568961443768456852869620795597430400000130249865586119778375075379020709039126571097507744801147225257627726958324049770454285532969656289725499685442804475320130712257500293508347559578949128243226700972071817627032946059119237460470858497321382315930546653884520928026788055790931363642366750646185131391039875572546235927073544752001502214475155498788340258259854005116482696218736113958068141704869963514459336799857629277626669707481292958705506443187390055141425249283530664553686921938883538444350299985416248874265616410317941289654911582546859064410145586071766259032563481730707380129399313025512459003348684645199227625597458096393778514341278173735621469783414024610031858390157949116790945351700230944894557369591035227008187512237067852275568093052011967872115317158263228797234885276343217282971310627311418766113230590052917141615798902717617378450620941725200419778814537563177680952626027868629213206053751871791484938405188071725794011729668480234188609758955674727046233227286625222519497200224157260354175618476325461211609162831281923200485380135870968582290173960634794414801225470433357123322993068033457565539843822744331903312370751249873180640169771400079751518929714906336938750258439830674509486197657527376455737752012200553581957514887900676131870096797432125530674122381060252367170631506729714128530132985161027003726881478602646892081776274473129533291153585167568248948522032648460602844021884692096876217870588601275091058931683734446692071033719947550739104109077745954709145169310790399657685195442970709812680368474609025942482975312983605258820383455655212756608625461846014652444011908367371829485472156977549335007183493849249280885440122622)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [278078619405901543841930321,278078619405890515439656018,2278020050173055263019160149076,284131512645196535423147094,4449958897928182917,739397072923733921442796869674181693621839470546754878,80271809855,2901859605011005062282725367104,739397072923733919446926268606191088751172784856866221,1279614577556821374655640953629468624756150,9087559495390598587636711092788664,3902110321050241799494387834297,98525486522,3634715272564599660116177001915,9087559495391336529457253512781244,3477198973289110973,214421470562818954182990788997381988351502467197069798717935804800874335051220,8244552861905778111006426850508150090478660827634150071103855819984478703712319924410233028484607]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 347519768672973506638944282160431050724436407395401584987549016964791180837298459092940644337468519992262187565204904020610540100317983185408810887491581786230486186293607234756402813710674636943107746282121943466324840665775581267473040980878401149273044626780551555402782984386273679193281769938631604674580052220240861198343768738714581109080580091982191213549461226592561562981881835014261735150288422624125475575975647268896321982822213274418728101614380889470206026053930453699375833403886103842770263909212738644932246637326615977929398721622195842647634670199566639771462954516823068876622868868716904667104786581330525172829871162963155748150214431194828954989069516399344747845999931632167287740927252237443421878002174227869751852271473783480705957253053827644487422258601812793381414134504752990980357268849353855772330217860131407113336168050395764745778439046913942949388708807151191283285399254058254908810742720977627038518015566302688659641073469104707467502123047006562673444084030606932133589943839941829119101838408089536072459840390677081727113035843551479313975466661347350440877943250288954540853401031535132338520718275600383458290254073834841392694994167285918120985025792101181578622107872100521491743175196120098457783262961306732324903543002938596055061033971332754328197432900122766292983420895977825338302748824582892454226767050611180602942960213567239500092952783891468891734852985702406263854409962066286287721721212090624128900606392928655018425487334587442576305806513418012060931774261986414759969626634084994736196059778472612883525906989929682887863394384782153258384488921659665694022937622527068108812075609537565897695274260249121616749159903594295263664091467821213711212307057564326221948627004206547448275740925305968357621108692874176743392288831163847527234607922628566212323620290088220154444354462540795268080881550441559102227300611454906755016282909179659184889661638254107236375494008169983058222125704752692274713067414178697869323509098870020916421136610929839015753196835076874657259043518548148812678317425424125927275273517764381964879995339318799918090314927911261455652857614294258828582735634687265715945060608181320571046515563876028706433327036901149910710514516662988418469107204539789407884502525972351974292159179171223575288376733297166433257588933787992989592199951339463797141684451138133458479137632587337788841996081491157070010770250299006265625003794635106528598039128986322859652062581021389905950575096006497995853698304268984375377580709908398450774788806271246842674757472748302597320363888447237126408845015871414386930970083786098304900511642451617211192450769902513810313902980793825173895501586516165402001956275351366143614373927541072473225666171379487644223242002919736607428330183487369)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [278081128163095568345177669,278077733944160585314147911,109265198664,97988746825,3614913067639384100624620920394,609858453048824120306328603235111695359563,2307795894438383308270211309135,34684076602698079051346,3684404553114609767274931429187,278083342348915543128907588,288967216500309357935173445,2456363214822978695651325550407,1600847115809333919378396131584019864493923,2951377206287254344904735170405,288967216482246573935533934,104967937931,2377097569261617413733030010764,11017874968566055587538397961774957533991378847,2951538012755684812585000345508,198069819749798384087055136907726233513,2367219437570534260204879683498,3422869873059274668,211586665858835724648161197,3208620393165460713446275281151387238306272519851649700634475384348623,3329948382499898048063124480995733272150718055064857662551473163444209,119123044314930592047936041299373389861680427769855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 308235208158321870765736425110136108123153357170351168012023119178901849529820960678524610736113843562144021912248862022688385484572793590425285578104412472760300423421306898247598552275377319605310572452018700822577547034984323137784844735166253337686843527467086134411571096634533193931692316953721683786299392103480384941338271396095839800356647057287326542206833903299237989988662313890307649650483085172937895684211133441891556012251744939566650543893444487950432593178000762776494378738017578915820333857064228208946863022920916927223020095632510217769553733165529643360019945075195256047289161294132695595058552796494066314855436243171741649283655865793798042943683933239384334766251649845629450945193536424117839276133234110589835364841707492672997883228968992920443486829813754588394545694421198489075778588830112413885172943097769118165280995709346735263497112266735917344732397887620383270925247253213277307170255573047314383569390105883453090177188888252247591807782005008462797122282208234753971302994850734156458322295092147262985055412994907483370172902406848580034472826451710120356696351078629289980967230460509934460846366224089773489040116086274933903133415126399061243241353497072430213024525831448444330983931793071547592153710966688084621340026721078285617879323165231744889173286076048434833414962022341882151684493662270424824968548528561550247860689937897935507970758886738723701486325762033720136939546155917033770185139179319265674831097610561598714910911486609056616884370431561561086576076341627908919537442055744771620960793099823805353931630317060995576703306586835444750266511006719309140838645143592090503782544186235172056416997606387390640360308745315765596776895403038001365155368421315408706839451886959222796679236808563401156084664094017749282983720310739566633111215087232419566505188673478378283231174417369042221768352461818398540078635011056940047027406107516303297355475216831002276751641670736806361664115699250289262398617406058033780594289163472173209872414316138515510000065183343191811614040399812198716208755272153294821558178872832747681609518123014024374524930093976412161477102461424980070971399163453886634411394238013224389991953930666386411885860502357173930187526377728704318593044363588827364836895446975968364971102405633247968639329073777274277771939914191160384973674624566452040234137289337834683063106424654812104097254725932765802989515148689383429110239450225478977498252180212102513424277398126918088117079727392030740022214812166265810032075507815802725937997988261952420228941441112587509706494738491726130292093997412159571529716086233616486260114229180043586400046392256823255044111858442699375848074493086028910781383200808743376401417980598463252440469902083475492575665375082001897572205510243163553051801078028645497379780888674813819615792026746605871317148)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [360275537876862102648889453,1600847115403388603553633474855025708900463,216683231055988770026664383074238243004,275660472618756102971072826,284122952707414792099569982,90258431742493127373114559734507851397804424798624,49620097608836941972350692958724861945168433909142294835208619,360669076693420,16236249343688693209220696672884844725932401071,406487839562537396418458852215807065513505573839815251681967579608,1927554732005404515433538176625903701926362,256550253015164507137975257141448090076,2337496788107412756076605972958,74445611944407519181185792568124154336,288967954910506461967131105,31317090324508715932287074533876194,31317139846954254767301609076793827,194086354949419292929154857685997461997,1089600633670004747065595552890433446657102462213038591]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6290681122083864143890913593313006816126085467070727989798620416487915055208986495066846968737894655113872133843399566213830244339010033805687795474720905435337259463715632115125706077933092000829475915333823448513202006626923698341741781433028521705029540912723086081358546265391132720673792583687045050375321128607830808975933008417752856955344751722472615159151585889563535800199418281252255727570349542706821773408709389699615124581811583813118372974608591657415705827182463108858128253485381274485633748499404103540883970718837799625555026199153281170053880363501278580389460794395410784103606674480665270105470668163930730294695179246766143439454234151798007230982530476034148073298676343364245273365985862027478446800018690503853251190989305972069101440248999517141725870380753111051674015596263764253808970909591189981844299543099858214086715264713986993872960360758253008124699016301908594433339757104523562189671116553861908635045137562883683575153101044649395305447613609952789409721528633824014980262074563812622904785099224600678950937353187930642186792145686317478193269247647299763600585369061177196246762371043787017483061944924842668036809108077664524630671653958889567958011581946667685433662013056696604174010043830797630721654776515300412776116165268940309061633667457730970860517947778225643306244700044206676677953565378954945438567603541736033098759731345308371597772526287284692411076313532737923937409351614747518972275019822571099217935633631548435008378247954519526207629656363452934216024095839742565390088951432298138702759139945955534029201434799073086388026448344790600586609514382730412157569115612696132886188900696212062148159077001663028847391276447584824596532492179246542321505530382701117818301737180674680440821555225581495395984429711838030439307941633453602105189451391439233675981222210944038874243567922699894245054787938895951272120663877258796881692650817476768663761126189187330340190077213403683333458299960855460018806096892911199636041882567024025504477408251285218751248194970665245627750497399524274543823909213271977266772516821930550273294275769325664496907089116867708709222214718631491050360810286379251365888957865776532838594059408614561507181473765397596374390375559249656389415276134559792638505386580777142257183059282711642855740065576599460203745731977529824674340434916716119648416504578561453446581798344178985256515781407771405851797862751292783936220657749777166420032841232559229284208010590174336406717450675559821949865645937476327520729794291081692781733447520842976099646415326809644618204717224448127134277755069085117016252933857318057874448139759102952920955852692810200000679899934860053048841244071238313187961881093763037061564625727347182945087373893612683776423821444621489647545302700019302416)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [85872856274926239525400658061257261016315644682919,2367225487070131226173480870569,106044039978,609859782276839714680681640289438580024108,4995971336411870972404928971052314113631003437,284131513221657296854557599,739397072834503699440554443577707124301948139823408121,48213781486114986409741086588147780336344618250537590181831679]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1911325768039462881090994325019784674951627346597675755045376812713352079604780219888752632382099283462230720432511382822075585039083093739297462937047737588580126549216396606704701308317822895885667298580950730152662277209593884411662856946496262597848718853230421558496468841891141482036924327834751794301215813108359496431922903055341870435591609940594017506169746538037177994866202271810797511198934571049021902080457406114266930059900669128333603175317142973042802027252553639018023227526042030677289851257370374713898039364481856420480183561393751029151994425390594222641205731490889706798521994581460411239647220935774177437029576663426257688275258289024845059586131362121709720246359673621136632535475887286571441614337110925618295647020530229664452086914711062314951017272059461842406652567860616260224042899216168324496913836810671213365572119169729305980729590422244952195073957434327512500953074461612851617283331419519353403931592287380271000469169935889768018889723756139904483084253581840991137860991098030699943341373366988027730732047531523573998248485224254939207897437449989546295333412616559009478666215776769583737891030498499757875860942029460546645832862253880971302146103893120294807174415411499774906003870508979319629251597199827192347014644761374000128941063000557130781135629058169166547014450422317883039627149617308755567571741335511248589179089740874639349620458942582400603310090311763878378236404823108681057813884501049429086506608823601985708718105259703011852276988719241924986576671948155177108128243765445017518391287002707377702212995314135347855509602828116064317157743670003674903452291247745131809749054392739569234170545371111858852886656795924671813084949356822788646363889698397539661206422002746299841165574628479000198292811090004536678126309981242453722942362582407083173088516405602591574724232412400879897320799651791603656087716074150385076543312906136573597353015653328221666982010987721869962096592422194012920939185621764215918734343134499413783871103998230903248301937142307305941224737671317408531985496786096808035819269656132017274157126750728883461827567738501565397182466686722523816557438324245383389358408932604854434268425469188655562120981524640359762752710426125637409339808130379440700594739795566173442420190932781816980870788320945261870148327361922469551664103039254171596216700734226220362396597635681937116506904764424129847147730469933883833324417037028298405334761617494310768347164618923474884326424018398629469072073125132630589959071178111354989410716192233689456022791127335506541084234998310362893768167985492295460089091828199669487004996352917633401748803014584280738567078889216959266001806222179609699708659063829917409113840153904611647257516337409835468)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [19067772825748107424353503660188737,1992849743884004168107146579869218018632773,2961275895916295804570336175176,3044796199825778078,1344955440498786082463183344912444452873660,288961460611693621048321469,259214145276762615959449362100973118916,24664519404095777226674541540419019,360275980688798462368720335,290177471152093813408146896,135597239812436505573283802904145307105,288958656688571222593971682,16552397438041270077516798373275123,288958656688560222377420276,29694556988227655855230210789582325,3567095017665701366,23935590714474059147416648331568639]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2241223145703806228103949882166622818185029800678231178804027179497774229793475932223729515694906336168090234328645666796510616281994044734925280083391330949698060713698319730019652134660175528570791670570679512230771963333226603941014981571093995587952738671938035171721381684995790445467630997183144623092254831818010055619891160279320424442344852454166678242021168045329918420354384900081406841648849371684880962128989446947122062215754188070849982825161588429174466895300580770850592984155550314256266354225355352731649201485413631462172494215188351206277540397260529736712574974242089787519894864121743599848235483806850556753850011870407034602670029284517238380729245622886391600285411132674836962206405504341226711450614273165875288364399330639960645865919328637451060441476011564973495328163612801623368438756886663985281793801397786202305940310424321206015066396572113431642456455724712175208421855799011525959541510956883949760169974797110736971794302267908985977457866971076253109825343509578337138444804580022493123661506468418574743675473260047690284555392026694288833226986904673228604267856510776757233409651989577357322159885526490386862508754524049651172323935513758179616391952181251404244522726519938166062906208339716373455678172958848206805751951142619111047415532693451414399957356959228729934767033545747113258579043927173697811326901906385906789775533655433010731655817307760947967811682947685307283677394740714044279326367050994136196647089165273714260385964241472954490118262868820433240776025160541546444894924444489298289582199967262873111922447752911355317608247972797997864838511633667157605093489526172212409591331370277010748187953448217727345155204391077922598801225594167345702760045034870425170834907018861262161778056586486683736558502316638411969955154089014552520884359779687074738868434413815092619744675664758464288514739088250180125907089086458768233531602005441137311057066490468729193284017561713046322024465517345001729196787218846944668281359434369787719223356940062396063097182604472394217516247689017262190183923978379585540765628587868406517351601738208291632585155955948372571239201897963056884989855910831748136887845544668867289313496097045603542495891852757648882428091522918833919008473789058144551996258878515323329662089193034132440429486871864265500124494501673360968403882512880383444580847127528081384655919750646899382309118962383650278746334507585698206307685722550254920530148316458473548960549155231709188892107280529452459199386666861596279777772205112585369157287370650162100634514213447134457666257386672197054355413620018624639404573812090551661504005344151822644806012079377234449635973158107192267756879502067815056164041220296972736911475754058379722584177051138656411118366913888089129907197308435937719791130136)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1290486992674154945017095402888016307594754,29207779155322016551873634907727364,16236902608732927023748874032263974482871592455,8844140801881119278041323144390177,223469053128197406379648165970830800377246950327832280771088396886613030151717,9087599107054003576115916377138728,3386805887372273216,975856345919989236879285634498555965844078986575128136,29207779150485870515528552160700188,2377131425383591443407202330397,24664519370245854277467123671869214,1077622530421386514909478313697510093458806515969566502,3386849873207273320,2545494898241839900205036021609,739397072611180439503099633390393956775572486123333535,24665470145672725857571750615164832,26450322178708209310050714076260257,133012706143513560654070894842278833837446267053987,4995960446711515692646108769181498251015268266,31479577400448786079747657803507627,275664605211916539431135148,141775829033565871700028924657019377839635348858802,406487839439764135519712780597964518321011061111595006681143224263,2377133843677952530434576525256,3329948380691455056509132208137603365743759030731322343980319664941040,16057827045220844966456136000232431920151275508,19229427909235980062008047615256570,4995944097202867132524576895898313772679636990,17485074737926804847514421969681927056534022143]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1236430006459780147647803041167370166863549908732736403074645801411551345638331505947979714434357059119201965024685804037351144168158770611984253556161611763585172329941295527840736717258659881198494288975215366432263998696812203446509309642530430195321472337348362451672313375028656128289057831689173528502311867402886554218194437201220474035845026970676370544398804291915603985805484735817234463773232988596118456310848634092296731623274893815515949589198554643890791557088473006212133242439029743396793979731325202936811689006882920396889486181040405985080644539025595440688911775604276337892916044935067278256385381920273761290726484773353494017146378682354794156523898231729587298646597886212647545617401923273108130276603796855942969679411001487627403217617657859125322751970543957133492156943046559407801427646925521647524994279071855789739626482019274116690304245663236803240799855650283770558032742798702449144215370716907564688968711697841344362013768950153409824501011975647972720866497874731963855401334391544024593341941094801625645089513209314710789691996978521667745392927648596530013919667037364905689202679344955375925356728391221069939122438089641043735966761730533292568983096942320798159480183569157770844632042152220895339260418089455620867872257476585129844667038646116790962389762869633292544220082264608104642910257890325069587759135838780369791346690300347760264637092011559997088304963203490936399103543061812216337760355669911731865973020164465148302128059307270289207961834198791638162628884406769409206540529952573199247073489371682808346709449195779511816463125578458367043485627771306149066832113259992876207394304230374105149005213873254963537946489666101790349443433268561409741499970664804014160410959814287660227152676181804401107632304049109479326949355840197930306137247478756265634877184874400525712742765336188642873546242960574962056847351775371041877616453951198330424897690663275383184484797750413930584259922857153896044406413185975951965649240465819587080959144197810478073121101093372814630723154293748289885966520731634318656817959206899262674398073205756324818777652175291951813510782503622610871571631932418574354222101773263167051436825362198751863845177881203859771632096780127136835231392465737752560437861843070536222391754582293799918650361823524064279846604600392448317858984271167107469801768009373274927116474700203497403287981190851069006334338065644325570118592206385199847831040549364983270212014682694788870873669815580033484554593895955383439321083279036235249459871004226640364350961508020181242832070994644398786674779405937088511958010643978196957929145098921136739860047201912111059747740701600110946768546034930294085963744506598118514565279870570661645382327786725161620026789704275536703456086020574949094275497041317519289678720924045699038591768926737138769)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [286546265303549398585845816,19229675505723290573466839349078093,288967216482246573667035248,218839925304482305897212025,17306015357096251499077907407165068491144374401,2307795893700549580721555122306,281705101698821455461099651,90258431715231987162376179879142879870563406489756,298631243765005187257280695,503629211117752,246650385541165439239465145,3862510755758499188484894435543,246646990889779365709031642,246646252515617659527768283,246646252515613259061471452,2377133843677952504046301915357,19473480399044488978131497547639008,90257985411765911107225243987942569804484736887114,216683393107319478523762520313717533009,90258431715231982862436019262788768698351782898011,34388496395928521025886,4558164025772222863,288967215923778228297640336,1268725534188372966584715228971614077102519,290177471152093813408147896,14571743591416765465851761175443674287039027146228188564382886332046524910292149905862,49620097587870967869961578304745153908376735822583285340613119]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6611599427659246997822400172189594306745823727297816648982945036440501243688111836270453312735773126424568598565158975979016233610080905195986195283074440387589921761866301945696582360559256383279486175254907574149986902158505718374381211771010510322694139780093399317346263248345019436689231083768446599437105579967593986720828928690125596997635340358875193710332113813142544363738265691890407340580188547882823183262329393454951364222500640794037999260849641194084498113360417032208583197323556361758418369613249241982806388053998120927915462248320644986074918453317657116124988156477869961830998470742802135665746280131723334511835973069652225968463072995281214927264539189400935998476635027885748057406840872136914001436969719920600048977254175538639395460716383612459085351866278774639417774905189426345284320405159111905809179292064618730911616880082719498867118027212415608732711086596335103836176045604589122276720367327232358406160251892710100318505801662370066325915799236124231471077243926428112733517585636972790886957874587522392914302527193276007493945910714342166959309094728999795568629583680215132869222542497085972183190265241438284470903717536698536152353368049995645980106802106505369738002818494178723528581952703948377637860260016640275988803274413367498246944182840048211977482679393268276634488789660881046174267717813378849562692498395505344916207341684166217289369649871556989005905184169543057739267478030765965506872725249056926849685816636420238875654249881261561639954095110408859810246749375304307516220696806744881426533624153340504506425919259006001345818441349567805338830303130899349873990263039507258592721254841841634385771541850477127586239499873110714770742428191329795113587829212966201427623942483548093311565087193356418129738007284321478823723259964850155104343068471728197238217246582879710761942741252588046984113568600877910466517412190792368232120578302285475430804546620270234470641350692878581362849397719501762746648992485153337602118268439603013967957075663173274762164957526656848183382386593246589973385335601335591777412225332018378305786455684732759208514000274692685659144004764011949835051195719213635055934673320541373846159755511576488908196420549870305379350708888410845003304624329859040888893780898549105276874094932665631255722223170101924713783701022564130509707436679031554433518466075398695010293871375582663939913686882957011760718805250845255446704720821124747321487091208818952218755612312419757109774327931812882629685625822201733964071611215557836516603967093690382664356489251900092508275436007341248041368379060609741401463991419466684129185433287842346413919728242551692575191695541925279745673783706420261576380435115352426996832201792343689709213904971406579856486638390242997127949806737900890178755107916)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11017874965238279158008575669139948224735521302,3605129240722294852091666377239,2020526100165019718735083645465,2674048418326389510132119808539,35273363595746747951645,42753918852376286730557079688790427665310924581417,1778735675680390561981953792715812750413025311003632609784549868986862864421071418,1089576881859694392614186262111910741373866494798473888,223469053006782198273392429565995068310436185546580119678697628124923000171286,29207779150485870515506561928145687,90258431715247938466233076241281300580718266723288,29818874166517735435246288199877785186625740578920954061830357413108296673,37130165196714945327508858214166867582202928153948234688991849644036462555689220881339583915323361565578407095295]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 35029608007257223137209453110789452381411476918567738536773192050543413631281415332585161676607892204528412625246914109018756318958059343828105560783835703052447570654856691356137658384942817462255075034461584298201866183040445433076605903441708111503581367634092302286931792117365202742177705588996449621045352360154259807089400906979292530286922964205407975315998628251483779926861340517675748591197263151320316004113398569575572262931537258916812976408640856573816858068502758804931372021237116622429019969142300275646444720392411509188172511658366075717271536425772572459168133782395907279360490793512887290162799090984007394126508141320754276311245707572245386273833242227458449656406290048903553099503374596724760289622427042233594814734846803997118914652841064373865617936579716794378778343912912359685186116801496743570765427051092829671827432927727391158875338691113200195548968146551845634456001337733812941655761899370136794789691935872426728328607129078739981173738723256387914672945961425982211554075828812267880764247201451833138958360450593153392004812827402180612999772099491981823596967299214432147349770945989195977304027054371724319696345504074651248507598056410052793502851066008440748858500773181811665164882082657658999559210228800834500065411307791003855245265065794109279707987271774333502223281860745848240347032075240346224645923907057490034093080713521742723732059418696667632315905196979096026648817494231327824020589406167516449270329527595126629484268052693009150579800844658826464272018654423462189724383903763433686760812496485626203137205338161300773903912718038122483383982277334405173640692529752628574527980382861911826201611357266242346656740232652093648841229360362676712000984464080876690663914129837084124235516315744169242421071255076819930677783408553921659442113611461771137536747634912883849442812727550569188503674892468160653388301599657128177655047302467511361477880702167509337944332283205570158298414287482389062767033670772403605238544306181328202663852944440395804058009951652679191362156191860725919803277079279451146123303179093907739534666522600123861317334357321429526173271673462210716222565197813473610895889180011154829746645478380886571172894233093781257701364389055924562307333469257658657848240583824503679902419127210411345161917581263919467083670635774476376064865013401916712661175505138790043216886146854605346210137200661779027961281842365195643206879402093421252629876686909311561672268742223343477260343249697797567821410656645004501803204306454076543834234196379132543851616196144624242846668646973993662592506429186551300864067192948136004484653381511479241721615176500212288649705811931721682923904049901203099389906208088747993391895063504489756766329577308262387250215311180513200181191226957309)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11017874965240226863553841280745177908422814785,3405132581544995906,3369068570357607491,90258431715269870728163522517480934938696193584274,739393418768003918156079101339610098744022812563057868,90258431726159571083918656357840319806223736286675,6057140819564127925412224193660483901277174140922537094645,3020709111045227419707074948600,111081752201332729488670074774659538582507065093631]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 816671390788629917981452651625636147731451192035219603268187292431666118179652268642316115271546028459514421589175588612811912237012513298878513734468654706559808311164009818276120782498306274085324822596902859812708913803851933169116862044124517396937435297355784485232412389017096450549006359370572017817572966324288022207177501273526532074763173913347223807820373403046126069477253737092727313509595050941259824089141128572449729586191803824400469362346584369503854104661068305892958770869758662524815226759937661999055339525047735738510887843978711038755834840864610547019069799509470315715158310491097173668689584434373060764041422417460224994144661330639376052643843976275594076999649249977754749840855202683122773160501498947285903879103633581376831334049573132153812259008423221631948998900852084245916208851077456156219212585252908514970268560393963606371097943900896427978262836616699679474027034101615541468189748527526293732870130313441049509864300987597747464282824385076085069249582115482693694931191986274756467472097303744724335511307267569539099788020176716439194701390679457182869176210250705492824694031034275803464814351035799660422512414187594092881397342300278416629901214341425240435862518761451711627904008953338102963763844530974318419289923421239035452976494008601563379493186146735704161696548947223299240127103967953884748985641003297347693543980082770938068590725524401518941112425901104538712856690185661209315324958909563737841813831005116978434753105813862167499994936099925153668902995847495439475589681198398418816897179408362595952615304837266028502168477107341023347273345879975319813924615489018086480611147196057558278749241300725051406164171989859734596911889975423453762789416749470506022991183256314890941642174880297204795923983181603878888730033047634899219132818758629150448013443187407676097252176342554353150181244090762211855995123694166545494585863308403340082343422827130616377480955470428862446874595434293636778051163848427771269799940816722003727413800629449949302936758612607460971758882119746613448660004741750107750834025375742160273288239415211988049587921864629068126560089010826164462568523811405978146322817667202817277048771133820107761737927862635709957097731444814962069889207757346249815874424665838008466729262936825880981072390003361775174731443215986130307455645777898722730457074026846865495391118807299180921669134383430174091146571004075920890436378755527157947603734884166886403530858237680986588027461122567466923498040612904718536725191288475302398547276563063618296128112400913424171915758113737877022428145304339014495696700398373437541198921921846193890290982450136806356543631429341402588796938855323704219972274142480411048354529280)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [24664519331559785291903621229096526,106042011277,96915205774,609855794268313991980895548268085097541264,11017874966572213267044853780826641794878058393,2307795894438509415662484598682,739397072611360115904155773193511583114260722776977391,2367223068774725242451843526648,20609305283883985195085234570309631]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4420124609494291880582444157623776774008562648551437731772919675600672659784638091823521114126747447357231502681599665105629850176105843131630175278183704151737131078844292901496975484333796244400553751331787986689581135369046356293987921573904562970288365363366313714892717204991577344294518355284784113814790582539163139901564665893594073541878028541208538175707240244632026098475556099132611237626419516241822232302386672379149277936154500282053004651128519336620001586895229864820572391876696544122454622846167749892879210455620643774080722451318315535660316520963841091340091837315004587039321209035918301111372760208518493330037252678314998364907091119788526453843540132470047119305496901810726015296581426730697368011570175112575742699379720139490147721296106284031756844732908311497814060249108502674165766727520760196501575919874749008294939962332085678863494839413037579244655829678853964837341738571120609147722541892036750140787715599684299738032944448954645470854219066968031895935009139579046350290439092792103801085295046928607087866862912917720850608092932796090877918413073054656066168534174872732755330957721949640712134544613639863073715040091548513653713720271377135353256560037349031177325271963176853978752131175694152378910327454364185475878368056115218704735762897571213246765349243361860082658419146704402494276176965188274469880950171876734268279319686237757878381439958500416639397242227476121043708430834128628083374582764600902724461911958426612525420189792610214040019557612563430899781146825177970357642310649208130659849492067394272565422424796633271923143637068726018073607236425688480031395768795497949690343032683135141293613227051096495177319181672964653376364341731540399030471081639811249087368343464504267970604868535199301153291445572154111885317870052525217853181984540288111783952006053480999521534435192198519006886507532680670061138385205591280245298375818768142215374216852718410531878720594382239277298374755138891987822452629684537863113452097434994995219949155949659027039839476398214085691962462293288342927639327083470061458929192411898471094422594389841710468999667303066820614273333524401087939238562815717187391022423680684875513115867344455119520792438923198148592685744334576078184340583271592310531712381642354381933005305340915765202727989854794288658867426383199825889463163400642552365515908298037842882545325573893323375882399764041373809163813886755530811318847983570311317703550576597269651888857810262535576347627793504746380678301667489683259173057943282445326872628890243922369335507916273032774218876463792852826132945707972124689630451154625311158567919554763903750331590643083948420903418774429898779623398613416741992135389968934206278117692586068610668561173)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1089619633414406361234566517647361092121790959426383876,2307798316570279729158540472325,8974991376553486390372279802557206296512720463987377385483,7234097395314506086827931185466950253209605946090097750041,2307798316570279729158540177554,4305819521673310389,3624823851102062814585129742518,1344955440092563373780343709611810084794603,6057140818832262178356598474727274919864757040933809336575,49620097608835113980223213260823766063391875828613918964756747,25532834059112305373486,6057140818832217271953926278444011021646373571140025233730,40200623920596170052935221102916825610519964481413132783349471743689797960,90258431715192105454625235503160569774710982881659,4413925702325842300,739397072611011623555083084339813458788043606517264791,3405119385797013915,33683919532105851923912833797453119389777918051227451083171850535781446059,49620097614823983429676773317727744340853001781151835011330495,2545494898241839847428477891008,3902124837015631357281666412993,141770654781540969401703752341576461965195694125511,5218984234908727623706555776947395924577038795,27278937149438159026501278294094556431240007891830198704116741508610306520,9099341124036982173085609939637713497057571313,8244552862900363875415887591144188886203030534039297086855205125186115628449228150213379813978623]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 229279541846085440028920094426715431947491062777796589160232024937604150182483704037999318764441087281952274060738781117131603177131348870831702111208752456315107821878245132084515796209957441795912469943140033268192935152315044179616007361788920666592299269965079203406780143531797010151523781471865621502413984952337328815322218842955009980970641157716681204973888109838972587254236035035444247132194976418139198006855280201287661445792081985742967406514445814282195510074699310714364990204514644780373211267152634294404809169522980831382266173011533397424025661552405978873304873412600554568531119489308454508768873008570020973233828205578135157775930289488531495703386063932020237847754646384512726086936885838828212521256460143502355390465533252314625773596786618027493391293395165519343687799468409009750988375449951969216225417683913170177631185736241531477120379111802629979961184766536011037342882851077621769367699334672064429133272975119195873324944389536508028497535723917246740172275068799986296531408397954522551367404370399554596791926999886950161824187131852243546241560273409711852493066523195233579442194129385860084228087278927746948057456458743508936432044454675534898146420257217306279849042690929563226501849788887864022513827012683390371024343961197786294726553615014014175273284345781239375292141145629970106494909154605805117206418816274671234045511659211498783487942717575914782963126804576832019813282230534544477843153505414902254170745195243553229968724968749622185871214058738366121961067474854176596496333447476577658187012929636482108819932676204148705033719325441542432616205395370208225992139970138988970242650894291664784712525251291020079966331231723856686383869031830236211864005248528024597666883819330929847705437432275188131629834877011285055503062072321389414886150309800003486593614716882310472677324816388077061377854566898921512808000004240472753166711519592364793162621370246344481380296619755973772245971185704465336999480915183976776566720242044222374387178179238453500448418472497366897218201928880120567399446189066559123262706998942591184334107876827758783567774087644268541508267261675084616945635158214212659494489368511186936900997171554474212492318211698900996894533943529355070641730146711306050302610071758124502345920759888902688915180025683034932364011142880137408662772825377414603057292751929531399592368150840507695487173198804889285568329822061104217849860519861722361830351056424949043130377467609073785663479216503443806175240852961583034048015447138589055050025399759651632875429494369149744459785518406385422825270747913453446968781876357991108989106753084976347254193320437118545686876004559749457936379736448464236205730880334448787462841101704737712906122181746893235626078164513372374556784961656329)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [13560159923852215047487787529487320091562783262,3506139975875039956477483758111,5885498303538631782371977359709475172083259772127465091616,3747234604177076769,11017874971224674085973066777769805637063193476,33650536567599693706117,39758453846828170676124790029092820611638556848936663981716611823900472233,3329948381093704489059997059130984120234153424221004371885726252577791]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 421851789115908637867955412292736729019472188424473811461559195904800163923739851218268383855264425094712760899809110838968459908916989381498726884690680755730482863149517722629226841130147892650909508077146865675815034070782197386576615324375996597614532619411750658293641349905430432163626250769820154750197168329672040472147385876968890839998070790491105728586187375941280529301360154809268675480211826863024802548417405797481173756546252930922484063694976282847477282018707143902301369255185186982884879116769948070382605504677600540329620496908877833728248141213437047742234903507701862686874954042052234207559110832971373741037020941666061826474945665978809987411218008389974969039831825104135831122743992830463223913405446126847765525356387919687680977278491022119987620844600014446381263618531920287762924770874450471550386700507756951751836170567618178583662356748374313988983974213424945160905732709437565606156100460803572843295986080673507447087393465090341881688260211161256711952398410100984530611245380049732625942012236347838424543905292219179224837405276292744396083146743579538610461310524525350545916704073427397355021329477878541699503523489623815129414131922045241917563759770485329331715044159578548481694529207325515719979225464224127035486606997068849812919285305098693719666370576667643997745026448367875345617027234476744497571180902072362762230480298090180212399450850735006372812675368824019842231381987332830217617792598987359110762908611681039318015119790526658674818397451722809701891325568675603893488790370516083662517624088574454864773562391516047314792986697922928863791798340468215902348567502200101554243398284071399244313396843802525478804666650635653169585114018194990836221864937841763869500160405343464006113183885356102647377618079090174612834247694179195362417487732100838830587902346815095373373132268080522543652855981793689286517469206017023698977541903174762541011883355309850743148336382384917358954184665766274738452851099615389808746401349719195092773451056781858609036547331071834037356086756297837092699625746307245407009434749947610380175336287654743889162268044628820799261646309231442099893402089812058388179690061130725257330202088688747699551899946942716873433377047246150294762916159419042034752387056527841961840280758729972136617782370125504849656562737119711554478231896209494567425666618122423205559644409743679289627848813329997192735858042302046247980215091922762902474983939205859145074400107484907951984591299094165443889728407049755559568483289976025524044947773200875375804144712746662891632317690428364142634432941208388255054677237310253788245581961705948770007147054463257058202555115371257132687949647965623386143858642648807261913266759462071012695549)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8828084327430968564286539801559963815396033038574601647175,2446447598756182605160071247018,1317726204436868046496269720624173534393520,609859782276839714684519121562500809831664,253902021745232789285483762,637083036487931339036884397182002617562359,133010208460051325224229475667365941754879609681145,1344955440255397054787785489450941288723829,739397073012909634444239513011675412443022623282214354,281709381883755343238313427,19473421017825419955070786368091604,26713858034206143755733,3405119385794852325,2416161185878083532339206561377545701344366322799804954515104780380371862037902844,3329948380691920923180936255557316079758236957611681039996315238577663]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 46185761761360188098498719723617179650775550893953220865282788841152319250293255626272507514832426928807994180939531096600211789739637196857774662879815763462107556052057102388886743010364558441288625805820781258769226159436521015473866953618594180469385939414647318027763920296467269919448314650067274032679914541945679180839865155507482642003644237979301027572540173230756348428394810403772556664332080082636591857778897835345050774500779329678218055066990305362185991537971681865258449690262701419753758438056619770335394347841461911233050652834195892028635126251939295086218233660834094291247377674576726917824838806357307929230197686066303532707426731019128437015091520974698885819992664634802008524222161496410533348015724139828860059556672058862514367948345815126430668307311631294958584907062791165359171757393039251445327186350797332199460665628671552807210484410550183504097499561217200226598781942551772154108390845794141183356521061994984423535843917329884094539710916615129436569112117319086844701398350167115162619610313924406245373067947584000974215912158144982865086655300661713730686430956189441944890316411619945908063716901015081591565123549407384396942728655478900419865459050632449514057419778376469337920451846171963534452890349108140373671613747994714938528751776931945879870804253220756975210695848390683675990916388795015101752866205160895418275162920244850139637922684733377939701872612122110062006392400389645358348225788888282974324293686921031418924685511109105766999070648023729681600605901912752361810404355094454973200197520634019422399257813485488062120241534989252880051785059009292137855615246231532621575697890601422612073631600479111902997209913059300033312103826989771238586594547393898021572493657003529999627366981327352291024706017729643540976775238177385112122293687569266632457123949464143433822551629893561481484691483446846616723965272953599095501527462927122439370702969795269585900670660360744863643726836663894067716615225426771346594406529846339080175306869220535344418787450193585570199675007670789796818697700127089641302740034410339827974339905158729881737397355908895878497706989820612614619649209663857634818042851366154039521893272333581949795231928950578348042038322092962061580869707374686887823697802770531929527340305019322720707288286845170032670048781296761843593387075605680991939223709422046555425590891386185335895686155316365978600234673482633773669757622298803525646410189526663340794615909680246163596122140847022433392132884403760026709881335628833977583379178543833247309863173958900351973940741927198165900281127020562949984758342886875749737599861661627491411405301776373407968703876565765999931204408756278118943785981047226925439933683968380806952253215620758297513264)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2377133843235266661868338918960,2307795897389267768347510355512,2377126589090017174538509628985,19473421017825420477582901680518721,133007042385799200966447226672197224789705510532854,1344955440092543566739715143527411698808765,2396940884306554685417334060990,512433890441154,3116866993639307206,1323088299948598890560028699502676245919693,292595322665222279506802639,739397072611338294627814002749205584693652518600882138,406487839439838967329179059651833726395204358177836104602114766847]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 185208359999248830060074403364225375803612038487630473326822210088172715782622265733204035838025557726005812178508148151499141461124532451617803697515900511540578752442150424691751215752539520586684321609137300198727746319710958372583476839564592823216700150681513752346685310878409875918382002864576547623165132470188306921442446248261091077114630221308539429329847292384715294638400465502110562578987559897815266030745937327846109517388968453972684037255672395434324142603841077100060858148099350390874308962730911593302450254671350926824363828121266944364112092477180682854758353195118066226738402970819166517130744475019721372574704012974530450003277262782281326676547753633171241585997420921525838133988143732661045426018389327586466538554441495690952670695439325884599400542964720700735110511540251646560905887966824322156129897084740298987575407072804868174666676724989723877279808064926209954451653630546824319724308495680050620594256794941806017739776956783375760730491638989789983860184974713559075544126788657085542535847601550897849636793804545140287133338936349288193379752218675946549401232611240755058546868414582232163519050195909940501405048222748290991739541233919496651420377709014415055137489628292647336665395486880885154932600951464829190519366585774698380323755295677982696021461288897999908627637117922185515335867236254193642313282820725891169597253151690035382766607014649759204355714675720557947905942596217257086323498547185169785597018834027163009367155873665918828932174493935375608772853682906495410943899647942960550562888348498491962145273914311623903878332009996616492627809109175850749524196126221991029030104485728435960552052087340617823988171287635227708609835285602271739346747828490354023288839943048458923721236692240497687993846696312044787208831446216807199332128395866836385334801851776686487983008674349281060749462124357319781173376888698273943195231883209186682855000686136061568116279006161066088237687164347920217541013165704569187346807860277428000686985114636415478593345922196088733011160728976577005095280943533020045780744419521740748542950226210742367049542665189792474027135869945510823855954080537830139535578490019068675693779146689408183797211782900738832936322343970867205774900385037314961279424157922737489264796428038367253117582614719991528648602831325111536962650999138358355392637866803102052942164057546383285474650413981294209688850490294308707227913913990603511569084940469891419305331352036911495206012451382976890051514055369618956235874754177527280155713503493301944277840466477237096162801823993777580048261444548266579144808919043446880679314284667571040346367577080748350347341049976483895231374376444902139712661390339784776116883139636103157274649863687578397448528)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [24665945514649582385075982644557983,4269792923673082160,164179130870601702937657771616339409204,35274318350070583900469,282914322756426450675874102,3170907984240032058,11017874971224511816856791795149160829019142533,288958951854499596549405062,95304399240,6057140822121845282318768661891271861176299099882422188543]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 622655163000757738857777675527786924389582847138294431071284527388810705104329266080016606576673865248267696159602405304577551734054839576300899384983866515411932671139868217457835904532914738626658999759016690770519610595664973164474884965588855634969531467303058142941121653952045188094138107967466835827307490832473896203129930692998357312065801175762045315705018505373357343623664306541669723858254264558594388357448142685674016921186493494333024819009643511734448612673328822805059177535381790905638903333869395195519554973772203648901574011648461491242663985383813110871921640094454654949575104708025500347033238421548733683756156356301417340227908299335646231913462327905395509615394579382290883513100531844247531953706493511491775424692614640535204307390174917277139121574489802269179153357199213255304485864307177492990006615043462912210367774842728717306393634854997657302338186556556286212222135332745441346133083738785757217789718579035198103035694834853907849684502935059919178315342561370014137661353333911169442257123138365164074658042813551111276225025751181154626707571654571312130694666544875340741038560130271831658763317672231541648334983593467833842624458758916482394305471525249850547044784370068495739324695888996400105368467456160552166721183850471216471973950485806351454417779207054028703496373024051369273465686539880938217666091916959678160234144511002742055645763501389945465922781218643593383210579411250302609752302582031565818494484673906029492525877988434300783954669649428708287940497026046697755972995458569543005509156115795654679465400531864807642896890323087953409864056763650766352313503941819765843559774840612251494101902086085587128381392260592872224022008037960722794512617414035684528906664044293557360613991501628583717555697553273205225666079863675124279956711266961618899913183721231996167514775481021969234126770854227119764359305572539524272198102987778886266808595333765114328585948039085223672957113958723881193677041165232396745053135947224958979795462710799345772876291819501601702585861798339516707679899542534650024962005693360539088871143540248313037061530737886497353953207487803176019000036412850131384173556805106046448376721891030473206362719881553351483617295587513796138541406436322429945640530133047024653867864986387870828823793046836788416680266937369858418485385135305436786422200743652138536544035400210403086444414271058326103814868849616838781060423625200158549814390746419513059215838649678422337890367699976380777081065675346189163133808712065541069752469695482922510797404608865580493101342897018299002690684743696811403213424275361884793631388024104688339845111406409619568690536227811967511530496235329126639616187151113001166122336994051214339841913906495591460126516795468995084951037)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [17306619755073958947757437091921310756407360035,90258431715228663848997802345640575272142759967417,10170212456325582309430431314204236610214738621,3565510323761812158388064500414,2367194046290408681591074405055,2367151733444414436225977858758,11017874965237955184224705267268273789473045194,2545504570829132553143921097511,2545503361608165033335393565480,11017874965237711250550560690810461867703712560,2446447598756182605160071248689,2377097569261617413734103759666,20852694206396561788366927606299444,503620619615029,1344955440255397118862330515239910447954805,35716247605095012350838,35273309552551219608440,286541100215270338199993209,34978161647371866782586,34978161647363810474875,90258431715231982862436019262788768682957009501111,2901881375416810070985812622264,637083036487941240139346950914154821663675,1775071687104719144659868594402430894128066,209164976666304395184618439,90258431715192105779173556542781609383781583731711]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1069571094595289148047347500204940099210640911106282931024102405948779589451456006983224034607526934296845466554554282128333739898812287011680749217106325697412998676726851461365215050755607123467013953968068469241942955163518441048674076754801059922185525781895984718335893194806754913025989456910197513768261971971245606345107506726365247956185167888666338632745133594847090789389004426601553360408829101348860688204923211897450957395369997565284898013861622217909742992337732586014168406042898040431067647695875286882573747387953187307541276779598821035479698427623559163946103976120606096963026900560596511951028922151165312023664229361033482900929032039665153763353029617875401147215206078171765419983190036782273635738801223119248695556234356898177258510328100026409323226160163598258126186348977722294011440906897419421806351430134031928570494852774275273523679939707992202588928274044538201404941100041262971669937323189034719948587526745509058794107214511103692059823191995097944714296949412920677352328498915376009727410550881293073547690818360852149363358681964565298783525395322440663122241725120139292179913816820272584664523421094728944657671813727452335671580170978698221003442812977813156358382775937045557225105334267173834152463526904514321509199619174784319380084913936800767428293216228186790144516814961400504945590001266926861424799419196626047180882435126583791650418944299107794466406191053673596073992285348343594464292222976565042295647891172689282924053106963744569767218503381719793669063548603719697960778951509345370861007968188284214295727087956151096470415551622928443655396485425725766984960742119536825449430951726300849785660922776086048216098017698723741506091735769268198937260691146669043836636567995563503541503669398865593625167603836109926846697491058950892729035851257829656143723544066421853523717048336813389769456241147419671263127728959773703895579502227800513754686777661512302811668423333639603984279043285284059424237277162321918291951063739718058018215622996542043635051700376385698687341726854663623988633859870005588537661482283727715573324847411412189700057082213860300157735503617626176351687359594234050045368226570426151779832427847401007250803577594615600034706892438834556210152566559195222430106467214991958471022169540384364209829395861268497951139170805496509015487031586091354344850042559077879681748876180173900943937230356288288390751864651302202482205015877187742934309568000845228112627564575072125402816547002909279915019188531352581021792888750477221439662401862575327238841376227046114056542414778161780689575214248414476209115520740448304063031840894423907341834927514919511001727725875720044268002966219277722558681535070110092658008782080155788462814269478524429249920416119340066622935136518005976671468853454228255828275491271892155810943111367511640)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [19635650530894166202739109313723398,2396929997185037636533249883145,268409574302426528945617952,20852694206396561788050233089047709,2367194046290823014957158153375,35273363600144794565792,288964116978860231049526433,164179130890551398289524595880240528747,2307798311847336715159257726316,1344955440092494049138143728316414928534942,90258431764271196585018965468514458625700979195342,43756633552,394967901467894587695189324430654155070731185375553356058948091353,223469053128197403969584393549276246241495813920617231867410904536228378623477,1852896896850187324185725757363283206566014066413921313640108284927722484077346299,3370386653179122892925355548657039468580951032103963701517789264363007]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 7159936213267892571469603844262558568816140667904234479322097309907175954498398046451142689275929200144954152060853693079610207671892929146026346465959149220563310233420741085675729495593484500922419789703172786784047383634759644250751481105044099513588141719598579736192111414200374241655512897272797844290844728127441271230940995884639879354823742418870957491160815917451046077405555768109758484408699644233548668152598175668469597527114881970000492848585688031183293140127087381385687387951929799648873621008395949127219121324376413216773379741733407544869943942583274443470123235465796597665544206627646548982621289984467107856514273699846456700569493137878215866313396887500609092361270337726266454934630499719715825266642864822717341957682567953226980171531731755617279371627610693043858194931752373856933890636203702177613320750473125732555133705535640242919660220441443258892262595685000431195584510213266358226292203993244812701660924822511159812366493349344167752310073682245207985969848905210900256596813888389491053555286516497665410817235738674577524135095200603307632607214429714397303741373636788628841530462816226797045281523989733465484913525782766946166852379390896878503248413188942751955019019360542923251022781674589072042130352840609197717686386110092607488487342498737972607964422228158708009275820569122181785869993641912261868306831263256464463828703332365738129336122115192377415201316291461109798261187800795535000849132360063747488713150904254678525837820201918853354348105449878993701849938567584755430307153671434543690296654168259615358404920973615912947509366074427246194951703955856736084253241270934641486884308891131515034404078312609434235216330847371315984859519986075854023409253773068246586865951246546252706301042273665603109907133632257259135876171664797476903600070555439324426513599696791580204773983853332388804356805812320726634898384901716145837835930723941518606483250754834119528511817650495230659830930620785033148646404032625574613117353715536071972128367858691199177888320113544054156204409801707612154216232797585684945639939026394133772728656429849368196523500598041578229558628061143636906151869719065375622595876504359393247475576598320833148017053721588872089279233057276222002499652915248735004949499894412092583583188633192768105209724289824302542114270264050404971913216231182456531473491903049929212846952302569989246191347289742753066062460950842264829844720181303509127259164811570429122091015949866340592722330148462519404550296745119611835898114566622999604272907596489292255791392342920747889540963465724490561800313773058683848447888177787364771470328374819355748675464318408795550288148560640051612925224657653419596387736554534919389156771614243017471056443390322627712066056337447082945906290281217748961323754082379951901)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2367223068775211688379765964376,272041074794409189421530726,2377133843677952504047644098151,440067299527698486467640963,467872593378834957485883013,2558183139966434950,3423047991258758792,20041397811352746940632052197932795,8600751886637446860951947336728404,207956494163222821935169365,16235879055325830970027336135829063226859503447,7672224113052443318779410540243703390174166883,7359855773967829942237166862096046203817344884,159526751211088957887036659142935986126,1703608617946458868769573388243,2972668253419519958,13560198036147441629956334598974832093416407008,739397073012909641095247894231828457339679726477328370,5860786813675284060303722599256859997178357719481439207423]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 794727819618462886692250163339580931254549235154066612879237321992470301316328114208276696103273639754262589203375497113569776836188333281637131014510632371602025479124688295061533584027944086072160428238671994646883561772415205073338177552361105243588758060007646404429922938575934140172691815763279567235481666004274263649145534444397131014571414256359188203867907162953260273556197174208176400642053737155884625430439611519930502251556961390742175632134453743902991323111702695406497985366660818991285662653994925898827153357029014243537566994931694655153351276173197091606670490906872818780993900230409438204405989802996123776961006637430063407219385286956518557176990410962304671991442912167988189145305486561007013891263644093905452355823580634927327346693455902264410820576605707876252031565308515018556140528558271910444037139531747785569259441171499325588696594164645033160824260225279007566863769633517458755458967723681048114953349882030392142753772369446420666044177256292015647984481776165270149374305836936752331837136675442006984055066961399381658661231397838892965064482105738407167497698404073057694918706920863980073579726356183242372232818810488848664492730206029843145509594746802352582849815628754862166759889197533823200294377795726335334770082732793956427470295922944711497090508082475953880728423897523798232335787103656267441191728087928450468726045664354199911061670324537561269321399762640893576112247963279628185059303251845555225406098142158557766131007718226563659154046819605974853432890547326911106712312873092189689720285087351008094211916404856585729329237912302693689319240413417598550530003779265483651603442356144869642042864014320099554786859751882744315165736239325129791227548843362053673110528789791892634161269489766223608831912290866440279866188726598481648793495187654775634952999467679125104782102395298553646002423176753392866780492876759500846635107415904867895658629148458788212070154314201010383527527155856191869928554924938072712475923578913889898330155340985799356238284030779582144025766707988099648475762160036177762784843040847448945878235070379772288727826247504325373015084211611385508455893830227693473826125979934204707081809955116826245269611194768152136619158633188244089028800931871201516113744599728222138725271270840023195389056608512706252982526206928197883439901271193791145441882919326680347656651959329066734700164762312932307263810144461110163506903084691064913383760634076401214711195311037268430443986755539268723799746584173434704118539389470720163284304611159090618365227468961323269412212219151088447792381348360767153137324018124032489350080007291882955282605896272179234772465665077054908047506752615415303033060218917953102368360626335758974931243374747762366031045317717992062758603492829141524955268)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [10660709110516625624411467060269261107288588290,40200623920596170053033996328064320678112812381022704104519017927377600515,5885498303538631766011170435721766924267399843458996158469,24664519348486960465882469293637646,288967216500166388133347437,6057140822121755436803110644096245215598595737546376003709,11017874971224511282002621312757595508273922183,3605129242493236332961993998472,8926023363745139356151385252445374851602186790199809425547,29775706427637671673021129158803602,15902518450490374375134580734836883,49620097587862929120301739053402862423081741541360007589937397,406487839439779104952909569394913531169973958548219168857854820642,2446398031469502912846267236645,280497504206918517126349094,199488846698064981620212007,228512365653792162227765546,298632572002677853718659373,1161407127922398206490100093919308874410978648148689229,635214379223573395201161125096734688519359052686821281273818104164,48213781429236262788657087169865607128398124881732555657953702,3152895810524365223,211587254749522996928922025,13559805984992078756228663832663057252594663851,6057140818830923959400840724490492959543448840038195118542,2875572628994042555185317439982581462488003752442466698374133422909433184450068950,118392650498768369785779137532572806191807303598555,211586666255258042557186537,77942135245025659415140965072834951418712533521175232214483449,2446462105128256330542464713210,13336744048615595860624489426332086369419444735]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2010908840942085589537042210261396683411794804792295254050226949951243500305332390185926283734724829464061040250292606326630178278538783786268539110524268166931294081066745149825897326202885287740102372649322852008522004134350191235053241523241634702463799176314199317014123465181678562884063413490802036205554075326710908540594998697640727074126603347458663724421754371457876297722859217222500964140676274926732257603378102253868334546791967734780253261000259658536007109130193040831613307791072015621898645999083612269274062123068520751177234176210502256055261372059190124494090804861511912458747632440944385426096933257680015562146748551681640238430108190771041648301452558471430117537044684889941152949740066957357664186478098116341816314799934640730669467007585190814916632166596898459344116011220794179230344528487694992719644441408030484372698072380257186870599856848023490609244177038729784161039656865663618320464855415864809696821101447914552927127678666576856543599300074410618711761162001951586889893778534120059631515675432115330580392678695183973399907046433500473624861112259537895236539467997697656159014831192109949818442422286524500043188074001599019673819686021946972692331298199678487490474964774380175118969563856100331037842285084699486710148418896489436965544512314430280380253776266460745914743240358857844159685235315287133691184641245010048907006430411114657618233016763297962353546954349991168276241882587133123712970710539098682243138782008611859029278705351802068493933100981420173038595663120975900323664851820621470886933684781761381747912299745240208772959688869315119931136306403620320866319051106893629734472314879033652943984447035160562217171885301560389171081745407366784575694989942328041465893821658265743054575858559002859992879787596907901377905593938066572391689309371976054120629984854400660944924455016001723957230219891046058190729864722852798501387866504360853940100229850126772620955720943934724850080547758163355729344920615303346093725500832930204572940456877557997097565266966991674837966326011945418974062497529640929672723355882898892896993343793805233531955845396186042400517079326241248428780145317383552892917672304404210881687277125354666384997491211460463616409120508609200710968772905338839710822224807147551834525839831173513279572186454639881603238788917719773928052164874823706750397429809170570511764703438653505841751244544148881798503888879295736349696668877057718249111851095213845115149057361560876535963052530201556894698247523635477640628193293596268889831419913901701727726810367933356134735504975299736103605178886026489089049905413571143838973419240343820178220436733818372718405154460233978994900024028478204308170347937827036881586212910616532895302008541281311865898710187263918709577144371022206695129812599468367814556158603074472560)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [7359855773968154510376127001302385764786946563,3152886992686498313,7479072150985821691725113659284790788755188112127500108313,406487839439743164067298708646870767268276005368132855900223750686,739397072611196773721325836337567995580333144763810452,17306314842802069413286292106070756985534825112,246641677614976769177731738,712434922487994769403506776504811340500525506406793901,207960036370366751956189873,108725191346,97987773107,4728313389376439265997693596067172914160616117,49620097587839907926907591498706109433193141654418453752365752,406487839439773115716523371220645776330388975077012595108358570763,406487839439773114620397143224462754239430811239715725942223684440,223469053006787134788290398598107359540144678218740452958705295307064764089314,6057140819564127914519202958703335517210881068227984901102,20040714389875015332542712032707569,48212359267388029830737819633061539904365511353862083412739071]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1871937707903871805012800721369848600204780540963449213084987717084454868668632409596487171320840067847525773572570770718648543589992996158301854811602911444729887339351448141641097969329552971188668821973497705990306988253802181134263741673582591701691603351144594615414880952990362831076616710600291798314326765010507555917702476316052411233837364433234893023158617770329300700812090159147373279595966695987432087237023850707098369977927667576687717902642637338321687933822889873217107309411366065761829992112381576771734421630506669266902901123135128935163626998484143432348158221199371258490061436858393983753570693623282518220048185552627853329447037283870958263362600024987584876196715025851136550281866674833986810793670849579495832669572410589502936050251864334192153494334410059883862907094538462321707606931539923105645170070775411993959259961381461750409000378919634477315474823311959590533400354162182827431328418360636885379513485995750206514714794501120632385312492433306744254413381766295932017970053167390652567991182814385148454212403205861390441643763233427169151969842418808527054943760508771259301703665481219662102821166725735028430685451589826600615272473102189374945652701422759278836349351715393165398259970364185160098412830525076255920526201468250184501291885496806421949989375660494411394143241531092510958800994995541702092625477702628904580803855950046059392648184394308959480749981204009847048135866534006084487937548484106645563751237411956372770766576243758511811604666205505520621900319696910166561454928094718914027515401936307331905975460098504893675825921034507706963563156142369636533039947924942186496750406690247783515859207049966534214006213924581431470873012715023643857090324900602335106875637454819985785226150090591630514706183226323135474173805761552877611414258074008139798384766442319165760681924668838248431317688222851004042770618253175898516835019892042134264428379897223026749477099237958927494080752814081522831342282191075656153255152278671612880727300128475387678206137888469774407963927752025348924505705071178886763969005269879593552476457917226748594332128801772968798958747354727098602688709017763612695398749301602817325696846698244021748852620688922361739584442098538782317842229495422520681719315068574997225827462855843086662582664896961969765696508157903328914149680038088152584235616075595480608800333661725087806045632854087026473408414159099186738031851095192592506338984757237117876567094629870122150487929914000730679010232193926108978853419447038973257046749236001475917278635385104869750931209635937237880372784162778207979145549291889829375264308052359942172393297838886123031094651856287610040864622228525877890613085239906935342373980350594053464585175370917479473)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1344955440255397130951588837590347198055600,4612222612585890994,5885498327658582963271743971225663294717704707438028244165,2377131421693846292108216288455,19473460636742380744103825853695177,49620097608835112731245404423965695618241134905573621493941458,304684728597470547851756755,159526589536193585416881826808616764647,33650536567582243308776,739397072700699208315656920941093013549539850901177743,131545718849572112913859935469023570144116453164434,292595322791327467119494575,3405119385794856368,739397803808329832170987695987804752330000865451951537,131545853007982826333077119338759293517378490746293,77942552287380592491699684669189076910173823151725604062512585,4305826089479390667,1164427690847400358856468872298077955140637625230280141,179054822240780248199899696992362642837862456309155202990199101967073461138762263335880191]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2109931021533399766177305559628687779130121423870384169073688423731991588471300010619108305912460479179522516390677543284892992361427308320015723019927028663663323253696140483507474892262434265778444266524367070163656487630705438760796170996164100967581612461657066435823754601484522733809877795802271879559976699129663134774008421305199624947117741496296244160293519557634582242885875585970915959629172689123265998642785957553553721662204590627667840733826742731943512007979409939581480859284406234028266200975954686924242900814357157141698140511000986148487402407808252487627657914167789194049744530752520769657813940085855820605400532231260150837482511983244288883228688600117212269406345778068564547447846447855657551320486309603832072505911428430608542145170805428959236802612316692311540072163833948831122218443776412074864932756460391354380537702738357586972400654187457984556369687502271270860493786253293542465642924581889792721627830611808066576111400106360783207381570289728301513968599603963685566962351008148498090806764090979724288869639438202141525501538785665649800899050633193019455731691699416320882651768215336245719957702405930308386797246686146617793348277132905084651743089502542902371265704559030887865041062461019763194614713407263610551349104052680278828108963424653114021778620998978489696083507709703880113054636926019801781810814545398670645261460627323945489087408638860712612810192902573620463199365589325003247771978093829455370134186768976706852036355233655714362164690258231232487375146798393541953554042469336983575255503653359838749439870709285838347700096142657543916585520034102226199679182171325679326956411418233753096370386331520858790724563889976160044840930092867524859394657527072594118543359510678330631222459069426704963253669228593637794617983419962410192314066451103395425468368476931920565237962027752095195113660377634512060218563256377846309070402627539565290822219495436506599012254826704468920877131572794746080939108787033488982725355876605959535763273316853318012013824844718757121080363471437033927662817737514392146186268018294998506146064934106933963301714982362093018064609816660550719154790077532592772467612418976212978081960717663059001793186679928678962424627572331920166953256792511212960870989113824831034217813467618701917731083052192982587256810511999981565130908014890106165278491662472069472365838381439273728786947302853896839806820496975795358948625538597822871439127396439061026528272199388734968454651294831803104552333971408090452131495394312436173460306574593404476245205081000573035789851165269498078214656646258833310154294303339268662075331004841801947372187939931178909313886557661930716882262369074773592230078433217722380721781782871273768542248573887971707324751054500465605509715547412630864)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [90258431726159571327594838982067018255559063848588,5230636141266884743271878734690260089607040301509303126582245729781455,34978792149119064786647,1077622531491844080457037616017966627193219729650370272,2377131425383591399426736801585,638505388338221813692048434634616505417719317240377533998231209804,13158713837194538641419565738580473185102284626,90258431726159571327555223684062538898489210390412,90258431726159571489903633412851796858133039106045,16325615579595288757838995642406305804063328255]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 73695912762909596649487772174805539641143030246521497592076304081771914542596294606199322694104372705329793269674887752985844927734280961897633385224670592423297621470279666318728566750426835898080990116505665615660448579495767793664739767558091976384933804723277664057839724455442386707898374508003775791681867706820974068687767090964373773210735593928478481040664730157747851701070198662843666979468548745210260973907254132966030136946422474230869951575472794938372473813445501827675656984861865019499302226250267430841972626718315570349959877036734929227395032505687866509517965620508624686755613201076539303829760409417623049467033684967966083882435038565530327420710268124439657984148504686743715537316910307434324253424485594691626745521155999128495591888553362760553154669062248680858356092119792888830965989835527013010651977140097442241074004725433738557815542432155232563728059759030119391807729355052762741701220117696801010475533983458825047701101356988171298835631188070960075998964429053125681040867810669061669894086813851538804072913026321203214880098732042357678237527912738419088468411804551400304887211681478545799891944927148434783029464216058963855899083565938846970388510486084758047067626443358939854561946476577556816158918569697403350936659383045427913982729823426841638735131240711094797526140447720157240825962287693345157202859268397740972843939965372839714882524265636892894615392442610314289758528425740334689276288542192947999498313719812524554025664517508045918254381940484931050975070257681010832098802202903435073162867746422371707748052588317125888636949569741263582251643423491463350405493745262479921466673499789594504071053220406668081148527440679946034240581095181461671049145969317420617351248899132498259536121263200455242632364480919830941398583608750697189158792040784377018783907260179075239683708523214699397123849041620440641497344524975405578134434458459243833218362057296228092622026124615675853405347084998802479016690146700122120678750692198121360542914073074424270513627968169194439742519153617896087110410821437544802791908519630460665990892156991419037697540057435209980063844496313687747448003720404402341451274041229801676311429290340649263092945495158264827718363151672583803175853582444753773076262829067798468098429924426654075340155499792076653812506619268778487269517504901405973427734245134557295047245401756831215479342622478552762307317328167850477461106095447124757865345492116650954402452295374792450465297769892929065305285862691123101999416928567759397636453997985803559355822188681648354434391623951882125741388640085141861036977131489849629374014363309175376031178016185098620981434366950923020648348586868221471968479781249905995267187090555979263896781343693443085938079178150521245276669)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [27278937146147151309674411456756088366848788708330007566236303284042680423,11017874966572213296820706016120906584172349597,90258431726159571489903632196104449669859957622980,202056854700053070030634232236296554707,5640110449676923443990441792958605758589935911950996654317,5640146367906760921382151584624161633041193618954124708094,90258431726159571327594837765319671067285982366129,122853411166455110946660605281515506177343484646135391961015567758554919437843314629921260,223469053114728956601004252506668470428771979765553947652999542944283223312895]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 639804401461637012683621704409894865905473605353511401158871641557934810718946884984074609457226961219550327495694003545816321179615949824253363319543795600159796048450438610990642195905099458902564631570103274905949517326957068003213433734293796713975110440577332524952470600806391589327857836034820080999310799145882785504516829432207591024533610527626458577234814342346164283402405793707892332059672465386762413098254963801725566979633374301951220522616846302299930816272071498640487476905368501676952289903503779374501848754440863125431475675720139256498977301952144510126806439396629650526831142862926837990512432065961779749755364387167116289225933648233021150322794806396750553399699062509035646935451510540201034974547469558337899326227935717110125261246206935296082769527882805958184357573872597298607694487358902980983532948780062503060503608404782023086395749674212073540421465468433489471095081458322694816067734118498987231236513317256135182221829234729242268570988493004204164333193643465785751258402004560242454683394865312980957763506123669321433513842814537046633375034861059060325710338500489045093913624206583441074495511879231258586536798501529382980703568449193150864704571394274992375205015305584367980653948931822205548116216686987826789542944300455239933369672995482958989351433890565086672726777384904297994040436919839585426478495180304515075193873596997270905767157511885743604443772211338435494837690923698744294346910860427868998869967276120986609227966240694362985021479731038305576269541260882980797137319998726096939030715246585815164698598427281969810487129778745652687516220645542366283419011843956048566894097392129459646917064553678174537311410633949315635625095344412588282694522094900921737711356754473714783238635203756834068727229811923382494552899069726130531639110602131409284187570648026344569398110836292356796144681243474288433734755708996786555002186748448673431006940016595604236018679119102134574678061071243787057659578427455078515204916331210331271053508310876593660685433773014847624750137279313289052903179000362137133390998821861029182933526670591171336764167118702401378153162466965564435971871649189338851589725637664887340973856144592825961413846645077891011358486021111517688635161230190138483454399217641631491914945046535869484153136208698265176712520767616729643260104833995930257453476337785990662706972520179774342012197028267979823417634217487528417383660169323720710821389903720496782109107793197415423449642052731746292698987467634096513404319203807712498370541301372723148963625843193034964839612977917615996873347137381389566764264448020345493692526838899222096601029581301396260079003751370245409817449400834301676886646339924351249413796382361633039056738375434505)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [49620097608835112463598334463251807490406834541622126836140574,1344955440255397130959410311120795576388223,131550936924464858564058266031822549319179821992577,7234118349959606292406524234752818061928369110937484053133,243257810847560956765721656213049395866,133738105463956584239864775544488644030550287829693,34979134486471009290942,159526589476710803443920374509452184265,49620097587839907793081340903160551486306432621960394022505163,77942552287382419368724549619020016621689113246523839923538758,211587255866424502220442440,11017874966572213296820698194593332940265573241,533193096669679592773260630615107029457997970508896704990824450948,30108185147923906349958,19473460636739576839015629735775116,286549068650118669651987364,2875572628994137002211399224390544802611757939720611488804627121244261633279642559,17216785153047917904962122629104273577814248388,223469053006787135190024993471570284141243668623479019560013950356929739312078,406487839488977600225225059732021527543595438583951016588995742719]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 37986259628378924338027415171501014199224886722470108101149258304072118859206509478957459639682641074728417156236813139162345282281580686682829129808177208302198260039522057373617929220732818029488911747946504121453517745659762371892555548163000619137474025875311292727275697750252816270863685846981523545210477370571374430697218589874479631378712684674736692584982212813674991875638357180320197725549572641029908580253798641400122551225863506276492685457014509236812724222807102225766267772421780928329308376556858285731012901141919744617445561531588894599831484310140090411760806771264497349939844713917644529443386795502650460814116545574652390373273820996700155314439424177843688415181826189467613490548559880488289474659265467270354436669122884639025237307002991942544588408092479233919954059667980071939929285938049506201651251955524263947831569173260052052853935546650753072416857792074631747141026665181070927738647090611110284815605494343610938890750675128817045870196262241243794995362266165481168155408094914840342457967386504568786476894081208063344664744267651857127207800186053622794609310121314027351026393064951363873374000899207008288732404615443429016015417313179110094401275428892848503386472228654962855381123521460202440242478159640781096398833449813798294349580803706645921395089778887653355280967274134872688267363847006403452507446266305631515775346730520163775655095109721641403034393675114462673843406882782527426452294851357518504403208522394083343421722458892133953695014794744401750996442909618753382396457294430196788251385457988358546588658398052433033181073024702074464796355959148044826182362534807933939148964081959436006405274193309930308991131263569173771911782037731547237848014190019988438922566132346942101984872480228788654892791811405708077061118654847171319098380573226607162681008440849528111620774282578690847263664733520219525660872394237011298091797394070232792163454161456983391352390934532444138952705197481451873128619078380498876610059427870795985133586636492928641166189687777472341103121327164440416513128660438367457239616657925193470378817734506799562504228888185218861115275573756716443798272885271176815579930881469379874868062353502322047199503054368717918371750653951265840527801550210952675541216976694975917448340756209576519017682672638030732501877528011869831036219630415546298528055901690031210707244359434450643086405239784915140308167424871643833519486451983245506026408642773273703178795779174600013419366680732116313585444346972856077401535895778253408588746609449694077639919605120783222814536775670269952694835696925214830383134580692296030160405184810835218939310470925584427573060488748299937423903672740524904949757071887249384700844065441505165816499050084501375280966054973168)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2951538012755684812586342337593,874091621581792431637705698425749675430821531594345530,874091621581792431637706005434879418205129706577153083,874091621581792431637706005434879713461130073079893052,874091621581792431637705559772838498009386855368313917,874091621581792431637706005434879713461121276986870846,772324339571166999637346686443488513176820668327742527,6057140818828113771495213975900440798608202574097527589952,969872592885910485285102694666835838027499262835248193,49620097587839907926907591498706317413164961010202539356933186,90258431715192105454625260893849822996453483891779,969872592885910485285102694657164431470582229437598788,802255893103703891402158250852721132429935746591575109,802255893103703891402158250852721132429962134870641734,802255893103703891402158042872749017656030503454985287,15790272516117822449314690747217503404891917384,77942552287382419547451761690095120634269504600816475863960761,286541542991030532247375037,164179130890551407586863856370386029983,4197744124122025378,2307798317013127692115182308771,281713661690637574595628455,85142729626625349258961038090731768400033517751723,34387703568862873570745,74445611944436538123331126123158752699,90258431715235311044186924988777156098260716834274,2347409977466619094125793332710,2446465739875663489560078470631,3188933394511023595,1268682334278509961662075405282744356752876,49620097587862929075411687215107248017396939439802931307007470,1290503615083192979090753774749076044467699,28272923431338869042914742311813253007608201425168603918147318108607925759]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 4120421067823359100416203367222611173270014813177746937031036479223915166421416934771434486152665206618855921906647763705494696500119613093368522278939138886914135121155079999953252716158080552757181752410066540647135931427158878668211976558523427152764474583820698316481993593034264782879424848710301869858515188723902267993242147301455012488015163952266156310488440390765159023570301376891139764779072215619587634867703386732020842111695984397628534677424549045924269558595162293755079987904096114226870978555497640854988246714725493851327475245550145450820059835652549994259979449060729389921190656213751160808649756433607558847014200252255299682876543387399363289421357814472903718968572745447286781770895036418289862665765145550451596366265555252675796515025645363060760512361048752796347363313466259358993861109157378085672356070516168790749198965771319543883023177879701828215400648396368354913654527800021804242896195066823981560512573868594671822335164028794749704092821658799893519503793108219282742686408951922116890450681531473869277704133636843101049486452819061871529937162584100720505795002398589567232191433861705124282608622407884292843024896329038663318873025883159225807201622721247809474828047901447533353169409655692181287271626921843850478087088077890938691456760984209519963161446425069128086980308750537412963502512336854302471630703386209461748146770524387601145785498525840423824880366001567698211159985489161221236274887393157569045203565407163222866346979709115651496869287829240871846842025634271711561559613101392520072187689273612402019051026810674262593547794316059065171101574260612900973391485395393039276846857390802799639870852371861313729049753240011946776808373916970400930082310142100441596143538665503657485663664728983404787811477965667338310447924568031411983860894436161699252646504553863428793762310382181778717542211771265825463165329229936961829752848166078261303144450788542665860342136320809826372321530694055348950936526919478233831694505489099008965993570220110102364941825501553694241173354085286921343826926355194349773657987085646608590176398130308197495806903654360991799569962329701698437915087026149347666560596029039667127794562084756394727675318411696187471295722609214166444669546237816664261001737492697325479887728228473938339430320961674372243075061496755757069441083961809440643348955861448158423688809560801413880606262327741056120358711039583065009025558833359090375050333093068511027640509240859126368042428102861731284582386808369667686885543790126232611715679306669881987975662932401956312551749786828712615449174240189973579270070185159706497414435813687040097795985142776147125169210792632924656461445865419069773909424471547834204512364441510615095891371388296896430412161140015695479254706427302947334499549976891471160398056574775070197875751291161545968)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1344955440092612967553539946492660337430131,60065366544998589885165229571188790221471818561569707114286718,27278937134628216374358664200270730679364938945938953221038919234228506357,10393399612625164704463017345060030322269736694,739397072879105171233535015188942595625916176742600505,351022049437754282510779773249769146973693984945219239798177614767830128086855,19473460635525927788081843030970215,92085621026816779130643321279214529852297520205673,286549808087341027685748586,6057140818831013216862702953618224755900125494484378439648,27278937149439566617878798630015147240867108592732215500609799524002746350,19473421017825419955039991987949555,3329948381294571909229071597477759043692486703520219425200275062870015]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 54259571090409173564040263454521665660863079339326755714353706380586220589180540048391305207956629451468957055405115357907359056490036050580921457685048248378784280203848430217582153676859201218559563193037331559186119626475957402590846723130455846303019614938565277277010190364979765560356772935418113445654998572639409514027663534246978023246121141190777684815082103019641035966388653825006181572578783230029589722172982834484767113662646668369709807847406829836122478532619817077322097024742117994211829792247962085801517214204109174767360435673354544193022945850231637825618576682872114218761555512173783776524012039604197407316463334549314450411645384691778420495765743455614093200301391108372433246279518361357120979455942154917813730216778650903439598603018352129836554321771087906012906760816448494894032881508870927362812174766237441154253815401823244274022570433556456514446627668882091989448289711648041920910692756174201725574906940258454109265826154277799741581848142273101956806154812765404478524188729730448798737857601782931563624626031148711185012997728298892281504526624330268003968095178639474263103651075524907718543007377332244822392271952466355275239413959302006142014267970193859352866791487686475145027042106453609530853367161168703106599391705994346401474977146090464801481920318997012273671271019001145201288836018206709316580080255941347573726094253976971261581718216951871020280689354453933135233592380006314498226498144319457613637056901385173337091865342482186174372128996374102310380780764026543749438052126770713920646305568542022964105767340593488290251170458766893829037986233127553217444588237727538690669712735045982615316766345012640443007467931480937711422088712568081227538769456297721899359555595552108943943477620246866127742025036455987281573058104757472395754416835283235539709672288701026807756759445780555258492113308047513797584667483859774838809307333800039153953129729044462688336288836409377653726234520104509729010440581929214976546084725781747932657133635645661677401555260581694501805471685827019920212565138965479258218345168843466873699175372326791187340696333046435874244843538465800474637714270190255829645676065651482399583644006742159730674689161000828967706972415991511443853763088812359932747071361073728197173143359538472665118807217346487116485101382600210295441936852055404908213883652073471908696828754405289362349198271433993193793012404860907261555353085750285062802582272378462633948684715437066097852351320002722925148864937945602413777798518490436313610353467863185905083785582642545556998428194669787498950515075565808631899109641616074946998200190846711000371759369702163475006817763171632891187370062823114772638477711423377072672927381554188774172910940222997895185213)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [298639213893532476998537291,6057140818828113722493220260148743085206297066641268363352,2545511824384050247526508089433,162849334947556561258196760930844594352,282922587906628366620021017,292586910049059594053439772,739398899934595943304364659166579281042701762371441007,739398899934595943304365421828321329960116614495326596,1377625871442321739870793064847750491984262,19473421017825418928148898002751879,2961304915154183582236875903373,1344955440092612967545718418919016430653912,6057140819929503334746941655784957632503658147809359745530,20041338340673758318563234911179263]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 17497242908715733983079739702593093514199507649411514804352546218695527877281756973800946120864300107976973380139279854050718157478346126544870495908652149355800884553882356781390692722765323881704674918406493179095733322137349170069249172305379490160740006484745004057404870715893197537891578534474790177027348182782940736458002412131697393094644523649720711279078171205922044743079171021853571428556574564391336347860855054338870948998725211532663705260620210089201975157482322592399322844962989849708090667692202590757372118796544581746769200549956910303360049491869614472265854339950389238089665965980503543436669865030829676857970135482403607095985925949743068287567353058063147173170480090011897192084320503718808642509052515098319914997951773998504233123641945727694039560256853829851075672031428270452690708925361445198709985448953577994542816970266166594458067358080085123816378919172195078779189143872912058219942501623813828052365519090065702036414418197406454382960111179884525092447360953515309885851451822021776269881238094043830939657654182244524169097936529617536685783994347674876144212213103273434539911461907905248535522110632211455096420200569762118330671607896396506073805373389344155699414670082819899902680946592164403806066927565805390645303156548101851267414880317452676634437905844340293542921182356413504047555431301100986311032212467023255285995891202846892508035856595593694834091375386661749613379425008279017032040341354127644185346653908172541746443792248271066096908576201530273129976112448958883607488568511902738214905730640964301486410598696743413787107383683445223851545408475189263766093089366526696290012152215295569356556623270046650374141254765358869223680788061127499504654844966293532314143459586604100416586446392406988962750116822064161269357795167202393882024973707969131611048389736896609034908769022898635765862392671605347448701965170192474385878113480336679078042536345915782810977114414177352452642215628577373423045758846878268112116547004598794393423192842248981451857038562659630821767342912910699465847539497115114499323528650674198333033860239684661374523636437100123993486839366296751751604753838245850458983073425673850834099509677136964165118881774911373699757480130102172545054385873247655197640460671760459279526664898587362565000569468920793614996316601627530397760056447128241202962575465961820316235667390880784292945230539656185783145634859317933739247967731208840587169880183187819432910394394940903349721965395269524845722763776783438888790782257819978666608743761834916044356929231782977409626127165237904861017634834352440357374011318036407696918766862838785974748631835424326944796861223687288998303196691866423462151499727202602822706754942265711639658933363211341983150501322186982618136600011058)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [20040724300645490296329928650707459,164179130870680293889858196625740616250,281704067636065296165818948,1161407129260459251955549687457698212751037063381668633,1155448224475428843926656811090792490517464661317899103,739397072611485338485630312765924626055960899349992291,90258431715233981004369865722960181333104518583234,49620097614821423348223091695008412021420160854857015088108492,223469605281399937321456135330446136539352243696599325490731408674432236999679]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1872104631154422751109607265971838098387086939531268991996136267510077649703580903926452794635524296623301506861824082926569687858141174256656793565732246816169706833188050856470517831781805777274736317721674531318481623804778483897885220981158722820184771026477436547134930727450558449305908784973049526141563223939788404404277614784689337174751183871928270774214593582327760138491369288559135190382986124623779990340297648169217982161391289162586045634295472598391396969498233911785763348963375465061556516494047445892882485961096971236954045159406924908495522530586683709745941312557075510950194241425299366037970937433964753929223464360671509682062918707810913384045702454188317854367481655314171192921475037653560815887945352652038605859390327294766491244444424752239441218821914090141823271765554828916998378460374045172081730521250378674145438019260585524618738801031187705136664304463570958176686127561961805243810530796399160117459675195896259026281058220720884787783396424256743700071049751807553683562628591206354590488055841563368983996503040242376349971821111210982290374960029258158193231946648951430937423281138841327474942335333082400032349252557278901349172641328409835059569859943742075765523056325835158667126909382527154036090652423614262492656673516389599237720615099984806516205463234972700311608847175805181989423303637353769040794238472982227851064927729689279573215705520676479747901595455428248628256945449808292881440103887632523847033513411954511478857555964536052500001568980435580036492852201143079753554091397924032931809757830709166305176236804402459727209546519699361872269121341159105661215185215738193292738945713438528482316847670945790079854950225154815362520899040039183201636950896177043734384548673880920376723821057357417784543402543949305042783834037760885274638334188131381649196328410045925932983248168784633278719759527561308627918338897622883629863548723722196555696941604942861830003650621492569702479577377839331720448963724838464464377893984732023410622514490671068066149009533764731674456085878388439902781204529412957367293771926270066875301568483041749992687556974639542460798423912234816979507682376860553916266998996972409892889379498393647676853461662668385362594796307799919589145103572525863899507469147123423779128551973562909504445658302591004566744940082387739497791363790197992348753758945691198555449131809884872299564404378366246034324637617819326769058057505336071059120326134002558837495987674982490557057293241978278953893292080630346154825674799993266883968887421145824970659213122981772407201139774087756043998698083526782568060527974812960133791687618233769965848547046905679114100183621702105839244656685421184705066352236067880139508182739306342747012740116762334717)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [77540817776315112700146305710402623626731109479001762517046311,7332198064575157599120929345856895994248930349866791654590,7160558563998044013769415956373277512412681448416498242823,224887064150677747962991886,2278040605011366124837571646738,1344955440579915684610015510330307690190329,874091621581792468194072156848404000688292933515007485,2456363214527776742886988830206,290176585582277484707894783]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 753784056463028996070728984853703635122275385660530441495642483249644486723930614394138484452168112694184307349174863656347792147800840393264861305490790426204221965636550913975989400317114931260941796659070335167854305590669953058767767740069814342793137562470110037770942626266853401406719158356959891928054308191521585110663314277720336363548125893252584874577461571700349540844334255466156238862638628077766588010187634271841359362156096765697761568590171173203898717547881754718630347108150371154575905902802240348506933243075839074720012691145299913523872234446868258051509195241969948052060875798931184819311210543927168549616067451168803398516986996188239509672878769373781132112022733835357839498179388367269166830393288938656806655789923856434952990964250460786114520154474488491698394772721334568759766952812434898411034716031211153370201366112391239331357695425887895482836293963393136556712955227838009200705383219896703449549234656773772696738853239818496618532123467675121632130584119531353119622729324202550388582361973649762859724735179815092170815592588158146206743041309180246091210308759025670837294971995947471476882590743348812441877224212745627181124231695132344282184466090729787995167499948902110196669246174602142913847431413013228742740453006092252870231045272865000949383646058494820895274329530105390995247775170564556847012787110917576506326391980460034021886714846719847184408795000329643830177984710544667399884157215730386558737251114243215857758834422031832056242796474408529118996989625895884042500690682974996802001449824654776186296189177457775150302459926677584351665401068640258350203948072626847621915932091835712127067621592307040413183974716610137743026271435522089359351283329072001107957869889353247958618951335489445081596542305972472699488540417449317350026314131884946858901239874956190845826645296072544088915284480349642145384935429654998020720998303684714995872610207794063909614641627049384942891704156811791430078535730754836106922366271147953281179121075676929746445924266147769217264525710215612582408409819192478262942039210415184254622179911654085178982541535004439815008208681981492689305858554024365773485223333632216027237139760106954938527116137653019239661980095421157442317505017676111618746486806435987510684035861031929667545840607260598683795451830429022661875306971887167120922182848754966099728155519815429643746050983521146108950015356615525000156871491189689767610860211602876549151157054508380627459626496754807607160593873152103083736281143509655452433700000164609557141790382051982743597888185159042195111902345794103010819960062481427246103978733735344122372148214143074844821569912876732902574707002418633541182946813755412043124152140472320472693590930957289819169122311034451308031199464)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [16593061266869483604932888209798622722035176961,275661653282441019546588674,1830662101839409744287591752207122152040220462649230490284140188213025961164396133,36158590867989006243551,74445774203715785926653876469318801121,1344955440092593084341877701236492506420998,298640393782505882844223269,281713661744751155781785383,739397072611196737162769204485426441785700535822112574,406487236911730932853896826293299050797281901391664251272923862863,3505987652402432195911771838288,19473460635533750216500765329446737,1006415144275592858181332544156144275051210980824466340127853076224282239458334531923290970111]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 32754242569732165224610716729447443292279828159566038858053053980873179463987250840084183379109792599163745597994798558356993585817072400620028562236920768498521464462416436859261671270694579611421084884436273650387917599104162509511432040422554192703172782593690268457546768805781307265767922608322859325712203556006251387211011297473313504719389232404744540826411517960020797687999376243518164356650348409426981334150427658089050002563511584253435052696330692970247531664318144046892906145755002345143524375080566381641531133443239655592544575450672259352716294368148804775726223527724859414852477669628742086016255186874949513360941022213773155950624748362967347647228648240523085911342004900566294969080538149696943489449504061419004207450012991605767388082604846936263866980056555758243443026084560278239967881386456374516835779997161415953569851012439795453369163631003915339381255995634188213049479970329252330104270677540312788322385111943364461646937531932456586128117114028920463714604745374679607619861643863840123674082169200328086151537945981054457375078686907749264326608326134056685620654399649169771203834197022634137752943330989087356994791042406434927914936891211351798410522132932893866775289992178201006162603262088835747537872794188848526488193031099102241940088573188281111624485527989811086444214908434019068801289140759748855637705983931066301535561144501095316916485052958904525530647146024383667132599961241235245352886182389250879149664367565609352035443800371649355982760986291997164721377450214646027790159861797148926427106953059181357329563863120795937857234444699502728653152278461303012439583429859214992364456964332400665167126985528546378131468466375105653429130728891435686315864155388753719070744391891852853187676026873406664755074331072385026541151001096561083673694612808887189051130299002117862320478834097823744776494606030169428070315009116618395969783306168778472713973208866339468886950038908693573803104037011760843970981591726839192990327331187537322917048656757052010757053031015864018975438660604282031691405381333514696691890302450666535444049211413241018428562010393025858592347205842831353877931662892535378713048242412426484145048108661413850850783297269804309622509917002740787610676844683790197848267169026605924648593235196689554169778574772327155636632208833629665316622760579584376028140272101884666677395406337409088141032550271763432053339063383965286429119019497074977347121190329586178478239732907241583934822551106649686877205550239252820620639235318462265584801403173191496959984498172295590014462819999099301707240055731503208973982974589078914737297733015257615542133311855193918367924972486808716696423185156081474532291219678007911610856426237376009982642611819710732861536560009581930817466081447613890697816)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2446465739875735553751723039008,2446465739875735553751723039011,1344955440092593149624757476302955472312763,1344955440092593148415831656688326297606623,90258431715233976704439600163553325398465476581868,14996791348962929226987811340796979438855616983978954128568779073282767405720974481909,3235583631445823606619061923554942735320275918005381540713235798579711]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 873561471896406624966762652523377530325037880177557896804957216679860940375736052454992317146683747924470049631058425969138807142544549608275688133201234503503465282624872667109527412450461498255047313693201567618644594543821517721037334193138336535862640225323332753847791536123770251076113548572373162464651934315349873879071887244741538417783703325096448220370583445727729790452884650818380559106630896217564287921224499027051476352300888280098310456112069062961046726129907615541525516331564456378641939450135546913264581314703146953528606240429832933563383818324991482531829000510822716642929516260717390847737255719588544926014158192223070335834832405879947334260482805227861083332774408500888077993184378832492994507638468106628818040444621501136251725930892975414274086698533716787138696680736568065323058455255651945111889216058162288087750794692657078700942448018849006042116939074784682061474399018954239669919802658877113831905053825252333658498592497259102652589215599537471347063805787793362773953680146135798721523290745944844321246792755932545504041958883095959368790094398104848939488016115452487595058790108342128776429240299277609434962043123711967646910121075094159443324006887398730154838506370480837672437478435483829977607443117328588377288734501807662834451791814789276819039945740074373724316219715604667393458771029723416169420844713623034394259800645927561325406104484716445490036118400075383597686728154574266363835803152825482583553994535408409336439561291666020486657949741646904960500877588654929025050545012654368250359343620662818284763142078721930351934562370396402481128270036430419057005994388314590492781128026300098049167394607070032860462416884162326145593199553651712785874316225038576910562056006382774891869547906905868331066876549650365003962922398320672166185306796853957219743870932330051906692094075606564845773586127967312223297857765000476602225079721900237230827192766321632912930465991560077797485182737407407724749584994517619703352760299606360909281031996349770158884359506346787037422396060494359510063184177780514336905809065985259992689418819379164651999304801348600394771483147951842751002857148526771254731303186525048003484718769019007083690870022607821093374090638865429191171826214817320448071110613960859112515682978783216838551510036962404757445968897641929296656745476765294611253658588775201847821816467395230570315447518482299107074910262535757528766935398005946872738919515420124279545022079971339537859042459054061281807984092338178270595498921000780547574172608882511305984340952525275412460489765739678913688052248903681702626718428648842131891731847480855042950048115369715867560254774079327623556934084688632219122046925428980154911325961473505214124522470283101319643619113601435692948888394668541)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [441045845967618198882394979365383191725670278100928893259608316588,164179130870677866740951867826720299877,913002641174090425492700117074519528062991559526800232,37340479560588304374634,7160558563998178046944922101102332417808433387670628031341,7160558563998043627205323252881482393534519875450858199918,7160558563998044013800653220021452736094716996252395985775,19473460636742381014084492436495216,33647762018135916796795,27941599160190300252467244813791281744861727744897980074444421615320292222,1161434535494184782635366156073672465746040431681362828,41083562173945353678047639528101851855643834451301432014912764398724832159,1344955440092593084341286558738406859594718,206742402642584468435950568,1306843150951942000822411703949533779647470,4558164042148633583,264178645171787761110273609182471677549417665869786252344078941155299289029619,179464684914691975554412646219634662396,808237453617679560728323517665024330736032977000815613,406487839611577241300726962261746147169158743188865395870483799039]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2363888503036164270093520782338548826337761586798849010967811989545460775964904758401556694061864892162768930015896909248993373642099088654213108259163474484658237765055501690843158297597989377242505029711006644474807438865452804887215384413392343593658298032703456525293853198774591336799366541134553505778030052719413205514998822539096670189389275911800713840224506430264408130609473964467137334096823830898523019870286369886022227490140216468153282926928340285435789904548927416592689970750593335729657166268496523319419739578584667253852876394506901761016012456066861622062609929701848721796192591723439997021735083237262823798733761749745145229754043588704244865881212853680594071726788231374366349984728483238646443386438641041204001020129411160769295612059082277996046549273899106865477314315724978853098774088913994507025434948896296869261106707955992571748227297402602861077110374523140789919779446485377264126236677844959021588161438750535767370017844026468374940466852435124475907563473726361544106608516185822456881826737681115090156001835698904168448127020425817808982984409146516085318714566665103937158222815347446997472740287544955264717423999822676609599066108690181911367589262656982988744201436459150151081182539751409966196042869156366735188723622558320555154543347366034745440368878719614232055056753920751369464380676982875649096888236764606787449705175245225777208461087443846972250864734654721680383849946935646543166222939452393438579430403911011233257560235898608423026451623395142977407969600701649311457540422538980807566978988166965186963574180125659057558396130154619470367083285096608368146854636396920075678081174042223988955442505123590938786545096855802961630348025270300551919456110248333181716929438660258001470235190972737323587614180353298565566898349327300976233761513415975200065772440703448232534978193360307045323535734127607388769409402916288868885948605635768950734764610372111018430179881833545077888510239680638361195828997516988556647652863683554023468545655402903832062659846918364018278097406387029921185564385978362946629124728880918167912372686174462772251544677694230725099156989118131283037495522711322724813547397229527492533795440367280611193066407981289616829233109008821967396376149545785077095348525508163709088935942504938759379519154358244681691561387030259928307445996016670028360589209969816130311054612230913342259909967131823113910257488099275024576551116720722750475569635912275286175482344628600029466427697659893039404232184333530292750350888734370097631277730743247495592549593052911072101978055788558258226644857497959988716802675987368733129419503848615391785751210672167909482907089837801859664276331616107613676610301007622082868818570929651774150728068706760246699773788070313011368609532612764018040)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [34978719823204457110551,3441134989213031681,20041397811362044279892542343437655,13158076750169312195929872600905043488187440477,49620097587863657462335026074784968450262247336286456338701697,305886717396264994301402499,4197744124117802372,4197744089489628549,34387919741636398407047,32248288880586204317350398880024706192704496711472820025020071604876991898,168166246584135886601262412845383277984,27278937134617972119806604215956741584498236216587759230754755670038666708,8444830166519123240092105497934623935281725999467120053746323772228871527700401196581871699451376,6204260393314041083163909017967516145033830888834287918591]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 80021621292788988051855923901198222362215329172405104558953032617747758155120353758378242734976209068085904901681821117183884639794236874254186280658193024630838498548432640426386636587720690648446614062437232459694361124288095793907945042499493924446903185442820132142761423775014765330479432297930530172284912183616534174448843097287028294196849121095057916031947655294443049654161084570127210135590235410545063950246512564900364012718498088477359501299571350566877765440543711547884393387974994862949690179934652558428150134263214067270952212469928480462304759205067814311821994003209631281369779332965751846844694073547650787794840209637139491233582363564901366371320578376193008065979783309261109072546764135025604896331283823414922308708139345041422332613452573098640721043959423353322799247220903761406062718474850565779227646443808273455191873023480117219756879377397460280662193843659114199583633199404803578043438712482007410227831422854179598829395400116927540469706924786449591449443639422922868730050292313243598376656300122784052502752333378039874090528049148157071145891415718899480088422649898661681218988904951582259802241241870706146998514950639395421482029213095122998132886432506971908710338779276862244226560893589102943803285270304790907695167303905525369718827371204712032277161723171299605487658467851201448590766858012418835933512565645796078256626458987875859087118781077585711584011691317832631439742410940788787410603955450710574651140107357710123856460092099101408376209192495714398748167490244881702742962571258769792218884452123194798511594630911187345568544182544582755070659634708144932538648882774932295329109756971091784052495242945820456992326139546172485405397252004147202283131584524476329093315529882557422220697044619523902689058647081992463668174312922999833227587416309156173644864513679585951749525579019647810113355435718873551910076651256428815117075583807432619755327538203978074181689779118984162443366696233148119418877896112579576872696204973720152111374317157879213298065273242486200023680815000647404932032174914804341010348134994112986933893899243240867881342320326333157419475570413492349160249714298593953174414436898355017218971999518747172197285834482924771766422578052178560103374877482701802366040145841298149709093325244663668322725448158893574193041322047107717246376749047210778380004766370441470357056976885726110253832025316483735788362714748148848070819881089229367470171366374906341302334335731269837211465947503035044599317524126002479214020555451903081166966114189997793373145433905189763754548564576445285903963887148963248138095567201178520977692239645702591717041840575080424996475803309570173235147233165474336888531721162921991401711195099317180090596301694537010637855415905849825695485)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [25385800446120547311197,224885883414924250289987371,34387919741640693440301,3437809562334880016551809976519092153241075220380357318403128743550831,2377133843235266624461050470260,521229987110774,11017874965238685341002841868238830906434314183,90258431715235310394624927467455305934700310552540,159526021064158738244112953692231491556,87700357617229521025790219751987123613296700514285,1842265156935059471575964278769,2278086541978758059120802390003,2278023677836138098403449167862,14118260696386582257110675438886911]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 3420645205464937833806525883511655313852926474734939464060591233950747432740254763712390863404539299190087913173463646606500931598195509566281979866634143334018915902163683884975577192280695302856367018725530266106206224520718689635282480656967718078782158874927094927078487960649714396022142569864127902002524086944903370412708812224770784852937820321985838431873813922285246890129686808007040441170821336292926590974802623351216554911801914331864900715832482063028139294883441372108210610909789875759725081468537193264576252462736420122619980811275806635853556360373281163563854782264617627431132761273747289472098244808965899747045850208448449225142100418176763620385033253260275844987678309775685678436443541067144077953125035881968847883656006855166617599215301846060119676830546352668437738245735363878870381575706453890747904585448537298288722663754668358901352489342816061064229292546606354236944694086272346381646431338149924682990852451978379870288804063980188236775721992048728584400615646854788220297921617324933539709683023623946712481098701858481369872559391986690752002889029270359947145918475845285913097879602927764562458209319377447175545181889530452242445496092933816884033048677819447721995413328069442895860485561828407472212261073670673000222229448160830673516625679479450385178583361013249857254311498485818547769571293814481629705115210889828123138509521932818072565942728843397697843283158245925822208239947626008409697946263721871105227530425395617524690917284589538306291226517349797961750914563743776255110490063848916791672759726943144071987550378701829124095430026102786937406724905248078491662131328056346712564234545617416151488560594187800542591640430027159957123042944270549316236302134942596562990841140073116076579924854633494835815857718124723892290196122813784550670920121028235809866706446196548885455114823985373050262126658876506319842398878523028542446155659152602302050439595557110071667552954277608019517046964359649898160726007307019693996140625488737253372658928189825547510497800735968004017558785554788230413656156303003575835789527233632357332068082042368019678655289026055159475474010435845207082541786248048592396709772696142359992479122095594672290948224308832471609804960212025991889777208338779035173295320046234849567906168655181704978395649791117969193089934362498517758567586232618421508249582495356416495520197126796168955945894414986872494961007181584763033648089927772901885778914619247073549096434021096785848128768111073588024666000311801146113859454518188801466739124418605108619946939752035070191512479509858184082953626225867672720708207649665461728201919892116633825558740184783007093784979364948646442572658360096040451248698779850902699673132436501120634599908405754447963313086525008516142274575057221979050049228770902300)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [286541542846814190713561148,296215901279343908645593149,1344955440092612891381915268948990316962072,406487839439722223673043288050118674834295031159784546346091143495,1344955440092612891382948989178659921650089,406487839611577262494731197351434852400627308453532588996314784188,3329948382098089977220819920545442411832091944192297487343996403737023,159522938137898983337313832436004807106,49620097614823983429802003879762793231072435390374145854562760,406487839611577247513714901263388824126564237131023990579377988082,122853411114542256381644299936935525252662009538646447254862537034533649444411212753822207]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1540905619694777255327178378937297496658500596475180473069793426444684474671029442261111912600268637855529267607058420626575997207535174237270226077762335023962799386576871080307353819688163637671951176394739895861518746403696445930089633155545004378265406220797879502112661182596726639435215261306679062512259800043982961956104582442232537243599085820171210544012387873490516663821233736799288976547604811289302157489584656383167021940934836600541690375461660159563606984907526965624515344831776893505341478827817540997329181885936074007911307155066827112037575494647134249820427814862838691132509456511067249712050755620847965601044952468947527183261167527198944139613473370638178647696502343081991332699837268652256783248698546385835272982630613112855092399147488506341661542366699198082343505642101807098525783201616375384122497610759682722933767982824759727843293683047660286044704198773295412196828796413410446827602835109665568353590932039411312191027305872807888532620953020896764226039414653664669324680967698772762505370938693073736286200670342942309688453462244625529527478001354064620353480601056670118235028796276200383194446473539577207717359008216415015096625867001505683840127258279833567888841173020486287809907575919731164632011626154182195858142166684044987575144185906896217962679586048011587182508161895926798363607148003516810687489453139366750387711876183308854643736745222074408309630438329112416262995852630979588448905980557532654003011957579659253411745311755356146944932136382060381926164542253558908866371054232110451897251912945610199940435049076597839924286433650257900958763743248268651455817601631543778854085408164528272826893644367395930511296796072995955919658207722905816394820533063162762068784718867418254476831484650430439222613592856706519433829628019570991378556219454777901954459035666943665785266250543445968080790425784245836313155285172348675416396933156629957191250168165255342139523081833773391395613436892487388129537626961154972854839655651459652170675668038347335270331765989691266656527716934174835026803331222829371023746377546146773071047029627335866148506813890438706223874606415213083079397018694180930729108002187953185404209327689629973335355230802416910646083029887386239760257857504716185117366428892354675857203563255844161570348593090163853274865696110826705444554058669357187502583709922669658507666035060480175880952834230241617885630461606746487876995781669584492844774794102771914545083318536052673852778925120187015689336515961827745396454838984687469299917816477330311477636181790729210106844834423674088220242907425295955925367411136719924667609388656860236500072575378769797959504955163230251684235758178006297691496138912889393826631917855184662719897647455404185553884052926707307976789345358304612946993184656)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [709462961361711334192799969018907131581427018106135314,20041397811352746940632052199252787,214005255367933490402616122,164179130870674239963420862989722936124,1960185294871335021176108258223552088793924,802255893103703891402158250852721132429995121024885573,49620097614821424106802365974498056057685311798386754686673753,3329948382499775289759965714063625770929347177955720988771036300764008,19473480442566556390190639852479344,739397072611273003618305142585279565896453978315809696,69063669320143748763953065834265024600494019208098,739397072611273000954900213356760166377811614163526571,2426638141161691225218866045870,90258431747937643946369645481023503222043307271117,739397072611273000954900213353126452853108625332495349,85140900998223399493826491037215521309918581842943]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 120353994483482295073524679656464979305392898104042577079153832132722532556222492507217353224116540998425186882858579984367633911403030204621031363949564991674594363864294708900787881029208884296390096250013372048763098232557511044429912415545827788615359172835498014816393202077807933418371823721525193429459026923985351254455812127238779300128911920606039169613675947707880865254527094737865760328735161658355985072188713027205803529362115554748202222162323698495537542250738595698496271399874789610149038777100518337967345468750772671002445970062225030668508194844023302864987128726342392740127666986802987686467508825882716100825711526146053154162093746800627344388782275229801133288631552487958917941215154980024814092450640145598917259850543972853300284642560662566827044642253656796001760867107335677738925681311788418989948229185425998800982992844503884833045353812754708313032627716899067353527283616157372741665838542859728213026331563429043525603850842790712122708335864103604640455057435922422995246325618289450546743053291120187848715936624453832833214938546173856743463389999569008417267435720528825700259547656375520118699380797399594838948777048918043832372468153036446017370037449574418461260018654718464688774145757585432693042186871203036621548018487323604813615427488906912214882149927822347713110428343995005083065591480986997931506864653682447465387463288860991550293598248819379004012602640641877827788713271778365878257812953399754703929533125653907437595779350809611716530956294351939105913367534194544034608955971478912314597676648317107628455164922923023955776551326558627637736460049451224227625179427566919797086050060149324607193511210690772557909091162702564432827582130690394353626545321411085506891156274105734966955949477256191049998287734180900381560797659096176414111295577737941838247112554086132458703530478654136003629314874532488729327726393448901175565698423451195911136836633414518628890808183487616540142116453610774698469807134636858805966766772968333038423386449013061194487778277413059771809525636376563483088632408573573012867408016894430017305284364693473515075007969440774112675193084537295169747963617407965087374188537844198754408736910664151242604914723378803228315537032603535457936082588473124987478547539443853143263331444018598108081935982070805472108347872440652961279318327890903349333988644544590543914884796085651850468853080827096657482553463857460103462101209959283978702896635373289296588137332351223017552039194051441356096016754978210108623135759459099740075595438236408813601324255002868440445993784312772675086958811028973153249366883473929227555347546329395598438656565836540367665679988658435044256442213499664708462748861759363927922428616598533614525543159629339760404185145139331653907217997434546989696475465173798353886892521425696)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [11017874969230669427039814340291376900054836237,2377133839545449492569546810495,19472985195223481461278224681526406,6057140819929503307519035390077166470119213415916842247306,739397072745300696718632249765279110121974293935187093,159526021183000982163101431452136760477,11017874969230669427047067895209064675103073520,34388136041979042784643,34387109093712060671366,11017874969230669426974530869445973301720901045,20041298710876760607251842572084668,39758831282787085823575933175721946893773004697460253801165504927430174152,406487839587057319225236094325508063909181222333476844614549005823]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 97355590902886418502773912918675470655482759575219430280717189723928629103230085032659586418145072093065329754029440405447998031319150724276986144994077638303041810158379694334626034846111648801100877542181694817848850141475664364569598285589058237834841685602495462010714228395398936652862802447956411837842063727821790920686294520088847917783856020416383794979444730837535483045561242886895349108361006401934553607254222169956286905184273543043965833362292783106595926702243483763286037367949406210663619384474424991818413297836944442500551506824070358018883793782835982651313464673100092829315720018793969132884492848714223568023835442751343182407167247084404347305153935022068077953766483581814056043882098694257831685346313374619051272128209891894882527440503449209292162405765256963930211336319823826706551409910320248067418852185466053595285229713074168830458496624072326317022235412226214866421190158924375268729034255118904240741145429675982194078240645725781872872666942648419266447002543553313606452788886173226258120654246411987121954097503401142622196102026095343518196025154246216671624289165570374376319476753174865769361732826297570863883270694671319745779717380608781809747819940502829820623908114337044846004875696786989920847333866153517690711320816792310854647078010052075871268633370213697462133978051835826967858858393102032188351976888667084679791983162909390166587745994903886999043233559329505364828227329309833047135662194066095832858712640756021616854294016463773327957781900819093025188847526290261204888131885755531716846035235143047286819350152286311585581972512057240927206552378200724165619247901461817401235315129497245316217342924278739563811534131299411105928175812022582498641762582505748823786575279143873480501831651110372713734169481295332853422925632891304619932791633847994396294284695586738274682326900868940410838316028002685576151115084430331096470380896388013124922628869772764778398176487640192078906448576744086816006755084080927600271965709794715951929049816074632694475502775860527916479659601565718234396790327533748407242320831286752926125519846761043020620018902031000952037318142672660971530539382050441746409076088862272230479428911762149979467021118426071153605855664347936028946931804840518656671229290788524906305665769933360836965639947247949985226290199297359576525921208611736639439808449246523680673191463301835530752254888213562433570251851271320209602632526302697501530289585727710599146758757184378139771525388640619512876171147723013237574738972828427878230182322732752663944705748147119592598485957324493078408113505032920854349287853941335486137650622729833603676628017752859476288746108054697868296629526836528648993516236477908548211868821773865426889747740738265901671851396638071040770449490153516946178992)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2278020050173145198672265733709,1344955440579915701534976912774166662735450,164179130870674239963420862989722936988,164179130870674239963420862989722936992,164179130870674239963420862989722937051,164179130870674239963420862989722937053,164179130870674239963420862989722937056,3329948382499947087910201856383810782044440454948863882272988181325622,1344955440092751607163286725209442760615738,278079800105608652314371920,2545509406679948955244755412817,1344955440092731733625687331988125483657118,4269828090331588518,11017874965239658361861623982728770039949027289,11017874965239658956084939033973307384582662121,27831171218641651231775482634916679190434010182763119267424986122521241599]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1638218487636754768517257837247350443950169580511041257840704857454338952106510813987348514240234389260441303688582524558441426564490622035787166234029723516845227706485379973891012577770385707873752744467619680961460209302953530781819166811473135776275273695976274722883419932866846064414215305653254920496222291712551555827754172229006200367415770334667824353214881731109109585582669864927167386972977103914242017115382288811641571175082176512473730090938756450772036206547580639144925603062008176897258235655274040607152259673223167801095901137406108189865294435354684856321817902437751932450434276789889664336145024481799335913901988776610087437186959588845001103507736164607687219961655251803549857352951697731700334963717812915062893419905797994647468421885867248224617718366781910487132569277973709619707265697929357890581441706194497916862839657199331773382707700859733398807944322297516786454004256054545725143131576184372908976829295141414392114343975672150426886409576655791652706315922527102931392387720344991569719404834878341432311344337808220495878401724549400227369857521037626254664591539724727076774025053386640989813751957136821375400959286733738490270851546594449950771825051693537490260949938246800948520223910209200628509914462349489402538628740313010338895304906456391451820584660976722594034346425820262728029529923891048809014381656367661438537045074337904955813235234943947442353004104612948980096111187939671435762454266008168096971519183851526683556018580263625858857457336640518813373264884448426047679373760451638290471963526170475118014718700252357472075111329007965676124112223068385618888241591822143501300914454413389754324906010109358098498695607533356282809929203168402593233897319329789198516546698180263458887505730076846024762147105788507645938601313662090732072471243876288115101369521800671387108402421609060307072495820552974697012792231894143406888952474627523392267709107536900581542656378790326986101687651266124214481815741365482866693935887506017883918016837396689499015065657010724059431836749388284713057571316055933922492806751968974660869767710320614329183936042038527492440078605765717405812445715411825729809202997923182101899166932115361271001113672023071364379229369616580508129579907647252436236125226821020957056963611466937088413415025565221433449261295279834166203343652715700179419971521372469353425733525901206325824353582025850507540107568380607783020496235130010201092244969674530153061790733589024404353792653197503273626664633248545898397083138488599112126083296301402328013863581736204831996234328376103552741652542618678608735471435294566280588177533958513723417791089552377468046324970881467430377129701243222457744605093582941792023560586005014849191841703215182397338006128248842160412628520496730521395680803347216287109886079953017302334163882945)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [164179130870694791702354311685692844162,715448172150401225329597826465749035436561844539779206,281713366380624823589202056,2377133838807507621440463071436,4611960925595822286,11017874969230669258614685526634255914634602797,766340221563201385421859952865517707505487063538657584,11017874965238279158008582310057895548815698407,122853411181279212687867396190411350461810538547259447450970521447240447997668632764377599]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2149790721505542461847116928474430731896463451750044775807875824904451989900311636359590707334818799604021272598106353087949600580126086000726286138822908234601251239484502975169083720944425659811870670080654947262523946283886283053589791347319105161150088416509542652370914229837700521630931428391255786878678574283550968434604975335836364232604681342570464663510420436363420647333522406445036770266040777108384848431665695454184962301516128377880563878605520126818197891298623723900798782662217087496003478683453587508212332587296166028047502535458077403624560813072378977737510098865198670417920167675983000103789307614197980743395824482980427829793484547788228777902737404604868687559784156137695641757112677775404646577226069363161565103156462120008844691717243764565154833644841903005547508914753932796332834568135121933548011337265601514183363262729007221666866323745382331865925912202895363270974559369530963512024513753717294922753312509154117003323329878121760671962034398494025329696704534862516056609494181243901646694321462727805079905724519998726423986374984721455247357877776250009419413581275749477562185961379399786474168968734507018938245726788582082349011777104547380912143521050961563230466021001298615259665061167620706864399270849397585747087857010956779751637124261473614412490492940929477572798580186723186069585552886688392020004880128315149129488611047306302525378181511491380135666977184219361755978926863144646648082033489997646467997185768632541432835165159501417878871995076105159168528845564324685086864685897244108410726942239428610306879603567459716392186881335079779172485847840693489005187396861357206148163126397122864185790175542986185551610527400513770467255041663700688596962486039390487906332575298583460283938937848155847761777328321916601216040211502257758173205578562784928768843849358620671864998780430415092541028611462534973860174722386468247573761530029223460509179011271698858569938314634032487849107530022997466685347728878869875011767476493080301568288317061940936264351623812681361822909962469591828239657050381244470637164339191572536629711294799368195608832731836863434650992595323423504938717815378910691242456246106140088288395354061622466136957787768730154843896042845266751734111463624198199359003282531632906543588053373554337034749496384507383016095468433301979951302677770023798279777742969316191569376743155278876465655967122048651002442930739796330399070001424162745983021663145629644548198923988383798042400644132068265560929178710019761313628297084093987897608505846791423745378293130259903015631235951283661662143977224813145487480390995758636984371411291329236385093189667923446277300521524838767718944731087778490844580644129970932952897036992813099826868225305798728528249542171272018283164573336)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [1344955440092563373780343709611809280649784,18904839966870992696293464899775067,638505388338215784264054950423750702102161876555423520484433881694,11017874965237955184160630722242484820583508752,2545509406679948955244486519569,1344955440579915608446212216234096505154540,61069702822663021475626525725188454587203334464284909607611391]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2299308266703316640700875665311652456554089982303035477107645396625914505407080959669443337359605777381058225708225189771754024804363381897871024653232845940208116177398695384791452987518734340071957440099262487966545010397372392441124590450512386941792671069997070550401641050125362411648441054909642552910417201902234768133758742126630437232921995667979701069437087886796965029850709223865638553525227978241228458456387353414207422047269771551463167323403455431216088111036914198629499185507293145480586155262942161087541637604769201075125238429573609998440150771746349817044814582524388660526312428809722896098099603065875995801140540643985880424969682597855074606338060484306803218119642727211372104024842959894178629596622791410865286830632338316771032248955915916943984583377052320459123144834842012205404212757271869044034913226771058861672265718817314176050473104812648699805627501514415080569570617521121113090575994317568603366120417348248403749075579280287455881521185789359835052365191517083682531729029487640501237519619086407076166973295924052489014529075511391860512695321936834310151741605808352454263771389768272111982179918752564426213324376543884463816246374357031759366371188295340884991076288130321291905516777220631479831035242765059724487386400347895565868524766267679181316207312131114509217685537880058982502311231416297618902780902694513596133277742910634887385411359927557151061235908425564816290362959605980907961330024994126351543826991148334354235303978008786140534869629107933877169154379892160427233753473727296625137916939796271401182835351305389797172756845317990376023740090599870593342804743373771142434364431040101754757200144726521112191971751082348744047493167970086285012821332511256324935652927544227311974392690034195892170936025395888214985390576770696285310971274016256699761189060613750684393874539594740225959884920706879064265886154915560178941939316565599075532152057571417384165111736566392986972175365338580128994576782685636586131361400731976506160671610909086864770699137903976279861546526226407769016059053032083045102678731131350426514747432811058151680116101659478494627672946278615707706954294010167171031525229266361543264463420599461021879532231981515683532313604035272872704767869919421050942654713248293966343178008243685902610879674447845531436233702396627005345512944185210453796746747563908545631641906269791654150082914877903479291438072449337651698681273965596248034888729646752646433301775140847981603733596853800253136139566711315181915560440211342186461501691016159266363464697458689757129102960147266008637066229139295246152469387856162049137300063487523155471809190481498750698947117357257732280189215317704442863019526754854671725512671432925287631326258076441266777341612646721427265)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [308312539073727446614601095,164179130870601702937657771615535263192,739397073012942344751373815881314960091906841228078582,18904958873188275416481305151794679,43845096471008260691071984783239614221356212762637037541861837308303601151]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 26095739513398735464432331983340450516539632496908357186273654409826099943567231222960539438370057845901638478052723247630047331198108857143420353830381460294105259541230927432283736339804222529100354133041207688335497317217266265725653545889198089103411003642339060702866829460948210956689032748449019089302947152538258161621657238757363586981407506835178791879797494241893845875642039870632481509803231710505286630126500384209653345952887578708993531618172574921038991477877480896210255238050456163825464036350155085627790474252183617721480884471537424360852491757292684733824988385979796838864656942284835021625064016864023894928413446138665121219973057015395645434955436700459480952553975003823187013609830462066365239624050978271096016171919150292246142416222339888434125359310176775406796710516073407475812213342373585583404059463409163746458258522594997432496502479304920318211247208190773967486789432251278275754011517961116190409431156554099899435047992128310781936056156051000944036259941593572511906605488172190677425838306923897126322945192891809052947987684744869455502908417617345212924778403838033950169893646682524321504203767208821734864363882849388155461413670079821404179516956603227408046066313864754538855336301486748467565624886128038094666201391308422813822721516946534595562466287503312380925475025602066932656966576359799516195704308498598616574435649323408447597641411607455573256335948222903150793977147486570876279991366834477761883459459725822158240085091522162453644986804497648910850421162029797000070292469331292029119023222705827289530782718388565863268973157810519397526875613491732612299854523266206117485381061665279397433403556932617994271590930440488949309786848053226504806676310643075256491714871814368152778963209767358731002831444122561905045262624255174718825815429339018398411553648353779823323838637525919488316105555245740312999858695813117032989192384623318360366251941024720075958942598259843835374276031876105229459717512422994244763567581161058601862003140936839044935830598574897116255974201281454935203573120402524165139913242544006085123712482940432668800662530197925603316330739988072600642323046948253686225513770371056273853608108479745287633411766283927594440310521824213821795734198808843548281237799752790120038481459617310371806638642312840042396203355483434276319752901356628262985619098431418858623062274040255793152724626205635310487382508813986845550753284053321756759616825390123883801026909184477516036298664093932162878315296020419549043428394359958991837210648154767782341266749149126628529824145233524098089484340969056757673453405933939335743370612058779523301135521048687819172777056870446805380583794715299137975450023537353940826460627414602149660253798448536221146811406223472)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2377126589088936125886361431683,2347409978647210714843208314555,1344955440823304523690032261321464325992191,11017874965233411369800181315228480908697267982,1344955440579915608446212216234097310560161,11017874965233411310379057068256905490077052842,34979134416093675188139,90258431715233316633760890926104271149156707561393,1830658483005377744439773464126211389736735001946081403890239172197517290739167231]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 32196603146596249665083266967802421069928457403079837823529514240070964506625297397802476421528428074012612485737107755374970687083218837747807664145740154626867977826904392173183686062402926250474175327590812059141327645011603220012057118620622315222381035871943222784595255057644372548787161945390133361084453646359088349481108771200394036851868598280209989549533901425275661244708396677528481665887449565544830568256317400756514523987927402529286531659031356510517548077760379679599946717428591590690794372627092670166003107132677319185336246486136283811525202096589630563912546015482574889189521013163695076271846072099268111731988032289780176243099772771490498550339775889791840725868718567645591527919720813316624821712672802646706826697492597357570851506806828239426727613550804079659802244893519420885979381247412098598734485875423777723724832545503804453657501362281088975976088664698797966683420532578589531667195416649085698012256426937943760754793352703268885336290625588638014273512833975724608596700192148185552660625188538545336844684934488546392841627549998747841844099347870121725469714419303009522491311741081917938981939038939155066336449741135703772795373946945196322737012159120900804223014771278755979125167129658045239232961221341060838050684321628727014474947293521751689293679536071862484962051497012868147017247362683021641984950083142565328093091590246143861519805441553631824639806006160440111211518578679556304622088943809957004565287121890952782093464997268434412133693264574396867767379239646240376155031632146129851721799452484935223635353130633790627806632973650508203934429976812377384006544193934450111785857101394240827775244288408332929821628480637378878932263345560625652530247246802342926869003414559693707021421059239226934216427531651722254605487112872207998516563064699249395554399042548746081352293792277197587845746876744471209386381101061146027612827213799312481002426935963013336081859112521843272311040261308503686373894980717491742760293452033485222905681557928373912932923084184478511989112086773824161094537323866616654086701842912477443913565004643017408757136843785416954243283749493853254030866147940186140841895379124554399599221822192937434566162183054809251784906290149705761672822245775253727278302998756114641367555420042890981466501197583247149958839914839200751785454538555005429082450882646154102036114893319501028982599265105190214304966973023966417081767353953599858294478902525856705686230458407835403073260744579834816835672716362537233988931681054297695432789348734264171492268587806763325759708706455240809902459100359251896232266984782677558383363651845971660704662233713926319837259856053428189339905302896173836477598103008443982999503841886147331019000820953412932684)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [90989494798813944612818844223248662966886603288660,20041397811352746940632052199190619,3747032277394583705,72318269132476684333873569123118383143934622801131542353834235,1344955440417656427128190161389467500900611,503607466291461,406487839439934749759353152874397312282589985211496531921590219043,3343439874566119113642566520289212898809332231904366950788309479321936,6057140818831637703069791882017840516177656616718862643655,11017874966572213237334292838788174126416916987,164179130870674239963420862989722939901,42850948437657080848769346009256598774111406393293433082081373860890341887]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1749200336039794953239998351212741481325485212990101001244527016192054948450442099146003075091548079878460612239480955392189708215444257305161172419055318377319041039730259697559532885579541440316222493369123542650207653501558389103558889609183919890747063542084003755977432029970110330870307454054257139059247888950435473446656212819644964171202112952762987505396233331070235786674700043163309240884580651070088989325744162297114919317724547386704915884704458092983213208495197004525319883453053016540944749951409473617446300425778149773193317952693407068446164305065554656909693082153317160785363945197675474935358335185813660784874884413288010528159436490662793304262828046706394851112029769474998863779269652826328457014237097972439561690030243931681523241216342813527182230307850751122028998822553415657469553392367210491607731552945084217495897102344318643586848672715214967008854210935198297570807416243580461542853290558747970777956006341293154446351945804602970747898601448766818532403245422736279345422721615553856463923903028536410870325430876176148722524388629701575685436782143907716749058987359585436056234714180175068310302488892816962249704310674948089060868132450615075306123014717875469394228341559184493584693722562056960815926820503565491567151553424026353852231338132555294893941380469414501683383475759267502443369904452068796259517164348348658206598009446541176256733549614864936203120969594764603342477289217342799522489863721007128996655403433816245743740192234481311622258654035712428814090646476961721659881605901009476100388890782059213226199472362978763730173189458544673934605172502400307708565339973065935772680110680911227901237550840849675794934249697239363288961460486292876803408667942848058334018507111242296578141051837266299268318650857035473018916439912055524214257876286749190028936752298384918713056122743547599081914488373269931790017659288036407847972275057007118817381399426391658274368210376890232560368437494991883971757733008535604777162896106627352696365124269688757160139747988600033327079325007926191934687550724099419093190524979231327257874897216162820415981894899426140501888732047656355675801386578714060295555507016591081566868582908328874265018735874432110920403951350237599738910688780567374746077960068237900378743519035987737672861677197863242273016656207766781242207141694397554000853261393108778224438101114664142315888944659858756116048089402167604418492320735085973638034580476513748846322564443738032397440460382474192285558718270119355171935623658128044184726249604953430382464219558172549319058619918420657777696431779060356282299460160188949665352923915178420062547925463192573413463941141867578617100808024306982123112467225373144831501826293563730123622332589541532543312866840895892878510371838077258812146818434059012380287006845963261)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [638505388338215826650100149153930769409855931731425110130361299457,11017874965238279712617809463252310175796949541,1344955440255397054787786300109870406562563,164179130870697220622220232510303466292,2901881368332395549986888512311,739397073012947791272660555041496842826724066284794786,11017874971224510658068750925663383081570268104,9465431857460340753291207190162565433170132565263056630733,223469053047317559749429685446643322430447054951577501078841356732102186464218,1572717114182552813994283017664584479114618376596908294978159244554103070635432699895611651071]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 54901593549696807238256988487997591664572037153023601581410488354829532498374190605567874608062705653343216194044469828754793065765163586272855095569011377449189841015611330081989985859187740091524229072133583458469225171592517933283287209395754261076986896893350642470489631265392933008441667895199925665117738292098275678341216813448001835374920702844722522606035759724356984148446469717514709853468094049003296954007708589724892673661373253817073167070079822378964179601466133396729864365633451514255745405241825585957063390509022406498756141044722961774755868866111317143068471520562329180116190373173121217423426447574964368906845899399540964431957959210642160164753254299682167292247823071991208972441056503428235457985892999756291358402219654696801940093695364528582648943439032615135975935389093854718496571798549306807965354503573355186332007597668926864494984848462504723050937938544977835155331658741037314698351048989519894032795044246404025792818501659074219963007503376628069210695798948308242427523983894457774665124034544706376600368274164068013234189471139127106059318358901823816291691028090064731494602734224988839722295636946262322324994996694309995943622398935154079452287026681352198031559221862855382903013047601537078072699322492665095209901495007010040014618022399087160718692421930768441769138521054716605389154027405995512363208592124536145636456132105331364675620722277306209000486895808492976134178848812092166468686815851881935701117907913974877915781357269287023478409619691809582761356033940555517254412749587258370649010021133223630754747799019221068382060503898002959773816637975363196041664747026134517201500581103216717904656775208014133347490465113678191097549050695777531000990716890017899236490468280429392664180011577790939316501470390306703788707877869759932982906553139574494294536705595157623020300270876822099190869325953418148201817290845473056489963389648762527355873276242165045605037268879701207714113398770529395523960296436062431139991582684140356726566575797936826818015274135055612222510020137716400893065797932778748773421568443389835363368505047831760112462717599198849964896421821428248983816882335514996956119030823353428376248600963566801042448240296726685160456749160566920850034164105975601273083177916811275688012483720701775271258147392540300543139192555753091730302777848375778353077157619265457141420164148231983861197539486833030596396762208599324279643976282901077814711373817628023398322067913157097637437129828451123887955094626732259222858807945468779812947038260401815819111893520317754065255009946201218143627451248372730880688989912733466816420978490546990383106977253686115503413012748133507370512862838921655318971847268775708327101521335404179477652318145102216013687947355447313675480229819468050734487609041114656624675916908)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1344955440661045325442473759094405571507285,164179130870674239963420862989722940503,34979242522277547832408,1344955440091969150471933383028385795798134,11017874969895283811171990207020890050451305684,164179130870601702938468430545457247457,11017874971224511252359768775222239135276823783,295005647258151368915055913,164179130870669404260142503430412924208,275664604040793704572056887,1960185294871968883953365574899770630370624,11017874969230832092295692969224753975760745955,164179130870674239963420862989722940901,406487839439800056309586886925090723717431059862038249726074582517,331126578587130166886106929910664000967647686126646628370438881433385362191871]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 47280327810342253610903107205499774176600109758339828027828663676885831646683553935849852420579051217515423705719684226981227502449388027625462635866124442909149792308593083737542174458382314796447442518636103581212900080383062062014249295462675411690196248253359912120318038774948457556209553681748755377145034243710557731631460770406088186038606749507784599006970751819818337012239865447025912950399082470396945883849830469898226071308279884202307029314982268227810413400767051198501327997651847198384276410879373243311027354571127030437739180673493770730278537153425604643021100961052704878693500616728852753221699597118611239105613707030377094316557160644611331968808071838360360489939852944951099015715488353609581546942054365733432466285565059861014428536775308550872907017144384862860203551350592208789801590456705812426337562754924657183826761825466103227676696746807384981842161942150966991268218860439288444154230693143409330628443521638148076693693775828960811372847043377482085551379982378189192052590240314702047343196086962834239460417728545741042390428091964524520911902927241063709339480777057388064959456867932388988164618319645437528786122943625668973484892022936651269795006033048629131869115964674141829868668327551285200148448919287283052082542229158441018758213996401610561486879748434378253061812421783133895102554785460471060863530995552918655895649012295493410228574567332406335631864087822516894983374791267373003879005575264703008542130032080186613806781344858255847602377673788234182540886895602485921153619501935908198752945712712443139318361659051051455959837710740878595580937916744425251687972113726696005265213684041452843704118177116470619612243478613439391923370744301365713171520699568252472180717039682641664260665091398009255812457359975226327858767225571971640154660413434879750561334298265831929638074754787208003018261880418083237245985464907336840555527894942431746378356993400364231640535580059923629479157525646529186395967317478144978902665199131858402759221065706197194199187757477138415857795400559133850184430269800687869681368494024092443594753180842659734109331386008851579945356614691852851917255153855746877943395833740244325049627199093550753548674167070916075179492304880332283778936308903725568779462060009212778944146124135154988043439485948020523120357227609523606463826279781667253687773970592443797586565699122355330711533728747275962187441162992977012221178131645384461828783246509110825060965829500468051116526776807482900216638967545244165971754283951660321357295954472696505094903652473851095765484960586445242330922102657093615943445369662693954282163648872808692190332985425994602235402778896934081826792639717759217143242814802868093358662078065893771535939531434824014936210936907346707299627452065059602714855637385972)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [1344955440579915608446213026893026427369007,11017874969230669308204824123812657242176059213,11017874965237954639465804511666208164642551783,11017874969230669308132287541618111363958798323,2367219433733125053542441940983,27278937149438963942384775094659366419715095045369768509538051430287964159]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 17742118574215228354967817116778110353422539456415361999025705958654475091666228822282100784203998172550277511971469540717006344651798638215114596207909822085202488506409309974280454215285628006964118204830509492376404081232037976891854439350620424820745718472098803230990614347275442401846614261145070710505568598466137702288784906078137240630729433274392012158415193582383800959594206378619464011135040619250657047835543622875100729442185954358816552211345912292552159497220004241162331749622361507543223716695533324976975392870327070637646600599193024000338982502394396286745355753832400714440099466335899933726138552506440887753212534146977762904794683594790751626217006275455701729445483712331288176620454756248605103637983776803824115473057113536057085510901117235222632744512727445578925516229236394735485648989989841660874689031532901238295591684311964126124700257501637290364359614175634554560051222219288175086710221973316239245125638215689934418347549632549619811021867236467276005855615293264701127666275029528625025710169121658671058393526533799669257354054665916228124223090633814747247944724918951366195995793749283077865774829312102525804198696126270890246361631362441879294933564350814228742001667369339720216585533599488058312789076337385543466819066935145264590029398949036174425940934450485261013809094382055131039703161253101849124904330226586811198171533513843739247798705000770934304344276178736949666937252475358029787924941699029820846458207573893547016236017655981349038343885869861264068876930186250377844659245057632180473560732219671796934718572208764357536971378446647988180469229258029319623374244580042023436745409375331706857663904669788323870630449354108215401360051602646736806133155729276277807631074574048831568223883850573049803021172254594337350615459551259302500931812001075420682844470755301296649974510204825242401261041287819271502238896694215075594538442412960298004019688177138204532385640933187907357973261150346261324670918811044716051849669849985079671658538799019831066735703863815233348406421438952373434032466661750568201258415428166519266879233136899836082398796478003533059243782718651853425935355501590264225687936679562414335457460075603162196574162949758457032987496278883683763446569372381596481904777726496372386294931356658838987999830541293117544275001943714407385480187383695158261603936117340105357590589850136917463236915718740060966795946234062034725016533437381952215655420697058757617829375075756713134875344723961029053794858507474016317456285867779178869959161973453523106722654489111192369035952132624605635708275397432744350562395144707976745332009762053985122492542350049563868763522194223518038754669890983878040638602521605813032719060172)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [164179130870601703824038350228517648614,58659295756273439936303357809263234487966501787480100913215724,34978161645170427623664,1344955440336526693203278461549994489477600,1344955440336526760903714763969333470788095]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 125341044652576401660561529700787254619666031111079311510905577991450125696345244635642551783324420107247437342485398299331240636424846748839884345554191743570628536266317600758933003511477401269234750408437373574299052795324317033343833913815574712217710339093872285921765367804320337208235008973264953404446104966689543147293567902332249474988837726802504137048620213154722951258898450391631547326864330893473366855062475855596990255016191437180499863379715178399836098252793113319662045412886251664641061375601709613218624774973082370608892212766691249398478723535124696074146051609308641207479255122595566841324477358760927111545604767824551616417285979899114354904938729274766149450385380402243264199291018170193327170324436345867104728564396997429656043834229471253827810266190107158392807421295286195419029048905837678625623292028715644765423444389254852566898740598795334010690462188202643047625240144580422518450011465326678378324200274383602582627527910320443636524134949929007581963472539509469824390303944756837296168680231009624588480141802579457055083577936408106443000043045035970988148600840385721633726801909763683367069342189904544577886968167288653320166288482195332473929854511544475379945650644683912646534254894542103226692779146344571243511366456077927926436960970466566471412221135717895490514952333188148242923292532597491461996442489781548669456565828336284299568957103412545052933602790382734363992067047558440122532096074651070105066620299626345107776574719001514404880397506700583527130682640427949638944730837675536078535858070291288781060620595953253057659591077222689173752368499318464789956974324845163954517567626644407250926361857533252311921884499357610857605906498957119311918805164850011892858993820536609823349120263740386585320878195747652251620180548967658849662472489778543960532410646993775829620781346037987378948826313936059301582152853804336119480192866211937994526828866047591318389835414810808858629414232094905261895033000925184520024179860044219342406709052429231806637973032269630418566082609250283444642772048775200913977882128280389056098478821483115006480362046131038062462478852354991468827104634939857322567460404938712432019160362944440608147269305824094062308117278301757685073070981206115138738320662738709044058242892877700661581090639104202444402668387663785651965744356761152000713858032707237950528256582185969334284674122595292762155632501058934050978794161659855271751889917036462763307146522853129119447964206037045118590385202309841388462853698763706062112176884909766706589095316408822677020435816350573611061356717618781239206033517034181718021282508465740933046552107042482547935973613937981582046012341466333483249968239322020761517612090457351066019084120381026434657487039228778643463692579761445309941303487117401645993803645693383686803764161473304)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [20041397811352747048821798691502862,20041397819832641584587378769099535,20041397813788012486514232895568784,20041397811352746940658441820666806,290177471025944637277076407,164179130870601702937657771616608975834,11017874965238685350906363216242102775232068607]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 1444153227588563619768804206898696468420051645571264648400685235169570556570678839236365338803783686371279115367016986824324583691147728540635376199514389926475106217836445624929645894989849399349739780615306348631781725534263724712546444707010256625760944935730533555080033442088785508671465931888629577629951421249705250312054661816208427352525302579265505890071007144522262789754099295907713470190853692041826354540339602160319814100105234895554032201935817114656735693333119273071785665305002768284167021624947695570438089441925444553388101293790907385805531352299110569405634215289790778484528690594619829690775773980067509817259675868098362639373057039269067827665067622552078101818450872779813676113521392792985460017135399902155750760112225219042664225710291730175486379957836328303374286161239912175727850166170193602404655281854920450862519177271539793290860580807163816228301393839873965259729237432999885969677206400028644151427218119669073491910521201399526528930512313193875491433588106545255496791090292075059824063699838839344716129588066303067140553971688680277379478444341253089191729653640473703685905227549318518478556571988122437978689702483986952376060417229169574219072250528122464730986340091633283837004340918994424205524498278100589808171052541627782433162557704181074870191838636096008147565839888421168967293704507662291916112950004094350262293761424009467051369334687348027514032339338574169295979609641608953594910305473360070375923767214277702713013018391029016141908169446755971852036311212689914021041618325068498215064658344279058060649793313486498987999077866498782453001537745291467975686425557425562364369782586948159175434059030921746632041673630580827749916323794166908579681896530256761774234160084830886516942463652300610950228093299026258150234344041840408943325382495987621298159627169070090317073062584951719374468429301930122393042262101959065776320910263145607615917709779112659544764623134877096099397246014617763161160185740379606088689874838684099769796445326116651582580641924893804050301135625549404506491510145721168312442112280577570280626285297122409703048273852816414590900433780622703023816057036910218766049108376103723986712877622011331042751828738213428076322387124342554845291548268078171909844857048796926822605791140419630416852473428908104717688514230450258567132786990521965918277829413945655744975730286878567779881120204231425035475589409663971600591677002339727775536822650033340148856021174982818061546718470193573188164227877029463355518240045674441199375884497094026548351058743204191668283116714101288653311850094194180933085927497862031376884390671303432221383385353605357184261379473471025872055626307959429103349994357667514129849119329067842926135209553153966957080512191597491077771608089168382)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [2446459693768645866776373591281]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 242 s54 31744 (Replay.Compact.unpack 242 31744 14372515582420358733138982556090812476356806097242324877394086909131393235229166752349578001301539022069351245289336922737358250375594353922642082679941156312663891165319516429359230639978739775308770400453334479751661479169294513237909531597490139153060706878369755024825786497148138369904145586715278069284075145843045390879711873947719138986510961290625531270107567681016904105194748707730268964779920219628870165317555543307504051417964694120412424877275793115724553056019006889887823230832039790073276393426915531412499059990561511406744323760389976307768544820107717306100235852573100846155626282392594271176911205049393165606189406025230458338185770089426852233794449484233270665369330726227469352305984039720017503838213675024402719291559026069639043835226205360855314944252057476777835195167168190699834752565021379632125234281293201694455099085740362621166804143619725404423817344125805624319681860975941108466671417282546382552260313082858097570199306604011921688545694983076300114585568626111153709426458364799568278594589989110461173317369422480488140022126813447081135587257546717276360919913966087157138159767168837275054001695058299601693153225343109445093836402799360666583293208403175637189322341737636118418813385466449322557331997381979261248859002387835822890538817795460140165561183289)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112346.Roots f) : Sat f 227924996792998276157192236284802057798113732841658823934909281777871749120 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 31985
  rw [show get s55 31985 = 227924996792998276157192236284802057798113732841658823934909281777871749120 by decide +kernel] at h
  exact h
end Packed112346
open Q7.Orbit112346
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have bit3 : assign z 59 = false := by
    have eq : assign z 59 = true ↔ Seen z 58 0 := cell (x:=58) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 123 = true := by
    have eq : assign z 123 = true ↔ Seen z 58 1 := cell (x:=58) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 115 = false := by
    have eq : assign z 115 = true ↔ Seen z 50 1 := cell (x:=50) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 120 = false := by
    have eq : assign z 120 = true ↔ Seen z 55 1 := cell (x:=55) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (227924996792998276157192236284802057798113732841658823934909281777871749120 : Nat).testBit i → i=50 ∨ i=55 ∨ i=102 ∨ i=112 ∨ i=230 ∨ i=240 ∨ i=247 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (227924996792998276157192236284802057798113732841658823934909281777871749120 : Nat) < 2^k := lt_of_lt_of_le (show (227924996792998276157192236284802057798113732841658823934909281777871749120 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (227924996792998276157192236284802057798113732841658823934909281777871749120 : Nat).testBit i.val → i.val=50 ∨ i.val=55 ∨ i.val=102 ∨ i.val=112 ∨ i.val=230 ∨ i.val=240 ∨ i.val=247 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
