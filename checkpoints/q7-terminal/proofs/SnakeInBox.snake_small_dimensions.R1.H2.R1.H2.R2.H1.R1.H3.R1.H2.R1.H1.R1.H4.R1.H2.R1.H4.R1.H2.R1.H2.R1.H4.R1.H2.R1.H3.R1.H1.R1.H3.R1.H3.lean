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
def a0 : List Nat := [1879216128,2952957953,9395408898,17985343491,2953023492,9395474437,17985409030,17985540103,2555188035206958122131335024648,36243148809,37316890634,39464374283,52349276172,37316956173,39464439822,52349341711,39464570896,52349472785,52349734930,234555518615963271040208915,81367350284308,151736094461973,151742536912918,310099059052567,362876690927641,433245435105306,362878838411291,433251877556252,85765933731869,156134677909534,156141120360479,367273663762464,332090902286369,367275274375202,437644018552867,367277421858852,437646166036517,437650461003814,32988838858791,94561490014248,94562026885161,94565248110634,164938287255595,314498179502124,376070830657581,376071367528494,446447627898927,393666775060528,40538247217,40001376307,43222601780,49665839157,58255773750,49665052727,58254987320,261155133526670056934871097,213314114719802,354085430530107,424454711644220,354084893265981,424454711578686,494823455756351,424454711185472,494832045822017,499222576205890,499223113076803,499224186818628,406868431900741,406868431507526,406867894636616,424461154422857,217721826545738,499231167189067,499231704059980,213329148940366,477245767061583,477245766668368,547615048175697,477245229797458,3426765531565534634112317198419,67384545364,302264220284761723038928981,213330223075414,486041322950743,556412214874200,486041321377881,556412214612058,486039173894235,556412213039196,213330759749725,494840100393054,490439906398303,490439904825440,560810798059617,490437757341794,560810796486755,28725907556,30873391205,27114180710,27113132135,30873587816,28724793449,28723744874,30872277099,3505984024444309669313946652780,63089840237,65237323886,61478113391,61477064816,65237520497,63088726130,63087677555,292594584795459331124433012,239721723891829,257313909936246,230924556079223,230924555030648,257314983678073,239720649101434,239720648052859,257312835145852,257312834097277,222119872073854,521231064535167,538823250579584,512433896722561,512433895673986,538824324321411,521229989744772,521229988696197,538822175789190,538822174740615,503629212717192,244120844341385,239722258862218,244120305373323,525630184984716,552018464051341,521231599505550,552019000922255,525629646016656,552017925083281,516824963059858,257316593701011,543224518774932,538825934344341,538825933295766,543223979806872,556420268658841,556420267085978,552017925607579,3605031317730906067123415715997,4269656555241574569,34979242522277552033965,32469656621936588230831,34978215626779613565106,23691013249843507026472080642216116,25638193851706012204881109738459317,104431194294,3129662335413331554783706058937,376070289690813,18986593602028098464058569273708735,19230042003676093614494286234063040,282916831819871849322549444,358453945340103,4197796909267751112,106578546889,79197343946,275660325044810118420926668,103895568589,4197796909268078798,4630230444090429650,97988939988,702417250936701974988209596621947532742872,21905804642929782867002326725628121,4341982441927708893,26449272380167453095670386950082782,4341982469310222560,19230041938393656471125609018855654,278078619405901543846154471,309522350535468908751491304,3822828965799986484607287890153,86601688968114580131137636087935479881846007075056,4341929665369575668,295013763843558199626698998,110875218167,3872370745887289523449387749625,104970096890,97990775035,518998212317436,210377888009712567668019458,18661540254645332536149021199667463,278078619297568831311221003,2446452440215818051571854414092,2307795899161452429661767340321,109800100131,1344956104706581073279646597362687799497100,1992853731566822803489321373507468704289167,103894126997,282916093643857526792819094,523413172359576,3152887014432805274,1344956104705967048967858015064335068598697,157532016722061970730430636204114678190,2258205755546849496736717967793,275660472618762708097339826,286549069136639392548819379,152875418895692979481152863272009699772,2258231143874613460996606988735,543223975580096,3441134982770561474,739397438165311521835346695244467021799085678749225427,14996761700759888579276394261434957060140351502791809753987208196700897097382822941162,406485830718333580213339306972062827562336251357164296680428179967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5858163903598604159665422234665359121532227922586993298470950458161272794219202531330266417975468437079776581268485797160589027314355645134829121207354082492276748870480541724810245676074865447000717323211113157151118621741941610035125796776452616740187432685848409638577753975367799876342568159252804935613213191908396974170156570027450885938901907926906308204724655380715797125797967349041454301087227224997138635149119574881286709380633985818201401668105467957718047913246781064538157274040054404177410925326466005075017581826070328876002638657903469410093080348746057502165435756674452801686836159620268006995055388213923934272414532260991847050431057661517422166063579843772459222245255699609673195351771622699951663216616586240775989909432109522061249972028695716446951011852322019157351256439887593964698946167118338677127465548621249714380893267587709342085821115792446785785390897026378102969034130340182532896345003006901937304784541603281208441477761817409990687368931838816610385033296702777462902744957072039088984930206732324328333301129977388376013517770479264837409061058110195163014375295523542516880398995387134315813323966018017109455123480328946986618603361831326066280162952482804214986573844830488019245285560287349966820545212181079084288338099987561887588084232401889469649726572686191632464093844271869512635053322810688757384768400555609041167961308280860451946545829918898831981243159460867307669846572305590237733191691186627682160362672478930230224721406902349583571735272809380762000542758609585452058264060167710886427816727942423995910561383595411838762143846594116426300568872530612387769584726026776241717138917705947031884046849145264041471336423489338332824228037377815096938110356853985162669446617465096297735674958473215811944057454405528046903296447189270222634188487189690234999277320674826334790780506584812587839775875784240088698650738251741454968956069874563668555579758180691990370704661380393008822745085799729339051954913072790663759228323379839983332163478398491040314594966207002899341854383805800678354897443612599837626871549302972285945893119538498823946615494784620872627035552282480201584001592579868628930548574589174390920988478457139540700295014597763252381894767192801028710310972342764906455762522581387032563031690507372131118003296287508526175646670147235422149209325332113403122572473141171374014209560315041670774788841572075889292733496796450915486927530285538351801451421591737651740764031261441051331516894017533664932569600364152628251873492801090294497691350850717805797067435436249551050908530372152586747116311496683360133510725370197604100642370612769479924534749652976498730726956249708278595025909401746877415525937704207753034684845997395750853407892518190290237786762448836942325883665416378210233163228920832240708192128422854070785727955192184382351800579233715528785244103509270524618619021523290730982470462877687722026257581781936315734668296707944759514782940786653245528986140307120223503418579165772594853188769140236480758842727330354763761807297274204859075101177252298939283724306743258048922566977833928843072533340856999033068938750132886673707126267658922245904553800983391618616742557962655650916447119602603339943222916736993019586447746542734300591115411847260268604673045640256176627242342158442717256946794197090449009040013259607891655605061281692928504335903702741648297238176162339823279983217471102321696863929327929997611332076237433727877489847862825872479009666275505297034153490812203807022246503679454598173105861375455633653390852492529011248940539185068776887961591441211907910733353036203059060700641717633073807093644918786)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3188933410080264826,292594584795459322534007419,307873188057802,18986593605655171070807636150653643,538825929069260,35861569474162102276814,2278040603535518488360226198223,160533261357776,371671710274257,371671710208722,371673857823443,442042602001108,442049044452053,398065358508758,468434102686423,468440545137368,402461794341593,472830538519258,402463941956315,349686847083228,345288263439069,411259498238686,411260035109599,411258961105632,9933263586,10470134500,11543876326,44297196263,44834067176,45907809001,48055292651,18524246764,19061117678,52888179439,53425050352,455252849824497,516825500979954,472847183614707,534419834770164,468448598135541,472846644646646,2522255496943145784,18986613409068727030142968196567868,20041407714873061313746243939505004,90258476354872557661366754876442666490609073197955,24664519406513628829868399090111365,155534523954084314767434090511585186701,3567081821917320078,4594082886392419215,3386805885761655696,13024980152046589881705828214775497183115776917,18661857202358074780626250164048791,81882420122,2901866861222343975264251548571,739397438299116028911142486012532178612376147355702180,34240327906622092481446,2347414811251364117980808156071,1263250449266675570101998883032986697601961,49620122128764499700186578708097900442411860688726244640494560,2347409978203678070578088219622,104432112615,609855794268313999237845117273763951612906,406488040478832794503273724854440873536320936695058781946604131312,3100713128958177792503900932865552600495760374499846916903921860809727]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 971378434807891541470678998014680855223334829777130178566600335252137677288797321418671400970158933196517806503869320523630796999592518324048427457474613721782371345065283209667248639127315049789770696290249511462701075688233345056982912639692259193034126353964729018685648273293600879112642741336563146715498669910134359973148184882658380960668294545702781222755272906537303330881602386704920615721308729322658126036263902442679318642283269423297750128570722624040787534317098164776001701525140714068182963121415966241053546951475216859297464843471541574766963572080376587295069390254925665296431855714577018944195045647377218440578090088405934857394752729899579861582316446602647269443978805807066653886395217878435075204239824694004694967508503711768647042960684454051168644321116494534362762161906902551898982636831500609287701474551412795843064572335574047890604897247095272115003296986395645146220905525009010115992498430791752390184459318319659742555971676408730769673215270732390941242269412720624100442255352220164978519914085016127461395508142114080448364583269956510623904718340872009877138995489936694521342994882042054281691475883451088006580560765664085750072861358117237513041226307591308180302303092054003832121531132968983748650049140925390848960796373422211943871453932771120301554432028143938391401020259502952213528523533191781819010021789509412081238109782307663216438535075198587894299241966299573038459666135031682344225292435134859067901218364192979681260836228364832551023054123066469032326879553470884718061881667806619522755756267060345573970629969788771357932245595835668227089815009168531533230178277391600114854488210207886189721647730968829308304086824236505430986139010615864470726534820104547201248521179949173317780302198156119140081377864755822206686497743463554605579453879480860502777372186391852197184362795257104224037389419920623711298536388198109694439779538777892173381729895506113960707991741800129997022599151280959319829211175643281832565329225218086831054202337351217551774499283298803109056164044520808873768981305599513137711474521115787980202149749527498944069559354895743353192907836116707471541083259889433826939805115840905650681579685484341365862427421627878517244089149937694790509778432647699377559937902488409619035907570008737078665557037282211354878929450967407409080983327966981559968654696535457990674088405416620150797834884271748077402454355120173690850792114141672216187989312954606972397723071951320861849018502641395837300706392606165031706752551120316212452373843958613563916082062909757255471556932710613037105894178633488168039831493770263956950282070059049098117900677595965958493677203295549927224647528648262189876663090004216702092772944364876525161153526646845556716361918615917686020775441934360342395951495958700081533638726010683374404109505018708365395695228088856727496114812777092215344116051037839128257299145945077359975925201559873105226603252335281393330693176071080116735694562670769204107005)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [90258476360317075531547101826895474722906694030450,292587500020575570251814062,278082456887174595336443055,104431064309,81882486006,3020697013079051043766211384567,4995971333749114763343270188617010279541544185,739397438343755631603024359486774956213949441842418946,3747425926718461188,36158879098365156955400,226094364584902945341478166,33945720501576602424614,609853796125914654684709537496210761520423,49620122107797429917758579128090918043316551235173684938708274,3747430324764972340,406488040307028649917184860630200824136935073928059672581026256251,880077932332901377487821197527869367381676112680818052,3329950026196478301259122374693695663574808530558651472711485558887821,326421482892980178360178063,286549069713170507958982033,1290506273539333108982097091407872425858458,2070084810527720861452074161563,203123889361114398736094628,278078619405901543846155685,207958265104708091114558886,214005255602195453924480423,296214720381463022603998633,292587500380938336491607466,27451980080101277275565,29694556988227655855230210789578158,33945594343604110988720,36750111824589304534452,2522255505534129589,275664162039641641921353142,104433030583,3614922747901423133505069585849,29207858387111308275096892048905658,249064399356797492318770619,136925575451531962354390578492117587388,292588238376806477053728191,900827690231371213,59060613227965082118038998396260683615615806483415584648271353,108889588719626147201386458007071472192424012584447]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11681688737803245091561020367472217995109861385632078889776612527035293820009717991942562499280205557669665816940128843285945182885371105800017076588821222624750707073476840644039472639727998313371629787427350303109157437505449826802448979119285177850807693430105202362294721423666889596665524251373801405803618699108940589352436498041109689140457492337048602452458789324355432001653412780692474088403558384485755011871751446059149703213661360705455534004910526357681579889181180679029447880895405682234681712522194287694183037653600519590348126749097884508066973701392599936070962149103371587759849443130765087339251217444353965618950413944945902570539495772132867745519976277719268801059950072150571858889409754641426061801999655484712471832939650249588417000005474662122360954466291835802669991623011687026237176863624881455952281209235733138973629039940668747718055450779410853715788736379150249774882132189333794316278401437165927403100937887761813517945447494341270084478864757875220694818719812078786207829076401798622470811265183469760169484873195725205913557843177303723066705003978318610279468169504423026894883429942580620538807331724017533383185575076013200680523162664782446577199304153520277437363130798972618490254340675467643127144517869928106524288461063752548074195925955209348115645023768235128332534391426164051514437025196076716968899854694766695937853018369485880354270198122135044730104458927316891869915695459220483788550330460673966123152786995362729551258691128130718212007168250346779134912423505125018063793983611632229092541619041099804078177454413165899548197669571301103698553041470376004477015062906893900188759199859336340765283762542831188754390628439347158358624951299427188452716256844840514260238754081884571052805784986446734601609929204428271160086150347565099005884652108215368036788248497803674684379794746675100991764340547670788761160485042985582886720508106739367681163480205860004274618424245324442838373898546957950237460394494479831985163572697111860659270780067207383756599918741967530531647726943476079712038770243375134341936266854444114143443521215987965164282479939901755433932726763740963990945124789351216149465054794674533229122323464981243403784346927354935761407286340881256506877517464254110215926215770635345391717952321222026818118961726899178949990938315406996161303538479200625686274086212761511531426138923272690647347278784694302376449116226444697523987709991428911327215775405733735746529096332158482215749412114011276718879940496313986302263185075839589861846259900386001730300133877574138564037688971847158400049686030018561386926743610408737101486404923686979548897928919425108143274202350755260131258747067910037378015057798120283161884120849162380272146901899592897776078766258984145294479696550870695494230296179828675517394503983608971540032450168741404473111490939059965631821529268)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1252354097821706684511160612388081595749910,29370189180813875516959,98525615649,609859782276839714680386546416454539220516,7627775092421552479717787714486494692846835261,1274170061470987932844511955774737936356928,2268112902933793533509798106701,2258237184075844306140561380947,104433423956,98527647317,3405119385794844246,2258209381881208303632889714265,14361649575358347492673321542260317,394126199740733561737025120,10259399152088188513406534793015339731176789613,90257985411767904949506154884414174164576217831050,2387001090903975884670942451340,2387001091789419600209000928910,1312281685024471829588116807760918896645860,3441161378564282085,10750211540458821032538043514404475881322354435,88064751706649926551123521378083781333635204323140,246646253002008618307032901,246646253002008615887181638,1703612241624864673082005428040,288958951854499596549297993,249064399717085462508410706,2040335559088055042522603820886,10750211563722988266584957612041225665318000515,514870956067868577825007570218349883953188545324488594,29207947524839798992265565659469715,133370455024696684082017492313318071360442668226459,278083342348915543129692060,33945720501568010393502,118394657511375115238000193647752682250079204087717,96915855278,3852592719478826588498422863792,62890801632305868597884823230046989654080690067028916847259929498817194907330126700432223756100704216,231610242569593791124496720623343560901664277730286901517758821637859002652671]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 133399225002193126643741153334812842959054978869846988155729344557811864263097457582561765667618802732261561653004592305576195451563210012007646808399273471509404757289799253702779906607820502562002283151309928506705197133925337799658362126379273635406059199066674622197840334146948952241725000153816650993708860629957408082085845274069277141081472200834414473131142546063868657726674912034485941069421401699589714205576696975453926283171493885535647819604599628748701864998705509255062431046454727408322275713741725394461175020296073798132258921056411004534694027424238744338022796142859448362350675550674604798383873585656860324488203769583947410396178546236349403535635332890625603594973719936279420061619992481470076121880330236314564678160663738376566275016950114508907598732256081393202773582864938315683803592057882014701806843903065572278184256612157814089795605414642336470068253824962342797752563655834744773718167540122204006360541679593033189871816619781350529745646041703776464015170361842026156153216049274411559714744186487119154465780595121112935234377614422855947986548876079863397110676925154342187566550295880692605182089366109973439120981257106341626600078774786721677056896810278638253634143176235131265253759085195125593250912294622357598025511803493646237785386247344025880813356080562084417287688589736032031099994309878575263925882205429732272310573715241790226120939746232935265134127128288643255259429837599563492824204659904848039318316139091403201461185012243445862898239266470429875918777515380342473228765295401393598977105784652619304162303957201000970005214314317228551757933058827209955863744348530229885015849185311084368711261823268620089214103050946842631670147516852293556770567959506095295480065613344077529439409013172225141322076891759867862387639518684576535874963849608230721930471789841294456240041425738891599934141879322084247520221435963847465133917588211774398861335168985997787494920335191494715436461522509422892508196073492603073377980875861184574781186653777768105078754009968853588533287817399830024734650976209633646478597824170715943370189748789785819679283152663334222062248010228939161332030561441799474973875277036635701275081375618921450917068062967676054290745002476338086041471037714641761298280805713292327493490050516216528844209861253981166304119312718045006784062527762445560833295688001406437343416322429179667779137858102624000535674398419498724719324601618518147182092708622198783598043379069884596832298358858312260932027814646952692302119946472751667767707993674814344504205258590054173502429627123455642061912945298613389491761971401380484504260407639838989446542972067405983562347101984740478207959124729533167585725718518566179075016844740287330831066810847596931062287766457759325816453697040993843462496961477546113764222130766045027909636)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [88065733130018719879863972757841720650299239634964,355453560615434433665964059,106578483228,97988548637,609858453048824120306033383259144164874271,34978161647371866675233,146231956531589623778846222120508528678,249068089192000993985108007,4341982460720977960,4030868183987613501556514035754,521231595280427,4233491413948602414,256549603938375400917295714581443844146,1622661731000854736918270287891454961457281,16325397857373631491130738575193185924463138946,17485063850225078685470830751225771978067810439,2327605356313401908872532695180,296212211498161584084490383,2891911354146176302836537759888,34387775630846905915541,13292561832623321821926236344188457114684168344,80271874202,577186688658095838698851144396364826482844,8600751886637446860951947336390815,196071271692399347427997306682967595177,278078619405901543841929386,2278020050173055263019160148141,284131512645196535423146159,4449958897928181936,80271808689,2901859605011005062282725365938,9087559495390598587636711092787380,3902110321050241799494387833013,98525485238,3634715272564599660116177000631,9087559495391336529457253512779960,278081128163095568345176259,278077733944160585314146501,109265197254,97988745415,3614913067639384100624620918984,609858453048824120306328603235111695358153,74445611944436538123385175918172772555,2307795894438383308270211307725,34684076602698079049936,160191041235167313863348276411067701465,1312285009798490635169877840465102554634643,34683283949372452542888,90258476343985520305516516396630107239348016880093,278083342348915543128906206,288967216500309357935172063,133372507009038979487043023582011087877505851693542,1600847115809333919378396131584019864492539,2951377206582420273278690499068,2951377206287254344904735169021,2951420736766363555310907496958,87335205433140128606186408096717598678475469068799]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3584633834564755588361866250490502599212202866336878635400407476797746502713510986363999364240660601630391202093750998674428857963102784577361076936203725264821438116740783162528155262451346717108668359096892193038766478715529220535606091813489981243123153109612036449278856831206813876314165252241528644482738386229123268858483373958461824218156192590428153184030048364062778178121577135010398852792250910859185754789384292272379514944101249309729871186645455188450988391541285014494967229341615137585742819108932936093611028555206690038896244423664681658337151514021089521725717206052203918797145578017827772388919974620004686509157949294703364428702247714251945609421984339194082701746604672046901453951396737374208854618670395675283133813560049694619548586016236609773594880262794031949959304255329049467546318790933022849339840819167895277549427024356572883216961542959096145208203543664712809630925719244981734491769359043375543888200202576235935297506634638758526391853181698414996118357161400225730261983614456902249609192112263503214661512445293163109673872502988866922610417324961533743198029259659058657248928714018877843682814417458266970366489850615261120132487653327422362595497518432446528272619007227655573485153572567941702894570009347886813793451813865124465776271068868586642233287854864521286224520707249978719285623140813184757818297191003896711455965439440977448998096343004574696330054780978427782180890917846418167195117998219234942533978079316000885845945781895061486221558259086746163751408189400172978239289721615911226846400282016610549260367991484851510921975046253825633551186929334696015761094196972740444918139219707183285336978604032976338516913677383710433892102455192725904477684939745316777686894144765696514733971019891901771227092149989821537165089759121793913637160141975442983461859159304864247722396217556859997496072727633097820739577918288873500192113758744144206455115551642217409886393451377543690227171421598129297592652684026846236482990368224696943690331196734837671578807644237057623273287874714700181532414132752285120895031684933101890900164183912528825748876743355094957763420116725610157167623781516375144359553414806943786468798137295692854397935018668529269500205073832869085225773798162991204301537673970505171640104935650944135795891104719915241591986375236292483729677983666306937689982887162291490438777241474761145146118864501481285324938233749440646312211785312340836713138519162491526682437964629099808093458955980118298761117423412452532440971783801346608333700974417804637550476727161681454233633245199278865851953464302617320205585921523576003157359652559370466846687782333414303639731220074404521479567917764873581416901995102531339877633148437316849343360092067954930004397686887015735785936534215288308880592856052923974920719136651837038645627952972423384999008962764261076319396878197931459864645843615969435917395582817)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [288967216482246573935532550,11017880413083926322553813375768676442282760757,2951538012755684812585000344122,198069819749798384087055136907726232127,2367219437570534260204879682112,3422869873059273282,211586665858835724648159811,360275537876862102648888067,1600847115403388603553633474855025708899077,216683231055988770026664383074238241618,24664519370245854277467123671800783,275660472618756102971071440,284122952707414792099568596,90258476343983524434360842805944396694527436757974,360669076691938,223469163502224002426938459949976937032090114835286275417694542058378623163391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2825167379789568236528416967144452649008217919050127788434614117287070109447204603993764813763451614400997075109150050064047613453807937063582271368266261429818841806072669333529890575134692701072684276853966086877807267913937421203910848786872965102220783116662758570957149883252935163994309260483910186571795592848539473589245321815338494016114962804072899382512341245931804006765690524588891219064707158532809117119422334438539875028879191838047048387593680684839725516093060985289159575426822741098495036160791062261069377472396009940696903694744350241505287150612672555633416743988707839151452075537648804367814879437869153919872206338731065029756624214245950733292639630085392651261004565135211382675749386574090540128106064704845165686954916509325282436734632502296827876568751588818614158519982244312447208487388007060627070549662425953970858599881939575761580384328640208887177161834047713248073897101451236917788101453537405572167666458065631438639493692707701574364261481966744651004500954873041947059098746364239754128534113284126122023805337664128431263283107517621330410693638633305127623391388550395929387235439355366949456377515037279207740726526618060909120396442823173997438055745371107297585080722015059244221147084540964085593375436381443822812984594999467912362878651599454914786075396401615367386085791729634981342690007941504748313442636387556749556384948449973367126212970922991153779287257544715314439645834589511524014827174794983011697222469356459591597762059542932482054045292761644713738743714113411855713122441632082483754019377235850888973000984314285309449871078305192380000741798554434577795787316270607567484379288108735609583379708451709178953085004212396292911477891599838681441563246825461894328180620717063545836989053257898745825590780876163282127314318843515160559580980643228442227970300488277122397049406825236283144379119390584268209478887467495790355737879893879139738886765467632385100047168338546002069008917787899764551868370228102760470558186787192016618500096162829761040232176534885396348076748580921221804192331522351138244505556528610946659154969691267640453314573324256566674480412003836964637105396008168316494949420552340319033805388893580430916753628766127054809783381421359600226316579800606309711917630134308169378486905651681677389194777061860584466579706036228792472276554732587354806469309607991346657922991126123457929940573569189685080128044094834283477635018184652736547980054950487191034138894202529602054750577324791312503838190002959582618619329017466705756642878301975368917064977191126042361226903223186597515063842156882582162806660038955051110045243408970608108893986648697889808339183568651033549561024286336839150999254172318641375750374015975162538286201875249265180418939732307490144131370929244966215361853213121533)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1927554732005404515433538176625903701924870,256550253015164507137975257141448088584,194741151211165919047948228838412065802,74445611944407519181185792568124152844,4341995669892897806,31317090324508715932287074533874703,31317139846954254767301609076792336,85872856274926239525400658061257261016315644681355,106044038303,609859782276839714680681640289438580022433,4995971336411870972404928971052314113631001762,284131513221657296854555867,19067772825748107424353503660186930,1992849743884004168107146579869218018630966,2961275895916295804570336173369,11017880413083926322553813375516463866423123450,3044796199825776124,4341986866283027965,2258231144022133363785632128511]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1370917658558374918643687849467762507448239360234140869712555687636012508583196586988993866502749462726548060870154918608191978479051148887537512890627029349649723067280967469733875145559493320124842294438818752535588141932413850942258379566406608683365994037178642981200171703124146619337662537912372759236188829888660655595795961101172633866933699143324764196703021809270877542325715079824067470147252384504707206835792783363506057542573583238654326114757188978894780479240958066862829780418253976846299231336901582666186543847624623819632572686500519710528295173359560634804639775463839648843799241191589814410729436788691565489923542586719201646250981311293653821033301372359680488088024332755853814448596291356312690566869359934589481980715748447304937764201217007949972952103406981149295038584346135287181592577077212407789690063802956524875079832616536496097379877143164793779796353910944393146600281886984556096450479929500563350874581158642542835621023084903924117708560324526778827136055329249079529154024872039325123476029172168875397061765939796130689043577420510814267351785196594099016042352300700470975293539558829096997207766523975370343504579578841724319605985021071063944964705302325602931440426794177796903919145476340562003904905880798315778037806764805452336813854035211076110926723281504729776874686769874050344527396991011947258119272757943206561042872670347304512066034299613672017687794812607431247326839742906761631094761588344477145128434011585194388280077824389945087745793084217450256547880769670512261872934051163244433646183271217155672789583980912036423736791326353174000652451700190096178982002627688806660803914576174021886860007957125055521968933952468378893957055366998212275424678600308517439970887580206314078322144074673464664610538246100297361067258178371321641959649139472204614304212595700344062656201281160471233551162854658863299914082244601350169136873161868488779034525725930018092627734491765720353556797024759673960147097464227938554100794543097458012456840848833811525856545561608411832108491108621499826356814021149121595046068501077433183718912948442697510705414927119219161872556726149548364284454482207675085770568162582888364871495907837428828185594953113359919058228119128334132680217576730863478647543736887264495053124767844646483499344479080773715997728586437079329769409708619404884440911693459299037975603615783471959477533933362154793777390440244882703050605728294492542321907801968463832326832035104291115066418578463876862438519981557885443406547725707189809563614346894448732798607999017544973954177759180773772800053761188268674951954722734139422220352646966275209728958543100519687811036351372079257337808063850980674522941997726480501166038073048445715551516893349150694349879747593243473848414028930307039628106506632506245044113112)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1344956105112783974921119796815974593043979,288961460611693621048319500,24664519404095777226674541540417050,360275980688798462368718366,3565402728625996693435617386015,135597239812436505573283802904145305136,288958656688571222593969713,16552397438041270077516798373273154,288958656688560222377418307,29694556988227655855230210789580356,3567095017665699397,29207779155322016551873634907725395,16236902608732927023748874032263974482871590486,8844140801881119278041323144388208,4341929684162846321,9087599107054003576115916377136756,29207779150485870515528552160698141,24664519370245854277467123671867166,1077622530421386514909478313697510093458806515969564450,3386849873207271269,11017880371208051762329615980006242214633185137,24665470145672725857571750615162738,133012706143513560654070894842278833837446267051892,4995960446711515692646108769181498251015266171,275664605211916539431133055,141775829033565871700028924657019377839635348856709,6057143790794057168326512963723008545029336568663644479410,16057788918978948000787057574524731579545427892,406488040307130417201559370496433828502711729861995911613125926873,16057827045220844966456136000232431920151273437,19229427909235980062008047615254499,4995944097202867132524576895898313772679634919,390020941104500692031075342912868608138852624765400405746802401263,406488040307019667893497207009672448761284084925540139501485203453,278083342348911137832247295]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 724532063959922080614562040641592585036974388224430655895017248301083694880425982672141410814461080587111812636790306608026943019793830113062517189552344523741655263598284034523616245303645003909869612787599893952733431042775822807554980354277470757568637776692265350360145324355265664944356793549299894166949228196310812866706485770030280671764293242875212450537007748962494746118328040024612937063753913346688994675648329461930508898676838244346095679045577612232334903209943957989420801606894624603290128328424019990102231519533340962885835409752409211456530619522133832775832381381884544719783735322603496090143376935144148904667399741374083751730124608403793064846808111623922211432710094970517263274795781398157374038854482243321197813813614992981518487209836041475822716345341099532671589834007852425904826868308324968831125551010542653829302534793146285131869285105330910614296841258998746313362360257704261104460824040792982798861757345654956359105968196581496405042940074285924925920308002257972877215902914189171618805158317534073452118043961845635707963244039969699901505357173165854798110547546729431359693425214015140588780705020826944585479211670613433518562845758708341397842353867597464677788923946037191342213036625492661886601330067828046416883691323757836797258525031795595777525155612682729758946983080143442174771838382446443325093600861727029443709250226235888444151703623768725217855326142197482301464205088950970793682989924783967938858271145561051103892419734844555075135440442598409659900328464550939543619915965798798446959284151018330972591445483161187536820922999145358876860526907261010169893800362003671635862367059862762778451500958112572164863645912229047972681788842982191867257588391458687696147468540268711841312153414659696233588874876654827870320232205670911362332349343420478602794990189633958799957984745582359316154394521207940284161206845462650735416302302803767942357918132887052145837045906515113788121262593028186574141846369956351218495495023002280707285811414292740850124279082530830867977179529434135552907578018960714665613957241160974670890659257685246800846838930816485000600048942641759479212351345399385066205371022190906794840160253428767298505917612732795022647693337070045336317354248745555955277932371000274553202892589750321107190703905014567039943984263230558705732438188542558001080787828219834767059049245532692031879369172676680050213199357748445785098803591108701510481980517010726329806267667334395965319838098999698727459432996102587469790163035316900324600589145870856983587021338134452971270486474226580563654863603504541036808311170671342105948426584364014729885548706368338109357020350692540130395995525667645184491285828896118500786006102370838101990651295230448906532172104561593568618657371347079483485954663557668858103646835192106366744019080306446430003950507721187515539538032)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [286546265303549398585843745,19229675505723290573466839349076022,288967216482246573667033177,249064399302752097230069850,218839925304482305897209955,17306015357096251499077907407165068491144372331,2307795893700549580721555120236,281705101698821455461097581,298631243765005187257278602,503629211115659,246650385541165439239463052,3862510755758499188484894433450,246646990889779365709029549,246646252515617659527766190,90257985411765911107225243987942569804484736885002,34388496395928521023767,288967215923778228297638170,1268725534188372966584715228971614077100353,11017880409756149893023991083133667133026902405,3605129240722294852091666375046,2020526100165019718735083643272,2674048418326389510132119806346,35273363595746747949452,42753918852376286730557079688790427665310924579224,121361502128532641698863300670394835955586179967957079436282138887315436227332689640268216,739397437986616998801566946196893793672756752468320760,17262089071321788223581780120420871095452967423]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 68373708789030468573830949427956567886744166605561549634439706779044020633213135765665860984588894090713251317555438065510106439987910581136797652550866232317247738351964574884441021756192818934965705961080801033544192587409855674324236383069283984837020714165712157897172105938848150585915417978046833236732632444322408773721085306141855700266144122972627297818237478601453347326121247014400087343847373972355064084653320102110708181277833482246752950304926024692438729316315703181781867917440285042820908151143809542515812846343250823064015275131643531993657115530114492480252782579632288076691597591179250291368948112674125065900979479730809732984911623815212092815311827150901360878221917008414617316874592527014985876122137233161384285932033354094913659182918628396227586597988665588458429488394850279778042330455883018697096450439345293027459638238507074007212301256374577627266096336665711596077370097672159201128148408712745197574824065647822116961581644938375695592171050514528250104767456055354533855588478606377801206937812473933492683370220421923018437528639269050238308404594841646437790868949741258610683005808098933776439552888071962444423158128311191652799835973014597198334697458926554681956911128665335545851924488756490853017473039721069718047432253887579148451284197727779567049304588519254957594670009997410499468581317452804635949116807497142776002088258201211696287461850871625980629978480598000672609513878024997414727828435112333421242072276239388660831258946370820789326891335536610702424620080245491184846700372167885280001348868368760083743900782759877963443962870906259525390859688269517026519339362765546914724107222042729786026368941547911291441832799506630024912991391749951148405360203666903866550459212087697226627233506194448945760475444784878289324692718881565792462265207456723874542309952196050439065397422099423797600956679715693115566862573187654532067899243998348201147185073994395473473290558432203313143672265857788520795820488084061063127075045132490211699997616216365849529944949267843115521351482363786959520182508100975263665372430143851695517435991441497983094640958380060354693483483866773431017276994440451856162964336226817896750582437748956085039887401580468068587295300142818161978009041742139284164018492915547902710220280464184012317471779141781408597835375887738932384790321141739637527981178636768688833207797637072706251716502226611988578863300692571297681730355824965807888223503027160920666476490181381319491483298124302278719483251131449859033240922516795373862850619612354753335381913711008755871019903832613198209354994761262604903673996939227525968268581139345453575239363176980800349251307315567391018916187736171321111064421979766379251633476673249947047096981398888301844214872455981216364998174069879858808091037014616)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1089576881859694392614186262111910741373866494798471706,223469163434723746922413028522088864742843424764323674404882510725310580957840,29207779150485870515506561928143505,3614920323850723013606147105431,11017880409758097598569256694738896816714195886,3369068570357605296,90258476316760267789409805588917480235419205542911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 336865530810527271789469713886571380684335683079549353266102663631121674521549640151987411068065811177956570455645151164309882878409669501073811866104882180020437853937873706613805684716034638518223214628044684179550037050244509940563013665439464587577108578492430459025979372828901966250244700238949632740874626729460352085545388075649926600025236272159739900346348152229991518877837574045802619368306726405086521831377003154032205729452072908216934707386657064681865494696563938834027390357401819338884863932950443835604778029269447032873298938080083983494930987004740195239263282337728630244653349420071774730997966284732705402397457980564081957225226217352380534857229389512955960033660408227176194199549869668700324015532479167066996298514551237054238075509180613469759761092847615493554810420869790839496678418992375019060044291937728038019141585254742892208489569325381848716690731045414060534494928342682800289503573535173748845435195148759019228915805656739097897319911425154957998591006775617443252879749236149525719777625963549125960402512798045795277356886253620704568475169376886761834300073643273872530977129781769424887907130586683890855366090769280511206221906335168162677270074433934643914255634068814995551131504779978411397968225664136488466344615304833521841546222741150465848330743095003304898937547806148845248114148293732725479557686582506778708737546184350122888099695150001550500416408174396036742774661559577341844461452100349935954174427434598337143042545263934895760573332747558335941485604035524721621114289882079441337105987908107944394912303392385662288623538660500268038961200484427189213872363940853939491463491905668163256037562264804629145973711213491787320695328589161537456511295469311860871848574893320476458502472416483733758685172997351405843463843926113726854350889746749896534336057597166160568056506174996117699060070350387917412458234312767196777478206747877231327794825710509450438477806425282247365867987886790720370092074766835004172767393998257152153224902144629950164379624441224933807983573497545913647053294635720220581824427107048486952260021486789798004872892796929087129069152752838045139379923664272363236094951868372034288679287344075430887062476944440579405593143514743122657691461804629479671125859578537774832215870805319526363886445205363823058137437999529560061530725894501324717311736191768890200194475825231274810596717801346651353148581698168025635610701845336195526778193804202994451757138002863486966366163230528499234829396037787223143284326807714424385693029928468807299587601295548777744183608098703768642664015970116957103805961643500039666698702923780250342028000029808899384767791046641336959343920189118195699331594140852910196875887016213285662101033440414067268392397)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [90258476327649968145164939429276865102946748245251,4030868183102097724024760313127,3020709111045227419707074946344,739397438076108539044947794897861675681407313192854909,24664519331559785291903621229094270,6057143815277198535992657073450010129823141849576534877641,3020709111635595287660892399050,106042009035,96915203532,609855794268313991980895548268085097539022,3073769642560473174564670118290601865112945092925305040412484208600543,61755804033005945920010661575846999182690503534052,49620122113797991068040388165526640716978346803823684750583295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10138930037681152093260820973144537029646382097418371093437252989975828884929352900413166621792049076866424015770380228679301709463222082626746166022573740469079763586159857776834301812855051734823033388025279233012345868269722660407506141275773800363874740242363344361491278792812019626591934370848215417178220774846649458084188940725178087562022871974821474644033994803207817487619416678655818090150107046944734482162320853871387885670751069638629828554040874401386300585217304194672323279386489821922395189802044725489153520809220251697694183455546284578039407372114980798502755168340990067015660627199780449557885117863711901312631161404103063202406647496203075233482075620199078885965794874178169978240299820945465360141091668233608602618751179318111369799722085297400512175994169652245984199222488741243905376214136067229528319196216287239041818735301382173847013953367738317581970539798876432956283889503630566033646883973872474312122036567605251022056439647679137472559507393151444585990460437548657292533961897673646338143709821116830738301834675959965464044080614696114859651420865273740922740416034217640439074072229811837588697220084459491226493321410150264872265276171613782760852221082602919030074242949953862681211015109979873646325169679449908151857996232935460569651823674278599831044334755809177925150960547372480698805815419719077053585035770511429873212192938328381665616609429398003459635715840973399996167684190808792619494897222410017615915086936773725005572318016585972394723722170918242097527628284436494120454948213250770381306570154459578082755556449862079368401587885631705044106557266551584312931622287727691413782220516701567947176234852199086586905700284628281216437707649211626936737312561415914709682508626152598817609606446226004583913085155573271494062014644659790110181866216172539783421592067167177910740512377526060028669752824645409733896805639719327748068849544636111455319119777626673893566733333359296879713795731041194914895889110669385515067674343512902256631836873377356502480418792741030686516706016051972561460693697391874338165557410033460393865360742353681351540657071764551304174795850601626866110167779445275299164592998516833046303122558769806232538135566238590976799323053963599130758214648987595361045739637402880565424179710433471404735325982905879850527434414475436460309993049500947040710340723665534987760188241754402280909221152586627123377547097171687891634195163982924559364572352398899395354600049157657913173805894102250023874193454317991264241667765566848323756854200350824574470370993951401179886096990340795344688439975626218788766221547581830409634046086063047735861106284356576398736376929453239093788018677576877927341966949033784114206823304066984665759111426)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11017880411090084002060269194820360703169439463,2307795894438509415662484596456,1089619633459007851631627763930432528667087682438342478,2307798316570279729158540470095,8974991376553486390372279802557206296512720463987377383253,7234100388469859340517107666613487656157230201439945762659,2307798316570279729158540175324,21906101760628469554414594262509533,11017880409758827765314988154874158917760493566,35273273521552761530367]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4341758347844370900688130909546841292855820010718400645775931560941539060034751213071903625541358295151414316338622792626740470739023216684603200241480108525243714843651136888805022689218486939513902601949313195859470022772163414738356681292116583354290620826016400877475887834466336614689268549151995200989458255229415100397247521524418308692044413540821557698299565311933913756870558668807691102807964724586192545482189953738185600053726881480665383207170133807644947221120941563842744470599822897693394063363491273242210388510211432214737090004493668514298863405119354667390528361377314167028147385475602250708321567480311126173855118518918692304990364520827641167886869219234444548023138182168466476110012743936568151122522755617592918322068184844599111948131472373288689340172461774748561524525487913403590251799343299603844535031398828373313403272748012732014526243967144396206481976393446588567130408795392918293998749177474379180334703831025925533069387339758505796522375906176603315533180114167121947887289423986443308733926713426178651522046519806007579276648956138702192288546111134505851611622206354670499140863712384550612436134042607824601027653539573118263617074711971597390892293732014891633831438300037125036459600499987955690102257522880691803396110708445216118678307916514385758209126792191652309089801475303586146472245700118217681206731621581132119665824148973671229013744994233109753682028549061414533981795462396984299896572704927585546919944218037529577140492950251756382580190804240220139197343618397872838631185574847537315791762840134737399952124485099497325096696736211289587440118326223728643607332921556654027476780471299939455739685998567193182322664451377683910813194315208997397165112516775972529111423514368744179649526098354952084855099023239452871588338310860513732892189455539703683403885103452132115599684467123622567244263987958442720670563115044836365752756485627055065086273435421061519528394928588487866530224538562735404789115633855917134470255383487605558067577188042588651615949398140778139122284661264758094697517332704186249660860862875506763818806611596348635977430383028141097124195936588168623448610699049969089072625389915808366057252095432341201563993376602322005593929646670295100283916301973013331442459048421267376777755730783989978600642599329693808025179818309250261044136732551214320700610800307995970412177917854603081463024593212641874772888823721943418067277817077820013264793412983487256005354351973606448868035601107497127713776823662838755969472266611146911023192305611263692902931249765743692142218413652647685119040755983136328338200900389044346512535878900143359412244626877106412065016319547425938397254660983858798559624534874026566923032278209782431967480829)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4305819521673308160,3624823851102062814585129740289,1344956104706561266238280161515340224964670,6057143811987615432045774955873812322812381296283657349202,49620122128763767834444946994376200468338813728439873902389342,25532834059112305371265,6057143811987570525643102759590548424593997826489873246357,739397438388318931944859268163710712791019916531771587,3405119385797011680,3902124837015631357281666410722,141770654781540969401703752341576461965195694123240,5218984234908727623706555776947395924577036524,27278950629411492601821175627602099941055344710402409974402982060415428857,9099341124036982173085609939637713497057569042,739397438388318971160005909897311911813209694453016882,1655293624068029617766442574247139205359928,3506139975875039956477483755833,721437769852908279627347208004869059361387792981993786,1830659387851890255417162993175863934002922092965246864011157632458245460113664415,49620122134750810406617711874226903040371089160639696192317951]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 15412123091205051757158537364807043285475134430557098081376159206162402043217356173778838432381738860435602158314068909581321974114425728186449113535140712150597091741067600496181477528753858788881486695416983664521268442951417374491178972250636295184760285869709476667558628388710015066929012975945682371146923440985446332537182816684531280444650613113909485407804419454929771812415051651317081494441544252739541635417946776281156244812748997609248144899606912710706714707262895194569709553758492768480420869165262725716711732304474358742089805825747102278303778482011404484510073773661087949572615990558485900628415854805453853544889812753975485019386010853669012884847150686231346800649407793427853661220396057782594808391623809441496154616074425367338378631738773254132395000559261348660821922056284093759152113796758977856068172371313180040346577732981456464765111218325495134912147672143409729546845687837322545805255997076775172473095331812925848372640007337973883309912414566358174672556507303423621718794867009979554153326042634457720108378543584733020551565273383687592853746445139849449421869556045371413919344785420723040591305707440295993558388866135153579566717701321863192239969094056713632711153509300335264133913117299654037814328228427515713133422475788686536125727445123005912574499859109524854305289951841168659095452471090291764444733475175838010399271220457396324434438381089023238140679060070281678189497258232379589247586677243061826251157365928652536095920864738242079118034662997401796544667229368962668715147857255459686783131967564741049865763586634294299277813553222870658148269706752530932837155990362722183113444786863797756988190370824217127788178718685005044981182460900039139145411612110394938974275110063160103871679144397255257333096525883259072792053884072118875321882606125376180747539209378454996580299460218527855951922351057625922599529767103358899349079015042014132118659577263436292829627456038308718307819105465982032237745877955788989041400477923856902127199030543341873949277483954067924081285988546784757132098994339168857869524065369337733136404146370342990514688670825075493532785113648320066883708146605831535524437596908507238275192587875725656421664174158126525708693411296171384573359025304001900319702681382857294973800004398928484270533710803794757798492455571442150204487122234524718680055203353346727201024728269605941948053068576582192759847583617468631331551033710521727296884438917899622558062421826495343392573847332023111164579059918672029632119766956815994692679733406973102178872368809928183220105610494607733368590764738611049469593404081487397630919243921295271326704473143540981191331997392339119682576473256430213792171134735111365611900431136295057486774203381222371778765745619395694271605584520377289636)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11017880415742544820988482191763524545354574458,33650536567599693703803,3260969000193567548,11017880411090083407836954143575829955605605275,2446447598756182605160071244700,1317726204436868046496269720624173534391202,133373042286855981370018976612355664608912663030751,98526538720,609859782276839714684519121562500809829346,637083036487931339036884397182002617560039,25180320911855395338637771778805915429370670633642959954473246196908502004,4920532554202769231382608144924256389529758109743070835856249912896511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10222833785936113124858610373079177595685622275572607585226285283024219805192130233860116895759742236749706160753654736061839644420721145716853783234815182099559423699429800876810615429143361325361079884921698210026794086804391514170874622235108506591437559102465703050283663164417845872338740593316566943473319836143856252724680880375571890435751805287358368550457025902555173126403037784596725440333969425753598936561298462628205936607668978670724634581215533522648229505190848408562865122869101725404467935156256863338210668325086088322279353900093927837442783766611166435463121392166313773205355897963175332669250283772889539028075324822666696885319553860866879318219700639566373227076140774604865321398679643906983524291273924176606445190998618026418272168817053649192362941239750455536922572850727833588577457758650979702957165173125525447304068052374079554334335847098842389925672680093781875223798721927282718285057184966631301391476158185578540511118520548039735791524446253533003946325393633753067773860658781016620227707089616376921837107499659237706971894123663634182795165986943482841825462220809321078925693276142287975417550714561800840857017843593586011354760390407225215640353210463799318031896498520209789402339878232036326009016345905070439198499937223298145066452626619790483608686787462013462582236719412499860866243695948654750877335198496414822634592190046248160527941114098401977606127032191427896743877307966234221307994625592920770721867885873013175625160174983353627819857426339847231212236952124778472026504325811248052776104686261960245620470418161029298867627919505699311238890948366705539655180417131874174773732252125444587001930483615343497329788911136689917791645659209116601147187459243012893941104915856471753406043133865933160689544947764190954575172115312624027271676272489797765230718113090954260781312558860496740058066725413487980680945012237619079064659530981441286165370930213106675407721572531466638512499522449170493062701066456513560954975386845277996882095366533821128644098956472737656467973140029316001531150304226216066101301874661498997061120462610325679531600502659925678827632129746457395030324510244474613598404417496386805373847223579166450239403765253754128096024521559827442006126337869234717963721974313977937655374236124588629373558334807865598421656213634607565191594876384324241929224317536059124324564919895409846146540404337774658409009511665904187086679889829246563678255896733017709121077757633671250464657596330115801553585766459291064871820450848033426870271238104820406868199252698966318479310084644909997089781689925050274796051811874309380965147563571884876785924337597443161745239104576490239273018867970652048547698891129767344472313639717106764704)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1344956104869394947245721941354471428893797,291386396899424323644599432,4630230444089552039,2307795897389267768347510353071,2387034945550336535409082215607,11017880409755988158645834721033510908229496173,133007042385799200966447226672197224789705510530420,11017880409755987633747161869770275554211311039,875821950931917145386767631469427410428025593844911067800527409044327248911337411977120528073696473165311]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 360301781483941784275179029132703174202089379103323642018120917541148381533143634121579761529215294793487603528241942179603850553846814153494292269699590569433858198278363334760874843912875641988981377707223402352755058929360165430324867657656020697608462005004669607435736354873035700681025480483938263316059672430515916892043994502339108806136343143763355832239093163409298274788973650161830162592223269125317110427397596107915397856332282447725973982695621339569570876059964594219206773407273650881860547029569074460274661338415958245029454803074296745074995716149298278326534919798096111883862611254370953150973444741105245574213149197766670928530282279662388047907594885932901166228351741211557989004939798098099478063313645128070992616257767718379761161587141591757738114131092089245858830477657687626818354305361489623509534013491501510544007674269737090893918533290702242442440145309812238775145768215030407545839456243546038804960533227048260036735866352487120848207101671690872395263456015754917625052314681589947375818054035455145660943824706479593599216949257732257507479095238541104993854302615621354590085604487835844567097711290311962469533657989072018303390123756845900397213160247093895871550925456935497952972399248951591851353675141998517119099260875640243670973398969137484857342125330698543002391519304226821145611780780615825311539941779427794604824118026860955952203222044322872043893603878370741752354435391977068834561066544779307929606054344587104262258361154527508062880420123413687238383486272330771550508478954194251047043103349416510331783794851263098618932050936400455896590755371554375402317054934402787731745742514152585762136295402080551909357589921192386124240977612748001147046344524681087778610918400384559739854745811561218728653934752001335073407860212584530300283549845020489497727847169018269896858393655104393407497892466213640466077229261360589264004626319936906007950260386681071530266387169744796708897972165108443348791941172060029503884757441445508913192057608653277154706342524680023801117316855508711538055726549033194116127348635833457892933383086149051667869055828550545931273605383346477934958843165949033390846369838821757601191763115416881276896509603542543549372254237030435589864042047207428462534811698777338467657321751398585037287672903753507473802480745892182397753513327049148180841186292136857497903405870096709218089483481491605689327943026355672836709734670896844718414868676812310672094150506564923610637761229357328889316054991057167128429814907146300939771140917049760498868406848385892399938020116904484213065758518416709942333590346121090201831686210688927577227756379739433073441379056076354121619006907859757660697117220629048511834598535081434816229)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2396940884306554685417334058520,512433890438684,3116866993639304736,1323088299948598890560028699502676245917223,292595322665222279506800169,162849334967488134677863077498723642994,24665945514649582385075982644555499,4269792923673079684,164179212000240117544339467405344550792,35274318350070583897993,282914322756426450675871626,2367226694077075139165015224204,3170907984240029582,1713508507940373126280305094544,11017880415742382551872207209142879737310523371,288958951854499596549402604,95304396782,6057143815277109322100894542433660174620454815894352343037,2446447598756182605160071540735]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 188552044267301639841464499895356463241726176312192354596463859803170085239571432788594152532856733172672515685965555507797683529852449678138429186786026448178111006674195087137577264858796903454571644416066033770865420438792589881903057948409529968315850923880711286847116948869116133471466765474716406015232767797295160848248523022427058970584291209244611637510550680579040844119177881785003898896183074656760753852284476526984312481576732324063490630191206220205617822494423525090316219393817916807797933668257443497464448405227042374291381196499005045271513841270413684792249315462043784834500580468108726310467815130838179209450706275397968309505984528145629713060549280724708514028040335055690901714637132600917640701216897500432871414349601713835929263403759263552658833237050483917271101720194875222832023324009178077309706971787667318524295654662600774507208457782743233443850212567590837303921033935737519458679881200592869476554948713799021794850851003146413949850642256580184160558476582493991718649309822160184208155959013102622773757105801367336881115849116482315855413695398517896694590820593456356470160065852710020002233823910146044948422873444652463999109331926914120664758774127729260289604040744093912106662242072924255961956562681516587558601806050020140003372925133321213150314555481583197095596284227254541474839106332416983924126801534718779316374297823646918642559712235024365390773896364806472300442618360290809979064899884416776779131877092621537012395309552269354616225685385753011986697663680481202385232439322021343472750304458315289627225789321054783608704228867269104627204915994581925065409939887677924930456404518231328237822938061219888301287137546730925756080182152948345293497621312319647599607108290677957111668034553876592683285040803814279772174101645359169777845090866356692543843210897256030849363507495194351813445117531094115114682643471575980804045300533321401974652778990895299103744832568845054161668089620113924364028298433677319573630052730926010293643816472299471538941030626793760213981484612928330818194004149684834847326793101900517146260111999642840028247604007349245916631743755708587296506634608926837902602455996813874303899312938497893720324447458428552725604404614294790742823172344275549505982192645464763432017467825746630461549865529497789827297415141832171740653343665409268579017053873396197457442777109426539616222256708367899678173086444318499879552461115197224809456210976467618177812442791171121101423940374414316149558578833018437050938506285535180618209626834708102812037354105211770319255554962281187770814627768116165298116836732531345548401759766956354445875313201255445906746611025369507682015421065889088589979539143391530555287558806080220181474172546729441314567807942591990959460390273163213)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [17306619755073958947757437091921310756407357544,90258476316719060910244085417077120568865771925726,10170212456325582309430431314204236610214736098,3565510323761812158388064497891,2367194046290408681591074402532,2367151733444414436225977856235,2545504570829132553143921094984,2446447598756182605160071246161,503620619612498,1344956104869395011320266967143440588124562,35716247605095012348307,35273309552551219605909,286541100215270338199990678,34978161647371866780055,34978161647363810472344,90258476316722379923682302334225313979680021459411,637083036487941240139346950914154821661143,1775071687104719144659868594402430894125534,209164976666304395184615907,1723421699660870811942022001135,65350691028445420887145290785630954269689029714677180652636863154863685764073706200017005920250933759]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 49815177348326394517152265068863877838137377748415567330445357174707107510522146453690705545762443460686849678561331659313920812642664489432289361797416432373118973607516840374015512772072533044461141101485632184228811431540064075762162479589199779985545694382594848678911796015455014813550934474632084420906137603689662023775316912001761266318105470062031360207957755535182254354660407331666531935712672889884454788147526383289271787379678296154588506033888495825512308086790403911937720607053863566263486139855828543072069851796205887590055301355096821415126074996358670274062156676413675215518774543127800045031942490599643151060730683307437457340658009040719500586744412157856323334521415303157054885019501284385307375199479976720091972251104452967735366653095666627974728777536153265711484334924238256069754361042626479540224007065437486401660580444384505455942512078782037841082946824805884998831250976350112861948429086679528135273356844003382819635728869517613356399819688908645521957300235602306838768982484326227173369243365059203182679110520294871237583939025659489168732532529260523302504904776162480313699289503804058365994468979562345549903434260748410097533780881287241809164139545682106416709614121085401028526043601914846420938637494941445683138137963737281551028587313311361253019177448101466620551383036733111969181031673971130692792840131583875009078955672155538123004434927158296984947750575518043947770368822828805981110630762889926070331785387107260203210141735337962030333830196748990200552233634805979842866535439924609865669306261280295838492852410678856614629817402101178179828822589845807263302324928841625543773507917737994653559740665249553777439346863335549631373934483194563887698174234903413352483004921387373204964701342012426083739705714767935379460836029054407323229854135648676941648799390277121430693558449619531100751293518875964844081923168060301660032137215482120256498143809418311586742814303724245855932028425545799230554567113344647748164462344326596902503249162063296265713657440694868020925685873988735046846727358238852556377267848816225158497043447890501026285928414055691778256267059399114294138376493240177494986808790576292745975702536813066026321578664401715306682358698466679022634193241250358290691015234069390047497431381443338737124484721954218242413679739383491295977906915159436188950592539677522689949483086414538506205078808322350944788853014419185182167927505425599052346505966909944245457957714927884396993059070467525164319790319056338392630096647811465246550175092756575816832142898115120032085246268731967404894183296848406108589845905930076296707166509012666471738175452247887272427714458150208836111814688697732835562050915212880535991891855952956183981253730721602995328172654194324738238987571485497260858606083134151137616628602091959245573448992951805)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2396929997185037636533249880613,280497799354823695942300318,2367194046290823014957158150838,288964116978860231049523896,164179212020189812896206291669245670274,2367223068775211688379765961606,164179212000240117544339467404539245470,440067299527698486467638191,467872593378834957485880241,3423047991258756020,164179212089514455096187587063596626927,164179212000304192089365256374503781373,278078619387876145117246463]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 250628863321197429097680408663803010878258471293374705464365204935372025989418014774755707159015016779950452119100365198868365607843541519791146991290581861457655138720094240380603226770193907236385775291758028040826773743465006552090565798599048393546380088442316925591085204570747114422592121831947233043084528230363709789300886026713514809213084513012471606228334802896947229469265403525725996132471096859436282102448324019867120737356800913391716799670731851608091887100959280703693341260036662994502041563054834612512978470233250272758254276207838290767197690805590877066825762852243798511021503744047811258531089205142200822846298746959001033088960639811756290971729361291201105203721484587883808301997287926025907349667571313530253060622865293634605860610553420439626451697677930555347465652052552720862094322249362820925648748615395667589687805210079425618791576868150186181738797183450608892175667479030344492904965424382334566075657613582435259335889796054443309365671177016055390489818008088371879162451535337814526440732944205445091031110516785653911770217401394888464405456748253522944458755828657596033277792169262082552781660875878704757006393348267508694181834025055935692609996027188249133531804830701081453378097111608173498131129680376460410330263663167248797655394071653510384397875970459421726026643307001831932237085884326972835290917490575775736290158529187108756797807702305762639993915140240817802781749160464773734501695170150612199382763032070929066718035572273901279808893643720655390752835494155391188644493768321207790695146564863574606652298788926295945794695007232124684725775037268764541070213742869221438916632266573235933270148838824620772256484138057920633356854928402628019197051976492143007075819540036736257156364268234584693999548548934602692785019763334095082561172902752341499979121723520319214509251169412816210952176932933674106540788891705514358462174251362581494911898767706632141569515699827200010662169757270264344217192207266218300810823420429152680082803528207830090900272764291085215749028694556258263596854850386735916594633044014447894107627844753052033474636406374192686685652158385863783092094298796824471051099709340688668181849215653222010166020877122538772499830968974659784894843035319080790286175630391462878963942621683686026034011719466422338624314695618077467772074805952200023878332737779047651086905333734209428573023035172637316967904186537964678449478651481035707429884425179824554235537970301086367203449450462666703025009132123491331707762120808325337723147722705032779448609806228951030572145433659900080806324593915987450771501518772307804645850414757586504428698544128303060197047066848113323955394927938202567383345504247640162389077151968359804787193813355459527755215039414222544721933938346838031079499069347489649908061763682480)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20041407714873061223674251390923815,8600751886637446860951947336725624,7359855773967829942237166862096046203817342104,1703608617946458868769573385435,2972668253419517150,24665797115395272786940282702935274,10660709110516625624411467060269261107288585484,721437769852891918820423220296621243501459124513060110,24664519348486960465882469293634847,288967216500166388133344614,6057143815277108690492287125242782618546219992896224015734,11017880415742382017018036726751314416565302656,29775706427637671673021129158800775,15902518450490374375134580734834056,108892666570951908250396455215662466109396352218507,2386959982112311586808470549902,6057143811986366470555202504783938636545465143148040926625,2446398031469520944838573372835,2446398031469502912846267233700,280497504206918517126346149,199488846698064981620209062,228512365653792162227762601,298632572002677853718656428,1927484951673425538217122270282441771005364,16235879057320078701052644766308839312267294134,49620122107792314126755551811965615218087966490364097772893645,62851930261002793556109410885183501833237043590609,1161407127922398206490100093919308874410978648148686292,635214379248093323855015346830468240953763999624721107228755736043,17306276707246570156294020139373333257737483757,141773018785763902720360612981746508176971939624430,5909991307682676129956902844147259945244846727523522033151]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 288326996914512017569685427849653666364616423867877860020838115307399667271064800369415217262436814186403918522810230668826283195858997978106958774188742173174963992937163901822217686021491344706814066670637885269765129667998472705375856817499711154383842477164541477410022218348489528896092622044409808216198390587197968294490563700046151959443710837057478732486366270420446240275775096301707015082313826750764354265486837569781316550705428115832491123686613835499179400421290960627978585169416441864493745610648245367150153893181857926967746631722114898375595767907341594193059959663989114998030675152562215438183564131172062413821403068610066864004158581698456171265683715886011230463113633991951794087420771774709059753243244083889136658677971797720629545564065340712468300656840974546324216653397957998919130447036991127680412843649323514306979497857029673115098067110470459723850997370593230458736555974969236786730694741720727668367195742210110784634977113145831105849462700961695311184368098416861533562996427483586954932781263123561163946695673827774330349012489586986277432866289582214541541820593508917466203305360980168276370386739746971819873319852512856720609317943327897981986356843362221524171724959721675399385132254396996865583891782651496749483706577280134131460497034018850255055371805943104065254994446000749436618315383371265642305292372841366199307828325145748670136609917658478479209349827877875065518264647595684939492109174849093979275312485513699027008064969034226622085069170443026170351610355230085467244017737222043492849286807534210196793404795735653019543909524310040664120210536764664051325011193772400163469151582307551192079514601035594820608931116207927885454411636661073115546821247831273364380739524917435925749025974779355028312872916138358038156064026117895533966230457426717769453446486036061829145739588667956668778934265254789144795493224645413481213790413310103834868112572871134039640266902693250723122796737490608412709262603825362029370950893919849486353884669392427715682648550744809007362125082423274777815568754310127908717683788302553770861475099874210043992878391730260610445541919252339873924149355593722805083535064174939268302742327921044562650638019512635526943216873593405406612600127178143749523500397242053254059736283957315125603887717481732678975544736956735528217385089920098521372789840240397141204132001554668906579548967449111102624026936694276211884422594443144754083243492245252736567811865433459784759772129186386699919936756535899777933108842885051549397468247906908964785737745510564686509733952043788896887144368208179694655239798543043223235236908140752761560310142419263545557328660828728252390687275436619602915470376946451951238935826005913147451728610926527616839190209513543996461139449797010743424069282780470253020436747217453846960010256453373)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [48414648684768636573099832431408252453713400255955404762363416,3152895810524362265,3152895788779517466,211587254749522996928919067,6057143811986277213090017205637030362491073095388043130432,118392650504212887656514152947986799910715594978893,158196793375416806317153814057280812624,211586666255258042557183582,77942135245025659415140965072834951418712533521175232214480494,7359855773968154510376127001302385764786943608,10259431805897858915151340615612572904492349052,3152886992686495358,7479072150985821691725113659284790788755188112127500105358,406488040306998696441083151392132309913601320643507078749328160403,739397437986606106447055387258776174651088058746943232,17306314842802069413286292106070756985534822148,246641677614976769177728774,712434922487994769403506776504811340500525506406790937,207960036370366751956186909,97987770143,4728313389376439265997693596067172914160613153,49620122107768561781129325232258543838140079554244408689997604,406488040307028648090307813965907318975714290352386817957462980454,406488040307028646994181585969724296884756126515089948791328094131,14632429714266670966833091640193204012823375242414529522336608838062890477192004909030,406488040307028649919548853959443750163044912766907657731452418047]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 19349866447741582724410621114159427976452162525606304619957698145667593828348148545205221167900042832137083301567143226171712548340941786882430619418363408236979064837823190074718382777012480326938419565342357992793881708042262287552446057941435092155225871308020375850716437231722775908482178495477604136168001654813781745265166365912274726521067998535981228426913301629327888583409298012730463176447376252279412823051396696406800846302912188767541816618506072814142755765561879697846540127648481302881709358329461945493219673273759147938816258554729837772954321878567057229479938674456046126285581996983315603569669055656451182478771425475642806457542125398270998020792688461941015885903996232938204592082849628573632803564969333387908947574128237974076499013947982005064365164522186255749297842568493926872766848868412235619188646145459263090273127475148945791820519633646290079641656732290424410294001288069876132097839800946515466454902725409965637209877242428808760715650630694358161081543565712544113848142867352214274122275020404696423743502697810563087710125426713976646895783842261764680197713013433389381490125040289098634393466220396432499585660200855084989288117924626397736120091876104235108331507477218380169620958242267988729065854179673276465349937165696412968185184108325513115812977708369083717965332433334978052112703185481750484211726957390998979032802788650212923575676929584330541723273916442169087555670814981158170997126746016369043108083000020514011299844219754500636676791439718644458241284358498058682800006454047687167289385913146768289917567508103563584602726374325722433193426224232817422133722855072922871883196358265750626313612116847182520129225771278106699931579823851333326398378533581491490779279471260405112821215731901800248628159133986149152782159785202919764272159563493238858630431227399648777320598004731130998479695537888763209893361213182465627796169853721061690831586850033217908490298863371701240075397550064019277819165078750795514972494363912244729658494053352350522945999491424252460387491949313499723491776329743166138708168655041978038299445921865261088862164966231819290738639230607910776860182364107669107449465602032208498207246417296448007239797343240416029828189111917297343811275527440752076888586374307473084725783448585211806365529325670695045911414516201973144548055973957675851569660873006367438811506874989556358938630873387226050466961553762890652540715984868464126945779497822135634919961649173600685229091064216777636289147647836542167609584481326685090222589534940815850979446860420075893383319407713164779071832390633741969042428635293882534868930364509884614383904480839779217229802292717167181209844498345635446781461812982545368959284257742286400406340402988173831678892298523900088141354110680)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1344956104869395023409525289493877338224865,49620122128763766585467138157518130023188072805399576431573226,2387037363991821091916487112954,33650536567582243305723,739397438076108541041386471862301192620294764884310368,131545718849572112913859935469023570144116453161315,47611179659645986082047936960703449245856086747428231077673341,3405119385794853249,739397803852931322568048942270876188875297588463909250,16057848830610870655473867451801974675197933958,77942552290373747844953369189072317840743924903649376113899925,4305826089479387543,1164427690892001849253530118581149391685934348242237849,6057143812719481168211037977495971370536597212017261296092,1830659387631034411814988194816169608256050271887104047061501132436375917453982207]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2363346324980085660072933393454339987160542203333184814783835539695659971644465817907042746771498754772414689412429924977067870882534622485937646993534521994488529852566106410540588126382831509520223587461851880964600393401875527663518673248311007094949088359650070524640136743091099269170760625724772893820923283075866923858306346168468469685095471424037470538330872055339934199787644464404872827393296724174880439833571787926369432858135963786479540595216317671824542269945536059566051671094855181986759358072643384325724255242426908987255956779809849661447291030772741400640851852735567910296036983517165256367604985379224012091793410232861462222891704077181279056852431783293142840508316362783299073885075109975047667557510607089603293819400620597860218248670222116830190255806959583778101936866744819307422695807090647695795298033523890352154916571404527185792527881569490215860624606186679772025494848580196700426782000655535047250611791615877117545471540064074800271953083535921764376492014511341736753567085615493984857205718352901060966852226228807573422559587605024176812148523466025185633715184055330264274104035761000129855621415915124565355568176265506019012226717938659816792689588132791541549045854944557896920083416439163280165134465301364570653755832564604808706878192575352719662449365971252708822895501444318959108667046137364644705963394324796277042625070538960169535455200167511890058590171566016265533541329389392597057521831996615001745344850419656423826983934217163170690618413321002737315296018500005162316194708135748079019480531588919476546560321575747377027873387141628688098884157817582240174089699021595194143542924183853409022384044977838506689369259760612932965269966899895427941386802799964346936243681763715635850859421754039316994511399048851314905664795594097358470252548958994654844381381562781568525167591791832539067204303806312379350857189927706093097654709532740431686824041815999231364215082466506855880728932902653777172167719526730866417096822271189772106455573628812490023984859760168548486034578248921698271392604224332227429961100110115194941855279472727584229934507017958678269515683482718585086814074389120418867124709843562858066709683111632940982981449178462109930505870757432292462324590757683711394268180046883182906569682110648018726595743418241199415453914150709859326753483652761676759655330852745602893569542249048826308238605464814710503685938021203966948589896190277377270895145149902257051925946406489054168178365410786359751850016591850284989271025540032766528900608506584471702695101530811042672869441421254696156924049959568750061229599258814904093201304654133452570030430750486886696299744433071342046500453567073045231636015805693176254520332150433106576151172312428036892393453298036596908964110898856135760410600226)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [34978792149119064783439,4341991265403943588,13158713837194538641419565738580473185102281410,27278950626120484884994308790263631876664125526902218836522543835847801744,11017880411090084031836121430114625492463729606,90258476327649968551149915267540994966582969580510,77942405158807277882777110932105695806832018315487194058603497,500293450375158270174868816561216703851524170872789709960532900863]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 18540434524731531221231863274434002084645349980904030966793741779089681728053220832754455768853437826038333204278146819903051266643981858488643656557644864919743990060465972748375095513562631099905988492263045256481397073374772950847145512328398667598870197126556252501330784276988037189798983977339407974388093650769157567335537656189782724107764430012570788311279821954520566933451586737958283979030154637478010133018598171562533588339077520292746854972728057761639891024256729157157887869314981417874082820829968059253746104298978999745819071531309486111181739945969148946191557289949112536093273454469415298042214024279450166222218246223260290423832482345058101066781316399362780970410380534641649242813618573605852198107398993686046335425256166817568324923281605516512049235326164387122509418296356773277808389163426262089451563628084343493065354205265418101728733241577680998634419151424135973161887678652541978191786347450268515807013731127429507778538045680329269306948653959232750658710467407235359650894556993495676030010897477985814210025610235624743327242441376600071423458102536357608396661157471698233480431950056712127201441845212545620771459472331423834022090132923075180480045294663123325677681464746271495404492859106242417097608627140033344026160788397288153462208344575810836479953855100570753857429133895524482904329203498899873192512648994366512373005224010497446137869370978017156934436558408578079751540142669139169384923662467382453779379619923257017447740925895569245291927661341321938161076466197690015301986382966215331986526169888300025998738524486282864354398843927212221522595869129528498198527925687516762892178221032664027415874115518849212880374432899975599546950277749780150409445501093951680188388941934811475352246424308561045055601871516681930495984349056666114937184667273486508265768689998983340096681509310558837780733689981110577450761476848754192853423328654224697226925871206187920746959395907977578411332260106292422018048668936838511371695697954844365924083436214002508449298230006824370098284499236885735632879616367604733574353888171399866376229174401013069751014674606959868959067152807576139617435629676236584608248778112717082954487455507681192266140083508541253831502141902408614384930018873195744419342854400184194486903516529935535843771913099971806201252318752614810405101070761152205266218102620520465779351499586871532267342457478245950955402101393986604298990443328225310728584904166601755024798359892350513519484171001904586927786330841356271054945331040527538925381661504584013487766551754107593789608894767086867718719617270807738353803477029084799762778190447533770858901346036764002409315523094146102430691732943742145264177307696527999914743862814464889702888965613839291231240723965)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [5640110449676923443990441792958605758589935911950996651016,48414820494887475177370779419611653230847253042295788093750307,49620122128763766317820068196804241895353772441448081773772128,1344956104869395023417346763024325716557249,42849371270902015759639231120193600874381438195087924173872046830525791707,6057143812719481462219656024813902909104495197459099926011,1992853731891985087177692685568926181473789,34979134486471009287678,34979134486455974510079]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 70781413953260237890756894649212263509417805550854992749950311855291397657903518932341184877703157583269274746003725751731316302171141990480152509935502908170505670334436971193202604695609050409464709919241498717280781223288712360991492778655582403690863500078301094621070201222619938768198014731665147125493037707514738655628738391954041928523487069690349246343996150511895570925652990114851808533930890334467486530029687184681439758170933484163221598412234867520549402978499370301723676366195990011089804166686546747388406235178297595025634423059370870492551770693680336145760718276706697543464598050322750347768541059346265779287700194002285961313705825741354484129896568055513296316293468442294187296396486624380153785997438690563496154909135877782801415646554557883646823569935599818947336926368171688678227130268099502130295940116568641465819410357329214798368115330404264394629753936176421997600836369924017271047108914119187415778904173825163748664201105417782970670833840454688709082574768425640735330449217820058290152785316077470874637674537874288102131279742690270841855880260438704478996950189777751860149579867904428860415970625327972331644349682538427847987178145598886946161896358741128993457760732860546033596218102900717700983671741004093837234772596204924291638198685498201551976714924155047511611568001819936676348190826033239697860607390679942819782282313769270044523255033345430511503096652317001631606043083953834007242314735657868989945478183380999579156764457012844522554815412138110004973666230913033341816787996507964933977378417688838298307801328748609152214769674565446674243536132953503300750721627039695882326983117368795225862442294490871659916112784930946550927870431707163655758950273285086099768440870168405172194441803093933107200521043167783334113681018543893596006230699834281873967713275295894700887941508729640774332858430681883392228030858725242564336536533186251648363060311296061119388998892428340121484589763414613373873685805286165681074239305098429387089573479315673368513019881063398589667057019391580950532888680116682789679129306397106292231113337617235464245290794920150818804966445166709683020219466576674441072492016325967316739098406250888562960566946847350792572079269688590976829595975492651223408313483425524424759998800101452694639462875173831077775512643680270534818710246038935849018748515859657765929162737012002720423541256051605804508525910944230354505008750234216627764830463481243952801452985831647643404797269909577237184180532312509385595842436813369593003082128662074718383906015967873014136563227472485381746889934488996862472023316362933447218216597348185503321238900275579747210041116909550909188626345158106316664824760694747254692309478282234026404866452601178305336364)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [49620122107768561647303074636712985891253370521786348960136709,42849371270903422590650522154449041365509244882095085363127838102950231766,7945196281287066957742633748092877546758441661778053643996,286549068650118669651984093,351022049451240837861334014280944933643577923212869779340741370376812600213229,2951538012755684812586342334291,90258476316682502515871550010505762176681075031892,874091621626393922034766944708821111976118254606303061,874091621626393922034767251717950854750426429589110614,874091621626393922034767251717951150006426796091850583,874091621626393922034766806055909934554683578380271448,772324339615768490034407932726559949722117391339700057,49620122107768561781129325232258751818111898910028494294564698,90258476316682502515871543965286368293176495849307,969872592930511975682163940940235868015878952449556316,802255893148305381799219497135792568975232469603532637,802255893148305381799219497135792568975258857882599262,802255893148305381799219497135792568975258858688003935,15790272516117822449314690747217503404891914080,1344956104869395023409525235450681809780638,2112633125048155461375796872147344215424933,11017880411090084051654038849282379401188163512,11017880411090084031836117888339763340229820404,14996761703473876098630325280601730096795727846991738683634371610925967811499537809407]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 41653602253324797959964029136407786916598221301126054075826314419266770270523523153654110201905092536722980409471387394884531090118686836948294672917085472140895571665296248566883072576034278069803657407179045660867492306513540622089530243156279198913252711563920885972437597357354310334873449565285564272967233801651953626128175154877967534761631989803025732986569207800874789299636062449126957411723893911092194449779862410663965731985240699811512152019387559405036404920744344132851249540121956280905377936538223856569195084418780621075805081014082636083028123656144080418902597844391110543788437005121010392500707163258174587266572078549682038460338272139430624688918784067754075947675532564716488328788906794682485991305529067940913850378774617006601716303852494615816997425247519850969654221119595114426647402140989544048714314377601513129263594336681862935665486586381475872993913859504995529256601903784676875324952484924748844936264599096090369501271207862858597474370566012076167332253917788493169090748352381261609005221728855557167870335611641977852862647553170837215735197515249590058556831188417184061247096352652536616423346472636363618507937566638083519067037079389186981040866421396544408881153632526871661223915300156003593471704414483483324833035519842789728675086148796546469443223694741008224652948388189319896284680106688037591757514817049288769057690468726193750658093260837817207337258987069177863090524206844811113459284883330589197790031560020878050135726969223066073730650761805197424377007353403560987631392784694105593991016828728162539281077076886298479000423644265787749761239733827333419596660677115865383795739127946887354966636101239552909235057992019595055474833273165207143541613436984417483511938965366776065928064890916084937198481630418507114031017582595652217219855470376496480172830604757908667954982018913923881215760068976210288218714259692563312912503993933909407886918630878078053436024675256091881467486455228289736443922009521984552671678387025310956117789415566808981945602771408209047758294705210593873975014977661354100487522116131306326010971289636640978308108722338087020241443503174407935924896659083540945145251140811096393697675187775563037109179055419223414047588144891719236363672978027348083631878469692196462696391215397066002392570981166349425412611077737496588073580000347284929461878743717195627515033576012564450910620182428011502392381459319406725443567834683144204384987097538817114719058721259741009068835386584419276676176195705873813730349108208678156956626383721271914472609638135305600632084967977729534691451597313812754924009301433240815415299743040402411096201852594883512036795065985973780286127595962095339240594922112110885774326399702974034035866872866494430469867534033411229778830458132264063726160029882500015388816766845249929222488)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [164179212020189822193545552159391170674,4197744124122022005,2307798317013127692115182305398,281713661690637574595625082,34387703568862873567372,74445611944436538123331126123158749326,1268682334278509961662075405282744356749490,49620122107791582929633420948659682422343877339628886244638900,60065366547991745238418918747669936758874766185825056962298054,98527789255,10750227876001406858698414443922596132641292536,10393399612625164704463017345060030322269733113,286549808087341027685744958,298639213893532476998533441,6057143811983466976182396741295280488153921321991116374350,162849334947556561258196760930844590466,282922587906628366620017098,15790201770621152172117153717294135955283853771,15790201770621152221634755288709346951248822732,2961304915154183582236875899344,164179212000318708496539892414745756122,281704067636065296165814756,1161407128011617520837834791531697989482728819046760933,27278950614590903911482779253242083605770825803425516554025073869927465452,3747102646675685869,49620122107791583242132415169322784429984253913958022894567929,2107188607340234379175778242806496009503231]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 72215536118400674712544518145259772380338691565962106040119848020475231177946588596470361668548005246496382772560006542399616155501981249893441933531021434861261369867528415401759041006459616233384285473082422867388499705969496286401011070738827621618338482781956045130813080606781367894907511732746522367590733016879168146154411246634676115663754662248573845430365150773829010219787944117037265746439421420593388678966248601581447546888594892391587390707137748821408011854667027019338187490048471163077624164574952881512771954321888621925093681826498819830109913840347688479635159581509200153008859727981669363902526013650299207036431166659135247304791354542717986096299789185896983914603279915701925435869801516656175651639808284753663711511249574556569918287787915344915875025795432417986688247744515150237013951544597110879398118029032039984045645480335155494634594855162079165746147294448276733741423135762485944370347011608839119390394422854813607474923915336816774034079760232317190438083463060021482687713627093461558452416659227172036808430818942546809523560446728913401407387048530706032614048202084640636948675730890321751170223365837273979499005837599082795914651638150865338235263247677907119572512162777362420395037078620910084488099953855366457506426054451506053082748268809148806078007346706141202517965851831860688779758316214632012463867247870766247588187737089074210362377247981417402460235300922383473218377184860288235616478112419937752136223498516421243557096938032817011155006260120014663107382280157811759576510567632841932404700246258525738467594873061480554145838895733415690282671903745109504817258077027438154498250232172170266770918061515219876225178948524023535151516972514488852428899469668923980929020966952468773074062128880500452712066835568738697012452622641481944162939434024878084682361183406147481145104919414246554318419604343644793412277842587100631602315191338450372994395898010361675506894123042958644627776366653122437788737680837146046957674907981235034862367176590531752729922605227010681907324571977834268753295629069683117717212717727630747258434766519544456946281383320505835005148553911720675303993406494107452864973934425784153036954878898628917302073374765520853037928252762162372014641559499674250764977801830073857734714346549888743409885241277125889182878289313977904363654503344871675620344004044666938224968282160946247585212243527978403410643715791726749214986157413292939958723944736612815466587198222382257049395587353841767328050164914532693707606238671987567447962424541242432158657243787771839870386968593147350934175179701753861326640194861029068855576839450702817765020708203942482599842029359961846542392773087903665421462891658949323026019762865672674598551112759932222625925081934038543194815175640136655336814679083007104887222078230788134097973640260077826019271585579564)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [281713366506773998376993374,1161407129260459251955549687457698212751037063381664443,1155448224475428843926656811090792490517464661317894913,90258476316724378065616148794396726629827530539882,49620122134750077202444825428560846426367098754682970025739124,739397438388318973820409012793930512402479352678433702,77540817779308268053399994886883770164134057103257112365056965,90258476316724378634048507900520752500556433015760,4098318381447204343289820096881695632303410247818943521326051041231827,105816498368312189975567544778209699420654040532322192127156081431526231328400976125444412946508760063]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1685554569215020144586063946433329733580361899446267135452043206537937106915253182363496451956952061766451143141770614929584207979756816860850270594334189045207847062112022247066316133636781880846665871829042870565475180667878321551483249300155249265284164840813190299939573799690665652822724196317328151618933351240518157379018216305399841642595745738874899205208343308620718291776207578329551527946704449301868991740812687945592135454264409032723302142292427713094855698209910544215853824102868717249262424791943399854054241972443857741141375946542098207949376674037918231776733595648253003996961508746112193681128308175430504298484834782164279719556941657560465626528825697496994858070161076764970983527260198195924795793897387977737421446008236205155073943959326265397551963521527949110332600312330528802958214866890383775173341168673685873220809052600928726556075997236545892347766290203588723725582637449133877078877975550227370594396897320301380937707022068776728353308217612857248460913139558374982440643268340024673520353827552063492800202277283653515363649587936612536224641095561839241592779357926420939033041728459154792767317663004289840983423097990612965004244954957389638870206561436100349304840895444517860283446161181317744076388899415254099407072080376496496232133236121481806440654305799831622367674649311262574103424203698977642175171650088081674815853549819341116649563560038465673970149248249243717605975150746448168669291496336760621787889456832183513643583785290133512610620047268756946804653510334918636720818269560404615990202740872944211786658462074760474392368035493865514127007890270655092195568926018279929712986740711858634386648698276061744944919461125101466870617587691928031924794871879757928638514541606049256745035343821890396664238959158361674984658665922198276301987364413029059820043020405104066537618861687282469520565891331051414393620947779769947668734952178205061637786125957555850223012481497548119634259021859433001478577112838718748196003716069915477557592589746375501944344431856393974557863510829838685552926163185259426993492587146395903228935049499217600328169357201960762129085490211632715435581823218799834684185969931658501602755929102992593573775895329557721389375386081036007055413994104919758289852800547950201297061427034890753398590367058993266567227732886522113448424574657318064650310421546902838689914737669279958239519100669671585942553691672687118991652460942678578260140485639652140595804152235748468388697048936296190936945144581241220743377038073624089661200841760900560739804176135247020626777822346703292654858847213253733636737632649832413250815723733959719234412854909073944948540799244337680924535194710059222926372955367679219277261844772871747859131565634774399840066359685574959024)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [7160558564363419423102141685924198720591752203330481374335,224887064150677747962987654,1344956105193913577067951962233837830358344,33650536567599694005577,1830662101949837685836240772806078245836652869888448233838866373095626348745180543,90258610181121820409145527114266425061522896504307,36158590867989006239223,385094271473059131192599867811945671238959891258199992783051408889,74445774203715785926653876469318796795,19879019620961404099958385761764863]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 38532754308999047669055819926541687822338648528251798490016686099965057358314849036773522290685874610803086864034350865594558952469135844764159466582137989037664423258240415689331126397065664202622308153968926872439379660329511869126868532555735496172432114113480798118234282669717965048893470241566912857916917625056985655897446829343248510837542277366009923923522332479600085988590719975096103059273949802972558527186005648285669450813464328922052593010418103725537014990793897439646721574692111054634981338488721733134209720111852740081467206993725622880260932703577826984047254523158391107755405610627414474928795518709103492952872849275472189149455288179966807873783407221493749487988620932124465182871181112591312857746172237875937270039367149310800975007855760956888576359178571628290820183915138680955934190615601598601688428679086283930176699582073987667500678553873703778102192766753740760064650858699384936737793748701640242207449203992193288955144265770949408489007610358862359415204240855311540029548959320355758104883442307926276831012472350180534075783102987095505793437619060837358238149462161883083663972353831233871172442293009800228548309699450035939847835746759952680485311143691727037860833926605250494846707346164377775722020766375917294033871130797648802552703341141816949651602755039198302969316814376031927297742331580676227701840917141939045302954113867222054865088909321117297953450140263089548566151159190284988402671059997802705124540076232233801998724872953674051865794836107852727129112790043903523405434138917993165629229696098378709392296290739978767376033475678485106564936133968319857670505291217833798292150922142838004548888193654545283535065797496537030169890476540676213779525901016604213940725706156819091770913693985531713528622802195955413655859805776751067422258291171544849658380257486834226314079605172111008617791278903711223132825801055429608023148089583196911670322181234807109892556480982475508692516134463030482037282419414478038346055800674434690206461046532091529673506573832692716853292077158920320042699857241101523317504101329517149778205964431655617496083243660798782879784820231999447604842491396404275573343454529273672804889667108976017066502588256144814849839436959405102525183416966662742208182445380104374247546776416530090972148563956607296034871176025041489208890823637219521162010723518338177992931492567346182288827941202458832757754381739398625644101242748577415462964790340875580737869982863794717930178829045432481148876855661315009357185496933868662545116668891013195132015355994509018509038748684580585869594076638271006163452146299712032586307052344249822612831999330775648725211414224869092862217986562619719566694350623876365283335486224848862441309258498849598170607472060072720821077220724501)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [29694725349282662428428952717968950,1344956104706590976799814153140022646588998,298640393782505882844218963,281713661744751155781781077,4269863264768640783,98525824786,686083697486815658125580708948123398457122,739397437986606109105755292634055322537840174280820533,202063426606808986057456325711746221930,609853798722092796931508153953072018081694,11017880409756393816805502613822981971082037206,406488040478841774696649880932502230744520718395939382971897923557,6057143811986276924526581804291150814941580805744001992703]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 821323747407979034995603237736102987299675420527873033984915590090687768282715418216043513636645144805056746928192931069510279255073502364332206972813139475325031105918630699619223913134430226126460106389975735185066956714794352158373879681905334233590467664295061664151805787306539020089180754556862902760349885801200548289909462547465383076799405769387228084462726209508642364597963291911116045700009625151877330713157378050858705907526231091057642474421304301493303653018115890602299925019836477116165884950674806858391342815280144489056412211156645266337083938632801545930912334905230777234143020961939127201207923202523363380930672354363675566041981810855640029441240504305752464178296146888743158728670227379040433437195120414184397529211377633094440081171987705365845174136955716995801888450893853388196989661928295803990782859649144571111663097595490551322632812983435810646384193228514771027657241214651501124244712937968313547466465355362072397472428460812615699514235726268313879481157584546054076504917941389817199946262872420204903112713870861298272063037502110352920482982850340035083024616990084581624321268742635379336784915161668070477262387582223792887105075121652841254765552339341706209112633077700231832694445675871105006090411231444237879983240314494514434073664349719676683193805819675580089358796931338627355570225448915850786677757595822045374371548004163290038920257863228856640642155251720139660315804488604314849149779230942150411127539656326967459713882478515322418782815633759255302347113509488648193061397575324681058465769067735418343316133887689175912063520747499053699057298456434503071447523332224015684076588755658093072112210051618462060137748488669429370933845819091645931473986166206281766312289664126935075324559421254079200115259970057393901917507888808314204856927569499715270084773206715180271455972801617712758361683187768411765544918584070707979566973570219725391338924242503313955875336871250537215597571320762828421548711941580512925325173135627137505190122967262650000216571852023302141769755239842021550859763893464730265960468849190054479225779440260183943341037657343107559684007944738426254452535325486408685576056872196689461121859097365821927331479301450854377964656194079273181815774514620836572315127993478890929027131309571628331220331460789584560164126704832635196005498571722872469646665247880746407283657076002278075418732695822099250467762754757796456956474628006626415462688755802255416633688185383657616423254105462789168933575291609167464978652119461980295575061362074360906591978948195521687977178634309870442606806061400461617593041575533977022084872092905148239840414507463957792855714621176572879802661581917877572100986677393784151612332411011986406298957314940186291084373992959574465077994791259036)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [307103760972453304411572366,4305896495001389257,913002641218691881329022156704189173865745977613306059,913002641218691915889761363357590964608288282538756300,7160558564363553456277647830653253625987504142584611162319,7160558564363419036538048982432403601713590630364841330896,7160558564363419423133378949572373944273787751166379116753,20041407714882358562934741536426374,4197744124117797255,34387919741636398401930,17306690520512781600532459644576149133025626513,26616221138153721768463727436066204590458983031209039452695585182469835165,739397437986616997476719980601768197792669056332384742,25385800446120547305962,224885883414924250289981931,3852641084775860607278713489900,34387919741640693434868,125626163862370936128908991305883240954,329322849627844000607856418877354076993501767782427083793765131045575240796671]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 317480144619303242378877646432715575959496411564741137125188906567664504905235110562022690033008176366060444989804931989240496158033815887973884655843489293647464174470516066720219523854917631882160035696626604463301552954685657994975959407834456252099718941997536760485454078788815760352957107513525288786278683310059985662901823776851946522029752036226242794467064333597830310789676816575934705454947178752463287704968844272342413544727178084584293591395873855170804335317676250145097015322698477292586151513268289518350430184592424424466272451947263978521300999837726429017152218360893540609035401228136336864953601562054401634065665812301983901086871000091972529674264689378073339065395504865674390973885046681547806650292702908488266583446865171335356620182906815859475936601558482131391124702894016039868274041844643131018340497495806991985736763819080825570666502128165539169724487071515402052121039970728295416045993215825103851258447853829582322609864147721025782384233461292840381879691818982075043345165282819479356515478076457298987608694843625675515182421473944046553863314760013785744638891477469504223551960254204398914024011626391711968864218485214808347166142391790800981896340820307672478022738777621503560163453553746179371309303401847847311318715067824959744878439107360167102434767490719201378329774288959130855557236355385369831889176230628498411481424206552203411204089125130485878095977027186708844836726401604594628932806501442310833125970598810809612929656679787051489344471706830074686822215117527597620093524780107381857810619477626830916827760182436212551268990144996958965276035727334762011810789714438190524212659641177083034537457995628520969436089436844337136099685345825002668369663684144846839618607512195054614562647821717054349404620290166190821799601075128698073582226537990098102799244465872479153798178063451226293437547254934008195538176014596804402341636811753735889015281606880051374659899992732461503183742918778503850723442064814945478719766664370661070024992072619474668270827063602120351336712310487641095051965867115674035243213954607289686117113909454944801774933437832923926606873515142540258336645952904045944868413602432143353906785410844699118987478732248243855502076021971280931298330215235487641553289333084291244679148627901561242440297325266904081021289225382659217522740670695849681870898208631282013852995800611539231352447447704565909135564291584759020007857569542715422069040460765263655953680635922527946000287090331252172231882478118588741599142291873205439221418210545576500380710669993471889312797600310431437613295478174697308222948565111445741952515747734105002045893510668466664421529033727995217632288191697466229468836335541857047267286742738441961368166653124779802632914847939768022830232179695654743132192025345727497928752290649935502751032331168323517154640)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [278078619405901543845841584,18662075048369671683230018701445809,1842265156935059471575964273333,2278086541978758059120802384567,2278023677836138098403449162426,90258476316725708024363057263726089576174329219779,286541542846814190713555675,296215901279343908645587683,1960152059466109557670251157799530032024299,1344956104706610783839851720852520457128780,406488040306977756046827730795380217479620346435158769195195550587,1344956104706610783840885441082190061816797,406488040478832794868515640096696395045952623728906811845419191279,249064842565041821543779312,291386100742541286229396466,390030382159935445500172718224010274451483520489353852715766369279]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 29803716424068883618250060184636197136443009478863566267640157464752186789925684252827028090140346961743177453567074858471645179331384993221613540113253270828046710877663846052192902599526864230174612191172114129802147263732422720151666584892657965734989779354268000517686341343673973309797797275017475486937920119453851495048845653492435620749807730971268378809662764674445709969195826031601766694931316261804864185280410394035284331706402586569337166117534443494905676466227156700128374450422152320024678547851477211360187888763157790866802759595803054043497340710202113392487045292380171982074884708475191437522689293576601537862443868965291107803085674277351846272227312412233594546475090254723434469823182578581813665311540236975348117910334472309313951091296497513693380177849829490031867939767600827615998268973425637276399301627730266958974229422587796850893427852438780192955645896818996506280265931581961799422298481317874605209242428679093732940190343299763555055939293059142376602784471376157621350920283432921251077527603463299255071838389289597062656349098925730885547916380569288222753525289005380831664489320453797437394863814721846005791173449558528016395070191914096307482090663461377092825352502630518458218913976225445565266432611667803551283683884761681079727856632057074402132890659055712405245815592507017023255337907272134622760529184744672644120459722161717558412376666628735319970532303816681247328272295299863801378821273315199401083010617605554896975344910800125224064482390515955906740545111037527932281917737484544526418923712766017739739621917159327658848780276818715178479105355468443796036225615959667893869645890539713762971712274131511699081018506260541106060583275591009654895081737541236819814063563879069444148182438339043270157903286776613179154862570435323202067920067639498960646527256967721751635502918386880988825987233081487474504633718313303472352883122227251551687955513737662762853288214387999917692428155931746805595617343203207686920585789748044029224119331257843206103680601733332956897018309461977010074162524857883563902890006011741229361776400015098723960200740734364136166602371655803417244741416959236582477027350583442023034268199991105877594107866000731681927574652970527748900436142817075376118055099477845154287235661841881593726099028116346819939503893489079544601573683137137370310141842173294618915970484223625328892734743254147442283271194669059318233533145463694305430083375465929919666482990037044519148501507340161140143201317835114269720219319568424839461192825491217790704536993937059357480124420966467037809804747846978892255714132719376823931507243946114714342818594869305884632815266741500516729520666182132752811044893827936797693000667389791467323157165944726699269723833074733728199936172913986599581299057915451992312251099113)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [74445774203715785926203503312172993593,16057565671146612885349941304738898972859714624,2347362826850734793379020360839,709462961361711334192799969018907131581427018106129671,131545897609469233194990411625178983679787940465932,15578613962243524334339688568999194,20041407714873061223674251392240942,49620122107787561436219100155383629208842085773326734238928176,214005255367933490402610487,406488040307034636230255252445445131213812996951886459607840968005,49620122107810948361872613243390349873755870145494913828244821,2258231144022187413586283416918,1960185294871335021176108258223552088788319,49620122134750077961024099708050490462632249698212709624302964,739397438120710067327765328748662700359713769785642371,49620122107790486803405422771146491243617885064060931746811278,739397437986682336344034693506487744967208892298939821,69063669320143748763953065834265024600494019202479,739397437986682333680629764277968345448566528146656696,2367223068775175540833073188281,2426638141161691225218866040251,27278950614593716151238735845723410843208778484552519275369878593528221145,49620122107810948897117760474562282424491442949118103626436095]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 341533868406481102985053277721982787139600067036041285049017247543113950073377032862267594437907543593809925576821889164161260202387761439841716419439838140737564481330138699255256538112525912446461460624161475748076358487516132673323925613419516874071071274465185417518656749782126885254586953706389844501081318474514145698126859160066645013339474770128883370953099334583346800571268115812405959567349120977036258232505620961837736425753493761634845844626046142794616001133115916354617788004417518840753187419922402957621102452115751638459238803761087436688458958970144748224365740391111125556650928725679786966978714629730806774524743651198361944203088474190815691418937775742238754115395623959158298228941328735587168143239933234285729283345634090620652439681039747450141287976306731454288414793386084630146575430330195042374771472146626127421323900769043679386598157019544044434209709761211692284877150545753043241590047660104855687608196555050537592456695602503123364231518426037742279334826691147642996533703905556464832063999895570044521823554211385125894250672461418550730702453351415101373460693356721757596657148128014495514191637499923561291935511181709757097914109111865962471795292348123507896351421997803536590157558856355293534687311192462824539223391157494823598100228045544606499846421755008231674149191690853488624041882830502981054140776803559625570544327169297203237983543467068713490530240604882729107253912195552156718437840343968956379729587796671999420756588263680186413204446989124505097928284516686006219688904449464472791151021843826632695706375316319631375374088346395660403720662701364706145053711664091951908133913325756952985635460615577504790027575253177168447738198117702888241466520877799787779352446288023968705298917224953850431988376517823344478280586189537484689139331840479671468245755311766400773274490647151006231847070746922853597854039278608235410906074761593483751013347154127684912829071977252729329889422745792368832350335001753253277475895898054599834353198527994061553268976944738780967284937043352920545333154459793758651121084454487212920288994213668299466190915061028100063731384490713283248487778256389378068299672986803965987221454249990029262874161113455051672522642330514091668337653603758839196808008732386605849435911331923014106800824383579290921246958746519910638452702757104647040111891923922734172725849015463239624870415325525392936367784588455651366939293248592908765184684234345009018412434705413046152579697655416886290018846485877748913070907886333928811827157259027374117338866985151490468279329350072116462672227524045726019137106210751217526553411576262115235920053149933184559776952953021429521097500713871186625893471535354847280993831965220847864479139091808112277389382125535756540399114054145191846202328010226502306689661529296146194578570338872784645066075162678269)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11017880413748540162055229754285095808346214030,1059667253037283072587566431910940646094251274366176927,16227888790322041605967730433216160,4341982447566081698,19554550529287023524878791268159140,49620122125770611767104620797003893934075386027127255106834224,35569520102706621435700,10749569041486028668210990685920369925790617504,3842701297721087790193910894497,35569520032330361065387,288967659762475920837955502,11017880411754697950435125559857053237614333881,19554550656232057643419075180089280,11017880413748540162062483309202783583394451450,202057990574411994196176856842666233855]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 129229117551130779505128009436167892545951120272531108894082898636678449813583272790892657397811902221300230452385152473622474641261714436743645178400985446371005297051960560474312977589231881428473469242885389732310010511190723957561537202883168755467493783813207865569749488539971235330882552853384340452362984038596876820455845693415015215729767556793468909312826811695180430771001639545964368139113882466046508579447634551943659156422434340929046017345309516908687589602157141568708469311775874408711103229325518851309219525490775502859210853009506654616238895380983853491664916082727024647739159624906302137862500556263095407392903483231856811683864510257704698989993739081703631643425804140841683519190493877270297889101498794757054657946482378147188583509653881172845487030299502519945621502216824827936511719584752629049218147914043855810929812291214410421191002819490884420725726484950845912411801033178666736221727269693741509710180421295207650674940838724443766459167711957030468911174344841338173206091193657909913790453090706261656632796783533070084541764058644344647673104365593004192158872393049915968239360965455714467057909624798684571224290461023004221808995259555351631538225197058947617903228927168880854808908629249459144428299984161906590118146676488431845918996752468436119279306494937850051372483643321063831010554652692429787903462957810225255637772705744761324685675622740705364154224846154849333093322832441879187394047115292738221952277579004140215515214363892833626291286179121867794722965789882203744114618157098398889527346005047346160499180699766767743809966663927641717213756933198349200316816479815196637442676228961070343610331262947003407587829748537245317047283429103686948484225945761033310476769551713080253758019080282928295568719677928076380680853737731817923478420110350104929655732168038887899543461026697473035029524496505619939458014672089711658784704462414083130360034489020938938376190259070952242923064912391793953579545978500542137375270229028591793619891012622637041287743292298341855869177094846749170921883546180508457719541551854123752158098916302203325617580518076295608070554256498255720000885509487837116235663168926015273492657131168589066409906957172778407900638139461584969660396175093637979430015136329194803879365140387488189843759923430124588588081089895472367094785101740213361520838499312922303205191366896927172714689225477903106319337736537914903148850970680375788593094991305395317941058560204403341679781529995970326282551439420177072729687020317480961540818811581422858588591600584599680606039730291991665201513053811318881155597462611048919979030444688108767330824242770723971284283439858793073494132048699587635113410600854456457895176678972859144664464156283962183824120242672384439469176242221623573844676424300756525637846033939993681595390)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [8975203870119734264509720684386988556573159728680099139620,34387109093712060666000,3531053024898437312,2278020050173145198672265728289,1344956105193913593992913364677696802902318,14996761703473433834183579507783647911068333115120315368198993067749276047468341252415,88066045149871437919593063524777566978814123757950,6057143814546492318795665545786594303786633781024751079827,6057143813084856653768338743708428224786972395960104374685,11017880409757529631679232563079432027638190527,406488040478832775868146806654818307919297146671276362464146575829,30403369055511730377175,22221943599508692146605114864932523968325363419782943044234964534181341894547000054253,5910012267441694282810624587227464889672917728764361789944,157528852745400426952073382576247853564,40926997187886046762562196634337334429547970515455]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 392249244411874043466266404380143565148919336216560940958186290430269419362736249009297968946173186771619774409301875736112237635727381902800200038187752218533090810683165138650223957811405890914507499492090637668212115712404701358032847507760421564041890556020015757239276535185137912653830332396698918173711686515391606129350803893310531519348937811316591384810041244214227590118757546144227876181189625620283148244533452432657046797585574372486343469759676052016966758184299391745446445399073278053957240504609516283410489966929678859585314385280329878676794220732294136539423563609097811494347810744846390210608108426354057206010387944518827468043303608363390227292444322519986517561039443131764359195504628437380758253987973704071880631323373927603322084231658885165066523184056883984255066850123558015382371560320169211638790289501538831524708132936050655759603039657827970602516950935728724729304415273604826586686641886428377124118791204484801213864787851350801978247133563531636939395971829810597639700569708232198345548598654012938718258087096697241159495091763244724723190011496928425723080145776703023680774486429553188097804449153119743572850257719976478786921964933938192175085861463614193311601125901791325359636836821866837154981856073991251455254837238254754298393806001819175879096777231974046574521717099700039480387128754504619391431003994425559593028422171685337366687039599271665062859717924470668882464086263937978803286300446923058292608768277652078196506388860206687686049613462024053109534907083836828610537314814958752830380275986913516451295038118637735000551585727699813919189803735445630087618437025921725698653443426784403510318513467064989920009268954547901584593718184567455212129381666588034114378603124293866551578071121325986971450479020685007814898571809743624399444416618501032681477543391361448660909786254631283282650918625933897727780348170931350456499804564245655252952619210761978118319511434543976952592236669728695894114419056868494688527665960225051327464321874334785506001489729429880303882100576781011244778647137262054467081530075731790325421593242123226768118977766327260301226579566080771533185557159625289282579728083366558579680253165193243838777156697117017765312793005991356652132567809391994583192362876286502143263654149262737387858443844075199080359739955550957281576552312705300255670723431127568464216219201745963933533046571597064276758631027297025680741340998415626363904785957872262296460147555215630292819997309985235586341264046963893370600795035339206988755890530856883960179773526133674774967720342513635054213027310569715563028099631969647531550133134881236897169361275061624486267376965874701848874784996737674041427395140332260201873625528264910004189106049968311612897630880570066127354632858570819037859297294090875467371138528975584600)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [164179212000333206309036007474697982816,49620122107774773296908788973075549912514289589484313233347428,2258210590806577476935735202666,715448172150401225329597826465749035436561844539773826,90258476316722384304752109834602910017983079535519,6057143811986366454182436423244991434467631369735030199220,74445368307871626802155031202707788726,8926164058117193774188306727890291485112476423603147068344,90258476316682502515871543965138794340586819441593,4611960925595816890,223469163515699028399200764043487187829905127300061615786739132915522708001791]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 81541812313643866170667073860713402753551679093205022141604297738460292622427851369030445707192002155886944141857542779548213455060479603841778029754323639561475264033314615264851038075372003223141973208603266811566811935436167275398668401490460380741789800331331253702085584304560981585198049608588327028717232948206497154028050648628008406498089908461314377040037937877567519215069810097083387568327232803861599657767944804328116259732921891528997421315993671322952269756436459111784330845724756520523736579897568110778208288919559858551225594234409858754555858052768510073399619649202968878749916797993666973515968728949629355999530630939895823579485010267803551000028060261367544627083717790451915260788669604869795514597748778269407056309194507612788177524940676429752664424526082085131452401782623358173038920692339798502095076132021390987298566243651916939028120901033432026577201495556442201949203461261815533471688843266568696178703393194423117023306746426559786792278454805204447393177286484308247839352102690407604630845393272127564501054094965150003134065760739282845218624241026166549113708710268912704595207796934732905073820105359703142041347322568744228936016348965193902587738516479509870240142613260846695225792505938130852651583002498491009143346200772981502696309334509551915093068242467034343771634570531867896978808916214691945863961012538366822394050896448170567329644734521935812678977071979551498567583510673597779938409317857814718051533007201102168575073558079902245187237157619990420055573254128495616645508973378187113533728801384052929287484826710627475666945364236490676134530528389534420566068734030752917610621412156807164971221390137818669748839087331086129561931652947204439470043124136594949684454760824104832467832389432913053510667414359354724907521905770468111625527046534063009427138843840863903790452500929431400764655314873858049972325050483341147512034391603673480234631744444296512626871255700531248687714978948901443643536361580406724582176779118076918292600010076794877605557066792039431203738545833802710480576614934145949406405714674276806608705605644603602847396759471111236367564751697379953768823543084549744959091826321217279120121186728593275332238767800052029017989355057525478042642390324413251423736198169469215789396197327225584716972188635944442919541808877931188208168631221414618752070056138009427331557267117617983824701643733880084708511191066219849056315261961852138779984761553193054698457014585564491600996288055915776282887146022645850090310493081498707463445244186061675090284550972580236095320182175273967372906087584699276170845604749394651445090671834755383722847613442072247588784004022042780718441082517228846525970651359780925531448946979887575892140222115653597946815727126336630687675280100471923023448)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1344956104706561266238280161515339420816769,18904839966870992696293464899769764,739397438254514460753432120592211954543957982364030403,6057143811986366416070811328129596505364163693232918910408,1006415641538098595004544671076485713187146414336854486472909985405926028916808875870470100440,14996761697134869692716900835758519008847489679850711527590528272559702130949700539876,98434860944592298039425672115798902087503929977240410907971720126975835524932975911508009871478117887]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 922668848554851011000754728103865056795121499095450076547907506809580786806698090447964450369322986472010685143833396696865680920397720430592559850313182528725869650617284612581617329968404486821492434581066917891795790952545918273711843747651234624067972406751947327161159752776453038920890191047796143423548705255868013315256151952736204432741752944330277996595945039559785303852176882879747027935593255825138866986645463528263455912420920424498148755607359602480799407151949894433590602551701383904364907931493425631285953565225945206579291804046184685034949228167240826222826791563613326256024443607004165082977379883861196957121783594803763274573287022657773804858127301893177185037420564883785588049523159316555266700303897583908840062553076116274527080853904763206411392752459263886382535351291290736365988959601172212697202673328800846228178198758317021914441209554974417185033756923775182735218243879241428839814519573842719441554661728091798764598982842816183818487862542657819381359717971204983897023135467178046008271285381873116562638266197261676245898998001997113042506269347804302897398211580656097556373757875239587479876701231635970691467617272577581834566296187832759667453983605476605559168824841104214698308028640273052951505296956381804668850372887340402714017785749026406088184992933492755606155639257876411952572028652049394404935309210764779420145935130778190578796766774913385567651506074482152290722824614937936464659855109194898828591585842489752888631450253045027765772914049133786550119956768750493573967967546799795626877562048126939038253893402817742054397642030919403505266764367173075150114448592449586071691861941672109063635263456720058352841985337874978400005267396404972176531485548346646963675041433879354948708392827588736383719705604131897739691909617020450990171123182921869354835369383135903366145985730285351183120860053111450110642398409457710654011558720126568670635555427250861734307627500496058971638524564734640961341923287192155512323799758560651782966827250941932132258032037932542064072254062112145464014813127394191240845529643400949418386183183369194338002024517728043023463052362918224569515955352772036476933652844327087778050893087469777852082902757685308787743149407044416795745384151621900284186188158090424642070252834989456576915271226489602326849397768089881274989836720677335812024756163652065803189993194986248792829128523482018949692016088508355147552314714721597633915603329882896229352051730979223669344032698378887833101014463782231753668063746411325470273836355510471796158892915782883850404245148449208576482798168631368416531225580123926261423243446102003595365863251262994713433013483278940092217655456291102415183394127220172737604533716042599240900324716776546354133665955281947273577039024980704850824912)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [11017880409755825919176046136236203728874886759,1344956104705967042923228916984592662288370,1344956104705967042923228916977994787182584,6057143815277109028093606046580274706697610552521379829759]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 27220765439772685651038011804167142451049578251340568032259750672948582318934697754872027545497898870973763013417268853903414103066781971586654213065777976698856065295455315319293075917111659787682635785507060150154400584588297431764319052928455725386478720306141334587890606119558051049411114232537174105562680671720883937346209144382623874904461430495701184133050232677400290041938234370622761178047672714080777292870338606498433820259386027227305902460522721290570971427293856979268915009175705628758319879194024278883448638314579782164890965313243296877837148479701901718707668229724372674853163391050432896701491290740097196516842210429450172979954169329306702037645797586589220401158154657688694351298965982141546028327930005686046190892559542331523440977125437392763060375666473958570047933688834269755311568635926720109088157511749646622903164456016635840102588480317725356723820205166226257021354178056227380523829428868570178006673350734886764155650825555604452146131496170807998323992036736649582209468145978509974200920806056153983710530831912775159279650274447200338737580913686350106059226363114830162297702685086715650232705661965080264553234141528268548903515610679306044529739848525388638646290567681454413084763509383248191761116983016783502741181406073758732239039578833511812529289635453347516385981299744570023015585072919858385970055843438876289039576533353069812747165514083123375309076273393932116380039175568074340335518586224303255215715814301705803310325459902342170228568135730852178460694978520969232852591908502852592644747459891755578177156268449596435949850227674333060115440169089114856295559800196245526476660605543110778715497758945634401395902810816838181704018232363963791826670474516278558789055446181622557514330297054552991699078288983281921214590221355507573314584854645641747574484433308442429159825684047703259224410139425900556132655903344224675872409123995492046025457072441643427404070854967831308707849124642912492380229326831817408751592563946541866393713526845747744251005718170865756765326996373402579054774980820943907693208268630855866810726550622966178998438193627808413941032827824622938480358921505957827454888378473261393689293343611284301498336862505008596762356234910782058941868151246750383451034133046569420452513812774313113045128218475902517043689893906914536817972589464016554984465984698477529062552479348544718564728393354985224867350721171806607872307171953381889842716609907717599826351155509563715452266954726893263307140294655243761626469574543886239618656209243740843116975404553923025636238326279427263852537712533463266762131075927574724064736499144856904393950098720299701696113359208610814375188032468073552140682684717896665706905283334265201506028905520639296869600146616)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [164179212000240117544339467404540401682,1344956105437302416147968713224994466158746,1344956105193913500904148668137627450726810,910009485865476384206314612878238998564963949644011965,1344956104705967042929869834931917546707427,34976918497709161437680,90258476316723713695007173997540816445879719516662,27278950626120484884814695716945786260436110975612468167805467142674012671]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 37619794319216115432756742664616938401652435865855359328729737675065592917929960585963053247324066458903951083326104978819403479940319347823521808814613696555274681337197428592356284991270770412168697419096715526111595720734269272814257892887479168607982472575037619421742794849300709030625379731931821823181557091230900944754699921908494135399339339318746445067294566434634951671222421051499895861648192590230675888727058392389426475128989749481957976847955804678520969199681782058207455226039561580067940097269170805236011762904569075221416317424425435102193280446294767682695622154168323264823773278850582281399042708857759852919495968579499867615931525777753869263360256513563966730822468278431331633634812414836761006042923781074331250807670545122274818511224025871847062073754970331147333774056725555066724386311137678678024086094418278084634505382750118705915738805441230169836586816327785175678161164075455488147763497159429206357279905726678551953963649788724366683479775183039646474361236590476017615774307561300306305638389097239100285238154864434978392383374873899781873442867805662102306127866243017459686658882714073038893055805369791786356143227090589231281967945900213729914262816814978003443885701258741655378694549964792415427310108439186369313889620385278147065141399703349469505414725162406510145974698663723290406998070056135162277227412950977187495985927688987439406219411426249707411018077207676277826727047117630140379684004721272440904663103966831148106923961163073355067823372224680465043991408645529628650920223572967856517610531442497052267375859116151170133438098997418389552252609333381572796342536882877868074021223495385107358312813294313825735808912439847279913662257407645410115841962968783437348272245894576105066481613096404132764153352916090368170961332489002589960278279184087927609725414838675029967243673491822050413424449452976154157813564251105207629130968853702786212289805580994486475042090957258226309773403886900132477795289501283724408654436215674584003462116781554738321718334268517538972702645870954676376970875736185730216833034822012736066141473555884454997293625165537650770270171724808200652088216110032223171738179985722102489425747950961634569013947045398777859015367519245089664990346819727900004952316604939380572881282557001799883454245549832506020496724837948473062410178883773507020974111925842859061530594259540169274207264454176821315698257153119137533544055469156636365143233322503711186647180391030858794432495613515763720745173441130125971629254797004116574741112038416184125014922313125646211725686277915890171179564026868593456133841049513223742955857123709838910272065942170104821237033303845938586051177187916653846867772822762436477826568004082544652921196231321835640679541374422916699548111336768797877784)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [33649401451544508094996,35274372529599109257751,20041407714873061223674251392178718,4341859302263773786,19554520920288395507373888308992665,638505388362735755302482521704561300716919521263330144225904220830,3747032277394578079,406488040527884625895502996777408162599591485479493079460344191676,739397438254525428219061146605928595307798645538282361,1344956105437302511663439666397043282762624,6057143815277287738989401689027970223819411623228495977364,72318269135469839687127258299599529681337570425386892201843609,1344956105031654319586126613292997641067424,3343439874766986369174940304731958160351977557219642325011158583729132,11017880412419311997845185067724167763719347188,406488040307034635134084422956870962474172103420041382566122740735]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2602468052464977416466361247747425245505650280453983804638760763212634397676361383125351915444556732000609232871337068767578225912153450933487074611050118523753597662338620578027686627642219687902557650014157432665931784037405954114859536705400170370858639207401787833179869976912549527743548214498206051826198712413922898287872217462157129857743996375078259682870660833925196372537028063128911924937224319242971018757508068009409494216162204240309425510068334000805274301449864618130383495177990631566944479138501019321655617265764955595953023240981529260678654165073853888079061009471940792099267936536519487070663909612466494985308169928872850584891956854597191236697535149487496592171914651905291889856857248002815870903755881857259811563203121410854388433990714841866731271821470385990525148414066076838160865479130605443055404637472009029075753539871260210373742361842339417158415447278924183697607680278627803358133915903261637240255792954320828401255498114024465229710931649999787889852916555593038210120944958878510183048234757800453084844181690057174274916567612643277846332682703300645955954044613931081346835956247093849478075766732952607584195557002392564933971731296005610721763329789283736578887668183455155463884086954637362298274361059749588473840324963882791543345084745354282211342961367404133156877904267115916639956639209097896278270536792327950973896008346433645362044937289709968735231673504923565496374752263124024981857380444870300060978250040746104716801209603487891427682650843136607760509813614238371886361001901389288624188479806405063712637125992035358755630001319741885862736180980077299469932371432451379070681441605185264857335670841091048040564793182961057273368161365539300449882981909808169285630701571318231773802400802254464685629223541701648964798586373376440729032771286557255308848250544361867019770369044041999866111626805906022468072292265787893189056634218847445861768449382778748639780135726767547506794731688523232711569096525619290080560850214271015671421601222983534810114100877451283843742834586836779848568820357774666716129745213816070339956589459068767300881168493078415496758218836785800025691995660193634799968287598670833987035760315398998188840777278892005331604517659163271950873528211101480382421252653959801191902764982551557596631600749916605761192523218520563374439810844554571817032313099773483626405643776723736329758092698169567938904323733736555965551015167274631080178027030506563929696005069662320591806664377656379195178600245809699652888006173267885110933066111825838143375578668370504371422637632620095725148693753118436242023079677092358473771983621704081011253494606980254780591515095133697422116790124664575958053540580445261150337825331507853806133721465520316380903443453771517922722151386331250129326139328)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [11017880411090083972349708252781893034708294737,638505388362735755303954370887664321844260878669324936085298928802,11017880414413153991522558877079878354139864366,11017880411090083407841796783730799905659411873,1393962747556093796456393091766547576544675,6057143815277376963748932151877116290013904707395974847932,90258476349429373561332599875325729866154796899807,90258476349429373561332599875325729866152917065210,4853196888127643047665223586880374984749697318271376153498966100794879]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 54392198988061182570969259796577531055327642044120201705054962686455115072333281315131363604930919282447908568662569443749908744330434771913387093513083827549283175576412867165687674798489638021042700493952082450385021717302203828605579078153330545792006353996313102316885971044123429259785648478624934908796524035286191909302600294153436143926616731275217932767180629272336519186986398195070016229204294378836171677662143265368239793015418296677679353743884655556719225500781497542795988437806769971592371135298981699844675153441396603272955820020012957887673837038510684924363435981857494450073021642164873429423023799387220986721177807466968234473182481233682256539565405171497903075533546016563554606149602761194077020923927549710496589754036946560189899916756071227125929973393457369661072104419574596139614731769469649017487891232798806947495750295916588150333665716165979600559867518504399822639771106118897574085817301458497612040184683377209649272908737936909937305655301112178964418780737086430029299382735657776311536295393533407204674102155072987119919114719285829443295645631142208718501174114485672712208557720909223850146425275693362665550649192908123928839158361259085286807694050001091268711380333012235090388947513408972187491951208893043767754298147434283721587283690421003946393991166243962492225298220642346094760151442420965655926285885735275706730800671669136145402639019692705966354096881360258495806353120066787995214194994643627895470050608226264856836032042591119023893229336102447629543947859115870161073182629019481560725294747608498109849323583608405256688875763843754534131012996232127431921360253016935935366168871601130540051960695185345055329939844346337892041714709011158724553412297072287959733450230122526133687770834456710168911673554936041329305137082354164356001007687588872303488127198906327546232659474033247568661395225352706096791756133201723611654503666762527946028397519603126407002504709127610427191628859678956687488070977300660078112278285877978626295553161122592779278547028242711776503121891133985701743334913550816454445584145385404405000559333380034362311490944943465841039764771028797094838379656763833365302323929369142177141854139488013054425954728360126892784078563907950261869656914785441018324124012104022962006410239605349549564778277571615198902613917872564063130684254669775321338522069317855008639897783854089864283084154083602962453744415710345778693162409745523071866818056511289081583371141656262428002841034690056963224493291384429037964999013466615432515937185747953992445946030906825475088586112387732545664394332408274377918483947083050315017474828353514213463422459805511919837790870611928830509151644532956678933197482052619731871174261650947124559812332637801623050320251928038319943634)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1344956104869394947245722752013400546729544,739397438388335343928684122191784672292826391674052182,406488040380753059790915865064522987841978902679555274690971262588,90258476354874556046659799967334806319501766254427,1344956104705967042929869834931915935965065,90258476349428039627817786912265287703332218200046,421297581519252538367544747786211599093273383789013766732468609023]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 38846368450745036136003587471465853179553015355406452218682897599815199800158616534356621461824720053597269934515749871521809821932643900714177252320701710178073147375415346229703137943815918500223794466366642772070621111784041225676318817105604661586260534028072836298800816169462343357249805192143711032601856240032481626854155580539074755291015034430911870978863605808323985017293694683968043450816791518046491756754722399996769613250593558584880381604113704121173011207983714593269128642962180069665928204977691062603468920805281497588170313406909099468544328584602516410402104099671449147905273254373043813886149283295248030467258872069662307222541675324104912851784667174036454975818128641111701680898923974938917434771980251343697161946676105139708917783207269338733554554015748146600458980184285860413674370363442762202626743150313174901186108305328723342125072863294246287776312752064792957516093171010051328189231155430582378154733719040911741094082208417027247016685183046084824384011968365766059613208497860217343458988364951021747266711716951607906998883698578357988842180878139618126440192288783183347001912135684875225324330583057822125328986205181306760752693553475132193532870666684602426395279970724506155629493086161543723546407080414933441927148798697968856521807098856384905070047071285221460329413921935158629812251006513432000475828198160423978446189330302066298017832963175864570138258416293223021622856002837465627018939867555559772429505032306232001869136618762945480516583563716561525858338501909112814707335534246278764552130800287209729530020582005032568373373009892288860798696252588346365649599971773917685643308790487866341075695531518450633863846665552776987427899131407403974768485832303608566378543146622611175131702521971049213289006498225066713310442983086560003836393095113793844642198681789808092140269865979215543200140050178671339268405536406017214892492089178317543421232130464883722396451025336934447386753846096338998911279951659914087731051303154849398930267377391680873404017808975867061555626842011874418731530659497828781561402172084805097194432783842524880152766958408984463000824575461939184798210061099736859705751973158120003820944358807868548402194875661612300115139551557554871861415445499527460929355446650962188389150362243754290006549426390319093480553604197816022235978561982657743312542064789678982800637071955561441867197233730180741375936303828256137193214253176467463600280804078346418676816650753956902172016454300507431479387967834131172392942815169089639642009610169325353435788079078734820505931107912011633838777351022307598479243310440192322992955183275295395535119233157597636593648822391781126816180972672587678647556225741730113483774069787229244093512110833279107451074364650876)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [49620122134751175782086950247270528164227195058103447207763984,164179212000240117545150126334462386350,11017880415742381987375184189215958043568201908,6057143815277376941935636208178392772333471299385112879388,249064399789193634345607459,90258476349428040033465982612372113590273237803324,739397438388318974485591482726067192741022790046933334,275664604040793704572051803,90258476349429373561926823183736867108506593354161,49620122134750077247378473287230567688203903624837778361508334,74445774203715784450518033798634332662,49620122107774773296908788973075549912514289589484313232564731,141045167292681233903093428949189667885712701612543]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1734134824601629575432230693562570603563433420707597932909711415154721201878022523679025037027169600671579279948631239613034590611932929887245154636565438485622846160222052580939319702825679075565971648619428243275889193049089726487652731572914414818897089350815920467215021367152631946730606868341106445322486099665127591925947049279823216697868841726008391330976773873403374979850178984760731441789107256024531490081773550567188246575458900174739861298394724511625771562854126257575936178020637474987333949449844618603733097808758391701072230644046301140883640234062376066747592921459467508052090756214660675553265332346530501940503599881412590854343112200823957872283397839566846851089441447387970699293642334962273684497120214783479647632802281641645152725256501372010328555096931888049985995591029014953921785755501574490341825226288253542426907977484930831220829808281292425104396631749072377282202554806883062524179996181241476853732690940454027053047970364891337540428168154416680713626967242637228043812359486817217526405912702370088812845901213977855721152980423197172259182898597109418756079220213504105792630959957913837906784290868829128951760085105988151207680524589368896962765592736224193696380796697011424752645654413902117990927242291452353533989778397555471598870408021143167865431037730081446526580226160359441967455124100492742838698137785805115274002983427816956625102410555858921521816311057994854275964801340286458388842062944055021084511256888439482653684926379363878662023675391842605034561103179690860123579764228199063583053074104906948335488453819572916102660351670619645434015789790480157899926034385084592466664508916721092516086569749344895334024740679572013764437788416069490839954736892581983784224776381674499340546594554754579613406580910141226267007597397773140991202106465035599635563101541958770832881162538832192412514655036620497019894187731344324186089405542597315844416353262922888894569052469514513753301511809465824237193559959523135712218830597030654870397682944223183414469383117253515185705572148659967062833869253788913981628685789018269419799798885450227753345100724758913335689419174999181353999807077372644778881954495083372250644532317288650455930428561713181824280475195335385783260813298200588643989123056939235169579552010345079761145547959604828834551407554148143460082171902421939303306397503604397523896974062302717669710970227286784856823599447075957615991779303409361505906084320908148487557051507253626052380947817308281650904075311953268166201304534315574603285759258254802893107350671055955996609963936954185845144152621684943638815413087216612111324061191155308313108621407486810451200420449618778843022584424295185555841450860040771269030723249749474313069613478174893966654707540)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1344956105193913500904149478796556567536554,6572080276670917687703860528149756284060397099637188944812,739397438388318975150204916047748041746317780270212034,6057143811986366465111353710701823521869149728033723638732,739397437986600665252498575378585649986538597781070814,40419875609515402426766096541735732077203989253108250691887300052138746868,331119621397587227309613474009077081010936191473345322876727912827744258679807]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 141576192545811413840347267322850798813554062571370788020264427134014989265474069278981124563904902961182682011803025728411928413095825950377926396919127529622344945920243958254922551309977757864802424242342628550914767187691185246463093197605367837438168204094250607553378904544986314598353956995182902061781623692764484662979958736582780555992030343389026351798714509842926137130149155250223278023646187317599188405624073825887262309679849968644956677274303366191501256602501997436669967223674389971081224018468792744531300671348161089959686757830525916801933966469231164664776057422137014943668151631806880238488336614038571537521287831106938539742530909790645361824498838246830801586581826605901489072032647199673999643147757537741584387336207538039138899623562400058668139382409333867755911184839370297520712906215380495921810553390322668902728889969456342943626365354584985450929137822849720488722262919540731844378453592137779459167389824687574720613054848524844954961881689090866333974505717391427201067819552742573208671619515951788712409232031260564024130292189186467099089487632689393050880018443113209056108146485272647731505857313589039105240684405121178173719036685220648093286720171774507406945602681295523155225302972324113402054809783522310332835723523096109363229468901745961448258561316267250139973230508268511185540313290117649221584198056583931708242369228899746976599572301781417026019591679747278158811992212712169468639924159340248908725727895757311177389100840340036399969704277050541245064196182156569253800511859647415114186424136358379652360853155777617090539309183317357804062814346535766063870059917917648426269370865092330115230033630254452334540998858477378530174256248176685023836211162301033430048277363348921583762406398403650885143947944639573218635569924547379211519954722603399186963031770930585866056966967591732623737869295488551666862936512468648309014724534149374177928728592688151052069347592841212341312489294264673616217561425661848094253504373753577484147518453424839604259507135510570506676833987822776600465042282125478792568229851120527987836790131636971364938045260756824357426750382623892183740932095622265101392220033587603764574309384594079680723372430770771387415837368839292907381732193866591827711818487692493985511453301130474953936677314920388242186791838754603086497673798381162239822968338960828238318242196216136880274249009947188304121836260346165323091733293175733374487373179728662494318293603553451041654020198819353887083337068377305343593288478122278129818115861836566283588224375073473801180750378211805254625414803242328059579915718498634543639889700545936523083667738492400656321424236892338680414547565059059880187700574035120151434301316459359851826534036411468)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [11017880413748540043220239537806376150467437650,11017880409755825374481219925659927072933930100,11017880413748540043147702955611830272250176638,34978161645170427618516,34388874724658114717044,164179212030093333210597523614932231546,362874541335931,106700637405565673722625894833597787042411342882250,141045925882841882888730691397187329095117785097718,19229982513643664121678484942775807]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 221808284686905823672468503354830941653888588279209847977713235664268391459426679884343381073634059622686721022692547931599668522693893531372214898653408327456734006265354722243467235533018114816016093226860758094003088388006268617983889277459271476780241199182672525177605548312275454334013851502408597971325273103051810447498936867828947115388247760157337687665030398628350029175508561372083829298109706002485997264211964127023246212802721655874453569895204554230821492282222988957784458836217310856412270581759288277268559233823214972337835233726975742985840548008783885518544775396505004621121573361664647819039940291323399390864067016867940416774413875023148301944896508615860578219807345843242668451362764144668674827945537180199018893441479910064335232721321680275527581314688540966573220031288080024599767171135335007654998851020684382228568587545860377754602118968676033544476456294616560435955850592388204398790498926210119274982926104017322381917075976556995329386045318415275249966978326817624196294508063579218575005781111846912322064852728817920491548671754267293756662909415500569955140209851359804256625819724976425741247706902883862000778842543816716058406221298257002101857265970861831683680959726061561371903336260915176645511831332044841801064960838785687023384347247320143081715152373362519006177419117818796695961665788420580735060305868506545836854709345031068493194871473707647038380138752553520405721635291962348470086880142239568951864329689798128684138043987884776931393377865030254628545480063139241736114017483145830990688904464052364020091649891514147258414451742748505859952862950353351442054553022481949489355977088259659036435900917386622742596079873133593814988670093838370363055349228727285018573947549423284369889377657650203820491994972508969526397718597000049966648724521242404302892110303530399798484291194512191326614738001580845407923171171779044224691913489743931284166086469074621161421819675929885367106332644577764412249927400906157205264465590307287214497987353342446993764841560680258420437644323143166516255350192868204437038135056903611519132706369905383597482631705919289885770345090224176169076604497366379244255725321940088340036352491098545224745796011393712343320294281851566138904727402795568686542747991555156567578446827629855623841681251710946688600639407357661520069948646479983180531721079413856131638334109395064792095072276737748010225686644363775144460189479513714245834043968627639722732499245873745737608817843396762358797261581810532033932802605514782811611111266988955506857486827666255196275852379100256232976782565376751304124331962083874642538800914672254837942908320583433421351740977430409951481603415462048309789752074403324760244605142040509305167056499698398704316249264690931072220601491236826723235718918455332)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [20041407714873061331863997884491436,20041407723352955867629577962088109,20041407717308326769556432088557486,20041407714873061223700641013655509,3329950026799129077783094431874851783705315307037183018519294723385343]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2344742770603480321173199101860954435633595702606787017535804495067665765540394141426800110630173869265656262471960955360302902183510589540928945251178209483013160929884856812874103943408852930916784060401173010624065764749150457087136458574182999048425240693164384207548827108190728736222367159509524852805952636533558294242719814077669188544041550709625105616152033241219765467619387667319730301108778389796803872221565563251939034398273345902204400459184910974502354297903983791795792327795011503408011369120784075445034002824141313395573486695262396536024517246237710569088186130267063574493124316605757389969517095870605329571564143274773831727664119857609461352928566355204825207207848453725199857464319861579925522948032246293441963591868140431148382179229198623895812009735272447498776664761596269044113998327100432315205008253221834552361701264543426782731985239465623043496552381206824636341159417504368843458511746683318747807395788997365859083476795540420484988981179647354150508869680326769530335592479182802579397011731784843606928719133298724638457009660518653498549538796399098930971231286815093250525590940716837321443167928872608522432961857091937102811688797670973729578191269822773099605892176187381890910618446859999126362185682436635672767045467273355953776412339251071927678607981817593271398738903913233002293698759200405228269369414026042559204933993566750711960755293431661792320930843529833640986009800296282164414253286249931434965921144899044161334336561241636365941347355041109248498517131091593161541879109183778136776711540932398597421400261096794181634859270174424643030989089529507023433406021334162611109088964967181921609669172727419687539669249734645751718016788997436724232348536163787682979280299437514926592002809609352389883798311483148207644154956070757811594414461210536222836129995253032464979048600753610849696434859221823517004915903699086054076400649080625231276722249292532598418135210419800353160057130053695573777710872133594980271210376383425887437712674426556398815879449169863551585543902630152812296938805099799870633746212170441730715711334020299824188887108756841224038480747923181463516636294456940510245197493772009973231311849596714087645686607281202234346177277067981264540265688533559525403217076061653656570817689477688376384035561290055123520983316498488916623795014162813728068708182743661088331656054987894287586770812721051893488635932993642929617954086069508596567670370935100355724780024210470623487803536044483532856573379041290898895279133178838155637705463773053003479003024192935651660211768841420755781635875425336511747488068077730234422036515680234015540664189879156034398363161537746028712938601890662264881234323035462773859666414495058168479012988636439109078834758112)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2446460902694465481405548292426]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 331 s44 26624 (Replay.Compact.unpack 331 26624 97854840176536840951961750828193241361192104515559402236901076735942082336716878974090295607274011187209081998799883838212559107485061870371409946315409163951591611131076257289934010207234120008381560398067251697057585218893220238017430345620940836140880940578014556522359475331920176846519982168049821224273780127342324121769563481710697716952506690284556959270881843378627337139017987798725272556848414274077872740093095732179077039510878080202596091774340659493104040491543547523090505676725633445515085206141132693171093449065236861324782484641275236523775451785001912052019512106587362537719546763771651528143622729767757643749973956665320498058107878410480602318419491265567313019795023302091867410275870030843342365465723876050368734408992190395791360032255937520446445120887602053930223898124543044528192153600766428368599210075873729617220515116802616268013233925739890762793108058830047877433184299586639888695234017488878103638100149516444717646126105342151115486543200168974374958533365608300252532470979757416866485404967181759464467097998435557461722680582982004388271287502593296038850395721887769032278032433302128604783473170968051353447999742670560836134166938436256256932508721330164541412297337679390404874840769361533142159987182355810612099587189328478462073956838076252938192582677329110108475760926680664708144835565208152960058679411804265266012451163217655249548289437213790096913007938772838017856996255452970325653961049941432304968270656383374745760924281494264994635974315320905286653282723515998478799722315493620006968542300355188474732302422641160037751179435206285115553151021361269577609285490566456565160070094467472830112064666819592400890278644908355067126284626879763199301208242754817059767884489853474203322895168107372872400)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112346.Roots f) : Sat f 229691843857776660486775533785544976313941216738534442893030887979164368896 := by
  have h := step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))) 26954
  rw [show get s45 26954 = 229691843857776660486775533785544976313941216738534442893030887979164368896 by decide +kernel] at h
  exact h
end Packed112346
open Q7.Orbit112346
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have bit6 : assign z 120 = true := by
    have eq : assign z 120 = true ↔ Seen z 55 1 := cell (x:=55) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (229691843857776660486775533785544976313941216738534442893030887979164368896 : Nat).testBit i → i=50 ∨ i=55 ∨ i=102 ∨ i=112 ∨ i=230 ∨ i=241 ∨ i=247 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (229691843857776660486775533785544976313941216738534442893030887979164368896 : Nat) < 2^k := lt_of_lt_of_le (show (229691843857776660486775533785544976313941216738534442893030887979164368896 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (229691843857776660486775533785544976313941216738534442893030887979164368896 : Nat).testBit i.val → i.val=50 ∨ i.val=55 ∨ i.val=102 ∨ i.val=112 ∨ i.val=230 ∨ i.val=241 ∨ i.val=247 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
