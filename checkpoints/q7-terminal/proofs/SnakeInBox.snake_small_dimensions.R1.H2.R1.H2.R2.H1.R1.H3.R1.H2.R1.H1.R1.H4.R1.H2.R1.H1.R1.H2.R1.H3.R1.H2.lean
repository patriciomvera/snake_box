import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit112247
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
def fstPort (b : Bool) : Nat := if b then 0 else 35
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [3,33,34,39,43,51]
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
    (degree : ∀ p ∈ [0,35,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112247
namespace Q7.Orbit112247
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
    (ports : Ports p a b c d e len = [0,35,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit112247
namespace Cert112247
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
end Cert112247
namespace Cert112247
def RootsLLLLLL (f : Nat → Bool) : Prop := (((Valid f 4 ∧ (Valid f 1361129467683753853853498429727072845824 ∧ Valid f 168)) ∧ (Valid f 2088 ∧ (Valid f 524328 ∧ Valid f 34359738408))) ∧ ((Valid f 147573952589676412968 ∧ (Valid f 2184 ∧ Valid f 524424)) ∧ ((Valid f 147573952589676413064 ∧ Valid f 526344) ∧ (Valid f 147573952589676414984 ∧ Valid f 34360262664)))) ∧ (((Valid f 147573952589676937224 ∧ (Valid f 463168356949264781694283940034751631413079938662562256157904123007964536898648 ∧ Valid f 57167437642717661861846934048537059524608)) ∧ (Valid f 710509582130919511711526180317532025520128 ∧ (Valid f 178419572882921822670824281165484162776301568 ∧ Valid f 50216813883093446124297610062498869867353827852983004561408))) ∧ ((Valid f 743176689355329604204010142630981773819904 ∧ (Valid f 178452239990146232763316765127797612524601344 ∧ Valid f 50216813883093446156964717286908962359837790166432752861184)) ∧ ((Valid f 179105582134634434613166444374066607490596864 ∧ Valid f 11692013798267769735078959542428457036962903097344) ∧ (Valid f 50216813883093446810306861775110812209517036435427718856704 ∧ Valid f 11692191507331070525982118655183442203593653878784))))
def RootsLLLLLR (f : Nat → Bool) : Prop := (((Valid f 50216813883093624519370162566013971322272021602058469638144 ∧ (Valid f 25108406947392819186041555504221542509420207914052143284224 ∧ Valid f 10889035741470030830827987437816582766624)) ∧ (Valid f 2105384 ∧ (Valid f 137438961704 ∧ Valid f 137441050664))) ∧ ((Valid f 2975429016356685924523747567383381240971264 ∧ (Valid f 713811682219520298560974767508049904244097024 ∧ Valid f 46768052582424759922875946478703839931325894098944)) ∧ ((Valid f 716425050797473105960373484493125884108079104 ∧ Valid f 46768055195793337875683345877420825007305758081024) ∧ (Valid f 200867255532373787243949706035810756545775142601165021118464 ∧ Valid f 46768766032046541039295982328440765673828761206784)))) ∧ (((Valid f 200867255532374498080202909199423392996795083267688024244224 ∧ (Valid f 200867255579141836850945449602000778500731415149109674246144 ∧ Valid f 43556142965880123323311949751266331066496)) ∧ ((Valid f 8389256 ∧ Valid f 549755814536) ∧ (Valid f 8421512 ∧ Valid f 549755846792))) ∧ ((Valid f 549764202632 ∧ (Valid f 2361183241984578420872 ∧ Valid f 11370875573030079695092125881939966554013696)) ∧ ((Valid f 187072209798858547294839782911950972131745166524416 ∧ Valid f 2865692036413086321318370816981925173995241472) ∧ (Valid f 187072220775006574696630860386562309450860595249152 ∧ Valid f 803469022129495148967632047337140503059979579826297647398912))))
def RootsLLLLL (f : Nat → Bool) : Prop := RootsLLLLLL f ∧ RootsLLLLLR f
def RootsLLLLRL (f : Nat → Bool) : Prop := (((Valid f 187075064120019387351081406190642072116952607752192 ∧ (Valid f 803469022316567347395615021601900590879804670018076259909632 ∧ Valid f 9444732965739324113408)) ∧ (Valid f 3213876088517991969283246547190774287948721332283008387907584 ∧ (Valid f 3213876089266269389615127193632012456011702642385754787938304 ∧ Valid f 3213876088517991969250579439966364195456237369969558639607808))) ∧ ((Valid f 3213876089266269389582460086407602363519218680072305039638528 ∧ (Valid f 3213876088517992013841180801286140447696845927828465068802048 ∧ Valid f 3213876089266269434173061447727378615759827237931211468832768)) ∧ ((Valid f 3213876089266280807553112698345180798976146288595579518844928 ∧ Valid f 696898287454081973172991196020261297063936) ∧ (Valid f 43016 ∧ Valid f 8796093032456)))) ∧ (((Valid f 8796093057032 ∧ (Valid f 14637586295471088944340522113284941383991296 ∧ Valid f 45675413380286921971238723685360805124878893056)) ∧ (Valid f 2993155356740902872686923910975610601216110479015936 ∧ (Valid f 2993155365103682322135907589051504953459246043758592 ∧ Valid f 12855504354071922216185689884384061871826181279466238878154752))) ∧ ((Valid f 2993201025879476313586789883434668200979429538660352 ∧ (Valid f 12855504357065077558289006461599896838461269767397407973179392 ∧ Valid f 6427752178532561622423657414958222316268700135403902656839680)) ∧ ((Valid f 2787593149816327892691964784081045188255744 ∧ Valid f 151115727451828646979584) ∧ (Valid f 35184908969984 ∧ Valid f 537010208))))
def RootsLLLLRR (f : Nat → Bool) : Prop := (((Valid f 151115727451828646977568 ∧ (Valid f 151115727451829183848448 ∧ Valid f 151115727451829183717408)) ∧ (Valid f 474284397516047136454946754595585670566993857190463750305618264096429771459732496 ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960155685514716176 ∧ Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783086096))) ∧ ((Valid f 51422017416287688865428768789248859429646888326447400226914304 ∧ (Valid f 11972804104203914506059771476080836012500162868936704 ∧ Valid f 51422017416287871508531944755052388607179541316528134206521344)) ∧ ((Valid f 182735104638945483819667198318852193041774542848 ∧ Valid f 51422017416287688864742759537536247487304725117864955512619008) ∧ (Valid f 51422017416287871552436536864659552917077986665804595921420288 ∧ Valid f 5986402075801943544339407841337532664657873825955840)))) ∧ (((Valid f 25711008708143935777965958668835716406886885316671859494748160 ∧ (Valid f 25711008714130155140621003840365621751390735797493830694993920 ∧ Valid f 25711008714130246484467892503927274466277366571463650899394560)) ∧ ((Valid f 25711008714130246462172591823267386340157062292534197684797440 ∧ Valid f 25711008714130246484124887878070968495106284967172428542246912) ∧ (Valid f 2147649536 ∧ Valid f 604462909807316734871552))) ∧ ((Valid f 140739635871872 ∧ (Valid f 1897137590064188545819787018382342682267975428761855001222473056385719085838730304 ∧ Valid f 1897137590064188545819787018382342682267975428761855001222775287840552374388229184)) ∧ ((Valid f 1897137590064188545819787018382342682267975428761855001222775287840622742058665024 ∧ Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132341312) ∧ (Valid f 205688069665150755325819909103449452949854270081838647980589056 ∧ Valid f 47891216458629555271484004294702815811216329299460096))))
def RootsLLLLR (f : Nat → Bool) : Prop := RootsLLLLRL f ∧ RootsLLLLRR f
def RootsLLLL (f : Nat → Bool) : Prop := RootsLLLLL f ∧ RootsLLLLR f
def RootsLLLRLL (f : Nat → Bool) : Prop := (((Valid f 205688069665151486075941676267454472819097637027328214649798656 ∧ (Valid f 205688069713041240977182037639693715575128440873903984251764736 ∧ Valid f 205688069665151486032037084157847308509199191678051752934899712)) ∧ (Valid f 23945608235260191150584638980983489046656018840289280 ∧ (Valid f 102844034832575743043916251648569873243180899654711961515458560 ∧ Valid f 102844034856520620494536432334689494621196301577999846316441600))) ∧ ((Valid f 102844034856520985869923986988936105480742824673879127134044160 ∧ (Valid f 102844034856520985869597315916692004555817985050744629651046400 ∧ Valid f 102844034856520985847645019861888422400868762376106398793596928)) ∧ ((Valid f 44601490397061246283071436545296723012091904 ∧ Valid f 8590106624) ∧ (Valid f 562949953593344 ∧ Valid f 562958543519744)))) ∧ (((Valid f 562958543495168 ∧ (Valid f 7588550360256754183279148073529370729071901715047420004891101151362490972529377536 ∧ Valid f 2923061814117951979293116196693031741260818284544)) ∧ (Valid f 191561942666775563440936264140319908418044339226148864 ∧ (Valid f 191564865667262632096956343617293376200002605902987264 ∧ Valid f 822752278660605944136511116080838217714872661064450147304341504))) ∧ ((Valid f 822752278852164963741472561569795188738995876450753225712205824 ∧ (Valid f 191561942655799415413534473062845297080725223797424128 ∧ Valid f 191564865658899852647507359939217481847759470338244608)) ∧ ((Valid f 822752278852164963733109782120346205060919982098510090147463168 ∧ Valid f 95782432857412970107848719143175012664192719713730560) ∧ (Valid f 411376139330302972092037212099789656191964655096416490414407680 ∧ Valid f 411376139426082481894517934844268141704026262789568029618339840))))
def RootsLLLRLR (f : Nat → Bool) : Prop := (((Valid f 411376139426083943396068153461254585142212355173085152888750080 ∧ (Valid f 411376139426083943394761469172278181442512996680547162956759040 ∧ Valid f 411376139426083943390580079447553689603475049504425595174387712)) ∧ (Valid f 178405961588244985132285746181186892048367616 ∧ (Valid f 11010056 ∧ Valid f 2251799816306696))) ∧ ((Valid f 2251799822598152 ∧ (Valid f 3746527915612080055285708376801784187150401536 ∧ Valid f 46563958696790876487034287460286638278632800256)) ∧ ((Valid f 766247771324976959379333806744291029712163475476709376 ∧ Valid f 3291009114642412085201970895314861303134608169169953641082126336) ∧ (Valid f 48704830235849816308621716414460880983206920192 ∧ Valid f 766247773465848498438273628331719983886406180050829312)))) ∧ (((Valid f 766247816283279279617070060080299067371260271533228032 ∧ (Valid f 3291009115408659854921291478141054876180619776254575633982554112 ∧ Valid f 713623846352979940529142984724747568193470464)) ∧ ((Valid f 573046784 ∧ Valid f 38685626227668133626773504) ∧ (Valid f 572522528 ∧ Valid f 38685626227668134163120128))) ∧ ((Valid f 38685626227668133626249248 ∧ (Valid f 38685626227668134129565728 ∧ Valid f 38685626236675333384306688)) ∧ ((Valid f 121416805764108066932466369176469931665150427440758720078238275608686021425240473616 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421795351892408401936) ∧ (Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035772416 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855491767336976))))
def RootsLLLRL (f : Nat → Bool) : Prop := RootsLLLRLL f ∧ RootsLLLRLR f
def RootsLLLRRL (f : Nat → Bool) : Prop := (((Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492018995216 ∧ (Valid f 194819320943399265234486865657843523932827680768 ∧ Valid f 3064991276551087771080217818756653197093564360612118528)) ∧ (Valid f 13164036458569648532059063514822327804317921754924725023033786368 ∧ (Valid f 1532495638721564234028592107224456377993468318717050880 ∧ Valid f 6582018229284824266475552105899647100005090656909048649927884800))) ∧ ((Valid f 6582018230817319807341435519740123392139984426534068863820103680 ∧ (Valid f 6582018230817319715997588631076561739425097795760099043615703040 ∧ Valid f 6582018230817319801632450193434154602922255962729807226580500480)) ∧ ((Valid f 6582018230817319807252237983463871634589256967437194326087565312 ∧ Valid f 2854495385411919762116571938898990272773881856) ∧ (Valid f 154742504910672534404857856 ∧ Valid f 36028799208390656)))) ∧ (((Valid f 154742504910672536551817216 ∧ (Valid f 154742504946701333537226752 ∧ Valid f 485667223056432267729865476705879726660601709763034880312953102434744085700910776384)) ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687181407569582489664 ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687199421967018229824 ∧ Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968075194432))) ∧ ((Valid f 12259965071950406459377834129627749521586374169262555136 ∧ (Valid f 52656145834278594093982309434346274071872823752911016818949226496 ∧ Valid f 12259964341199631350069340907908656475394615607627350016)) ∧ ((Valid f 6129982537491675681260482378499965259308151300203479040 ∧ Valid f 26328072923269279211971160824106607518162077453470553480615690240) ∧ (Valid f 26328072923269278846595773269452360907302530930374674199798087680 ∧ Valid f 26328072923269279206262191831354250933990595231647448568250236928))))
def RootsLLLRRR (f : Nat → Bool) : Prop := (((Valid f 11417981541647679048466287755595961091095527424 ∧ (Valid f 8633974784 ∧ Valid f 44040704)) ∧ (Valid f 144115188119896064 ∧ (Valid f 144115196707733504 ∧ Valid f 144115188117799424))) ∧ ((Valid f 144115196701442048 ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748725630278267044096 ∧ Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872300777728)) ∧ ((Valid f 2937989375435218415158481668111785738243883925504 ∧ Valid f 49039857322694544240879683619921896555019350841894109184) ∧ (Valid f 49039860244984195056332540086762419002860642585567821824 ∧ Valid f 49039857321981094619098567199886046818093608339027001344)))) ∧ (((Valid f 210624583386154230717816975761867568317182944371392825782324690944 ∧ (Valid f 49039860242843323517273600265174990048686399880993701888 ∧ Valid f 49039857319840223080039627378298617863919365634452881408)) ∧ ((Valid f 210624583386154230715676104222808628495595515417218583077750571008 ∧ Valid f 49039860242129873895492483845139140311760657378126594048) ∧ (Valid f 210624583386154233637965755038261484962436037865059874821424283648 ∧ Valid f 24519930128557987334452531298125571495490178155072716800))) ∧ ((Valid f 105312291668557188172621793284389411182615719958139463454446059520 ∧ (Valid f 105312291693077115364974377687220045413335834179756269753451151360 ∧ Valid f 105312291693077116826119203094946473646756095403676915625288007680)) ∧ ((Valid f 105312291693077116825048767325417003735962380926589794273000947712 ∧ Valid f 2475880079147221304383373312) ∧ (Valid f 842498333348457494542454670967768498622328934674453621683693551616 ∧ Valid f 842498333544616923042537626172185458995726093819510719495228358656))))
def RootsLLLRR (f : Nat → Bool) : Prop := RootsLLLRRL f ∧ RootsLLLRRR f
def RootsLLLR (f : Nat → Bool) : Prop := RootsLLLRL f ∧ RootsLLLRR f
def RootsLLL (f : Nat → Bool) : Prop := RootsLLLL f ∧ RootsLLLR f
def RootsLLRLLL (f : Nat → Bool) : Prop := (((Valid f 842498333544616923590600740171274053322107906088116851866203062272 ∧ (Valid f 842498333544616922860028327467410839205397775476156528930284634112 ∧ Valid f 842498333544616922859850618404110048302238662721171362299533852672)) ∧ (Valid f 182687704666362864775460604089535377457528438784 ∧ (Valid f 9128910848 ∧ Valid f 2305843018342596608))) ∧ ((Valid f 2305843018340507648 ∧ (Valid f 2305843009752670208 ∧ Valid f 3151365693087909233704588112509269342178292793344)) ∧ ((Valid f 229076042272456377237747590061428050434619080704 ∧ Valid f 3106407390767671497451252104471610245382236274688) ∧ (Valid f 784637720029739698653995359024317714519620594895052341248 ∧ Valid f 784637720029028862400792195411681263499679928372049215488)))) ∧ (((Valid f 3369993333393829977439070652798772351715366014304457057951996182528 ∧ (Valid f 784637717106739211585339338944840741051838636628375502848 ∧ Valid f 3369993334178467691440113309869643356821591101904626115721138536448)) ∧ (Valid f 3369993334178467691439402473616440193208954650884685449198135410688 ∧ (Valid f 392318860129051058540049378160768080798161948880740024320 ∧ Valid f 1684996667089233847295738107682201387099143261224555688427121541120))) ∧ ((Valid f 1684996667089233847295382689555599805292825035714585355165619978240 ∧ (Valid f 1684996667089233845834237864147873377059404774490664709293783121920 ∧ Valid f 1684996667089233847272903538395480937166157031695755806767591718912)) ∧ ((Valid f 730750818665451459101842416358141509830113755136 ∧ Valid f 10745839616) ∧ (Valid f 9223372047600582656 ∧ Valid f 9223372047592226816))))
def RootsLLRLLR (f : Nat → Bool) : Prop := (((Valid f 9223372039010680832 ∧ (Valid f 3656619739085268480582899421588742863593349840896 ∧ Valid f 3138550871349948970630563926875161861780784261644614107136)) ∧ (Valid f 3138550871347105625617751272424616057701021595552601604096 ∧ (Valid f 13479973333575319900987272787209671897639355060920130113872389472256 ∧ Valid f 3138550868426956846341357355779362964207354546513502011392))) ∧ ((Valid f 13479973336713870765760453239478573427286364407618504462884554145792 ∧ (Valid f 1569275436063191432917602683741220098510222970008790630400 ∧ Valid f 6739986668356935384729939629486210719494720820215797928194316697600)) ∧ ((Valid f 6739986668356935384728517956979804392269447918175916595148310446080 ∧ Valid f 6739986668356935384707109241589214994053573628634174168102569246720) ∧ (Valid f 6739986668356935383268443567341607433946821371429083070628760649728 ∧ Valid f 11307843584)))) ∧ (((Valid f 11274420224 ∧ (Valid f 36893488158693392384 ∧ Valid f 158456325028528675198362189824)) ∧ ((Valid f 10771103744 ∧ Valid f 36893488158190075904) ∧ (Valid f 158456325028528675197858873344 ∧ Valid f 36893488158156652544))) ∧ ((Valid f 158456325028528675197825449984 ∧ (Valid f 9160491008 ∧ Valid f 36893488156579463168)) ∧ ((Valid f 36893488156546039808 ∧ Valid f 158456325028528675196214837248) ∧ (Valid f 158456325065422163343633809408 ∧ Valid f 36893488156042723328))))
def RootsLLRLL (f : Nat → Bool) : Prop := RootsLLRLLL f ∧ RootsLLRLLR f
def RootsLLRLRL (f : Nat → Bool) : Prop := (((Valid f 158456325028528675195711520768 ∧ (Valid f 158456325065422163343130492928 ∧ Valid f 158456325065422163343097069568)) ∧ (Valid f 497323236409786642155382248146820840100456150797347717440463976893177943756617034039296 ∧ (Valid f 497323236409786642155382248146820840100456150797347717440543205055692208094210561212416 ∧ Valid f 3847859779535267839333138973635838887687884898304))) ∧ ((Valid f 12554203474609803325665199006700005518084953815524891951104 ∧ (Valid f 53919893334301279593170471972032881507558961530961387888804043423744 ∧ Valid f 3665216676359302035803961440982848806953905291264)) ∧ ((Valid f 12554203474438533602540483820973011201751014399158962356224 ∧ Valid f 12554203474427160222489233203170827985431963734790912344064) ∧ (Valid f 53919893346855483063761145795038097489198833759076563400275120881664 ∧ Valid f 3117153562360213441477579628714242674582930587648)))) ∧ (((Valid f 12554203473890470488541395226646629389482408266787987652608 ∧ (Valid f 12554203473879097108490144608844446173163357602419937640448 ∧ Valid f 12554203473707827385365429423117451856829418186054008045568)) ∧ (Valid f 6277101738772134591679524791701062271354830556325415485440 ∧ (Valid f 26959946673427741533439127377953956934715065158177130389067519754240 ∧ Valid f 26959946673427741533433440687928331625813973550017605056883494748160))) ∧ ((Valid f 26959946673427741533347805826365974032950476391850635348700529950720 ∧ (Valid f 26959946673427741533073774269366429735787285485716332282515042598912 ∧ Valid f 633825300114114700920150294536)) ∧ ((Valid f 633825300114114701332467154952 ∧ Valid f 633825300114114709578804363272) ∧ (Valid f 633825300114116952582525026312 ∧ Valid f 215679573337205118415796186192115421052612056396682897494520329404416))))
def RootsLLRLRR (f : Nat → Bool) : Prop := (((Valid f 215679573337205118556100343375882101200165800337446067381489853530112 ∧ (Valid f 215679573337205121362183487051215704151240679152709465120880336044032 ∧ Valid f 215679573337205884616798566741955706843607716904353650235091579830272)) ∧ (Valid f 46768052394588893382517914646921056629127280328704 ∧ (Valid f 9044720089038848 ∧ Valid f 37520834297888))) ∧ ((Valid f 2535301200456458840514240708608 ∧ (Valid f 9009535716950048 ∧ Valid f 2535301200456467812529123360768)) ∧ ((Valid f 9042521065783328 ∧ Valid f 2535301200456467845514472194048) ∧ (Valid f 2535301200456458838315217453088 ∧ Valid f 2535301200456467810330100105248)))) ∧ (((Valid f 7957171782556586274486115970349133441607298412757563479047423630290551956722979952394256 ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124476655599616 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780181620877028229136)) ∧ ((Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186106884469555216 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186123377143971856) ∧ (Valid f 3077758760035500484610121444999227815697192471062642688 ∧ Valid f 12767678303733656929168860729440276447152043278204928))) ∧ ((Valid f 862718293348820486197022786507396074983779320130746779109542223413248 ∧ (Valid f 3065786138622496616939938328880446853187608888253349888 ∧ Valid f 862718293348823539215483105270356085753247471137323519566387198558208)) ∧ ((Valid f 1538908610050502304881295531211683647502708262473564160 ∧ Valid f 431359146674411775623282291889174454202990507028882668687011946168320) ∧ (Valid f 431359146674410243127741426005760613726698372135113043666798053949440 ∧ Valid f 431359146674411769636971585387240619111432447638401413895220541521920))))
def RootsLLRLR (f : Nat → Bool) : Prop := RootsLLRLRL f ∧ RootsLLRLRR f
def RootsLLRL (f : Nat → Bool) : Prop := RootsLLRLL f ∧ RootsLLRLR f
def RootsLLRRLL (f : Nat → Bool) : Prop := (((Valid f 431359146674411775249137872737907825013582205268928209374001506549760 ∧ (Valid f 187072209578355573530071658587684226516509121314816 ∧ Valid f 36172283286388736)) ∧ (Valid f 143486267424896 ∧ (Valid f 10141204801825835355459893067776 ∧ Valid f 36031545798033536))) ∧ ((Valid f 10141204801825871243519423676416 ∧ (Valid f 36170084263133312 ∧ Valid f 31828687130226345097944463881396533766429193651030253916189694521162207826888569735086144)) ∧ ((Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744494556547907584 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120726480158038425664) ∧ (Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744424187803729984 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744493457036279872)))) ∧ (((Valid f 12308790173627061671558124920093859052070578371864559616 ∧ (Valid f 48825846699994360834314583014708895070416660726808576 ∧ Valid f 3450873173395281942543224631089317417574257377470776398246656507641856)) ∧ (Valid f 12260899687975046200877392455618735202032244040627388416 ∧ (Valid f 3450873173395294154617065906141157460652129981497083360074036408221696 ∧ Valid f 12308041884788791805406970513582831627114265800733622272))) ∧ ((Valid f 3450873173395281941794935792819451266419850866443351441934085376704512 ∧ (Valid f 3450873173395294153868777067871291309497723470469658403761465277284352 ∧ Valid f 6154494468924891115248983250677215889255501422510735360)) ∧ ((Valid f 1725436586697647101353157890438593540613087858596829919416420401152000 ∧ Valid f 1725436586697640971370994426904938178707919319021751419335564832276480) ∧ (Valid f 1725436586697647077407915064430858200246855621034904900249254782566400 ∧ Valid f 1725436586697647100979013471303660465035884603083117441260134835683328))))
def RootsLLRRLR (f : Nat → Bool) : Prop := (((Valid f 748288838313422294120286634350736906066036485259264 ∧ (Valid f 565836171444224 ∧ Valid f 144118074293878784)) ∧ (Valid f 2886218023424 ∧ (Valid f 40564819207303340850780720594944 ∧ Valid f 144680886808346624))) ∧ ((Valid f 40564819207303341413593235062784 ∧ (Valid f 144117936854925824 ∧ Valid f 40564819207303484965831357497344)) ∧ ((Valid f 144680474491486208 ∧ Valid f 192544071708522474055826254601373990141551176941830144) ∧ (Valid f 49040839436808729834228137745017479217988860696544149504 ∧ Valid f 982129100460591332896396700878589988213851993145344)))) ∧ (((Valid f 13803492693581127575851640824840417665935094151926115299533835116478464 ∧ (Valid f 49232354611364571352629548605496620944884574096975724544 ∧ Valid f 192497303656302109734307257180020316883927252424720384)) ∧ ((Valid f 13803492693581127767366815380681936067345954631067842195247235548053504 ∧ Valid f 49040792668756509469906618747596125544731236772027039744) ∧ (Valid f 13803492693581176615662180480889296239657445047173070042556755150372864 ∧ Valid f 49232214307207387585949401051752680181714687127451598848))) ∧ ((Valid f 192356999499118343054159703436079553714040282900594688 ∧ (Valid f 13803492693581127767226511223498169387198400887127079025360266023927808 ∧ Valid f 49040652364599325703226471193852184781561349802502914048)) ∧ ((Valid f 13803492693581176615521876323705529559509891303232306872669785626247168 ∧ Valid f 24616574834127726794194457465269455925323135994801684480) ∧ (Valid f 6901746346790588404009589989916707360976813994979687978795986363351040 ∧ Valid f 6901746346790563884080936135782085913356139836679373978472564087848960))))
def RootsLLRRL (f : Nat → Bool) : Prop := RootsLLRRLL f ∧ RootsLLRRLR f
def RootsLLRRRL (f : Nat → Bool) : Prop := (((Valid f 6901746346790588308228618685885765999511885044731987902127323889008640 ∧ (Valid f 6901746346790588403986205963806525200217315284302851349984024104796160 ∧ Valid f 6901746346790588403916053885214641860143538412332469765040539342733312)) ∧ (Valid f 2993155353253689176481146537402947624264145941037056 ∧ (Valid f 576645470256889856 ∧ Valid f 184717953468416))) ∧ ((Valid f 162259276829213363576295963754496 ∧ (Valid f 576504732768536576 ∧ Valid f 576610285884803072)) ∧ ((Valid f 162259276829213939861126406735872 ∧ Valid f 509258994083621521567111422102344540262867098416484062659035112338595325229161326900675584) ∧ (Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910857115905818624 ∧ Valid f 509258994083621521567111422102344540262867098416484062659116241977009931622626739754107904)))) ∧ (((Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910786747161641984 ∧ (Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910839523719775232 ∧ Valid f 196222285493252101342574523552525037403307969986309390336)) ∧ (Valid f 55213970774324510362334309316543676325712949062824992550662540598706176 ∧ (Valid f 196174395007600739214038279289899763232515904650038214656 ∧ Valid f 55213970774324706473873054498258519370434079703953333761184582531547136))) ∧ ((Valid f 196210312871839783484156053048348598604006968848214392832 ∧ (Valid f 55213970774324706509790918737302789488207838152788705252248780707725312 ∧ Valid f 55213970774324706461900433085940660951963575527514534460183444436549632)) ∧ ((Valid f 98112645170309575288630902205257137536196201422457405440 ∧ Valid f 27606985387162353262384193758334941296979600159232586818841388704071680) ∧ (Valid f 27606985387162255182669578341796455506496903526031330817547699602063360 ∧ Valid f 27606985387162353262378347752134066829033826406488217284772895622430720))))
def RootsLLRRRR (f : Nat → Bool) : Prop := (((Valid f 27606985387162353238438950932653877028857468846595501422808720568483840 ∧ (Valid f 27606985387162353256397883052176012087744348071013187168340819656572928 ∧ Valid f 11972621413014756705924586149611790497056583764148224)) ∧ (Valid f 607067857485824 ∧ (Valid f 2306449939632226304 ∧ Valid f 606930418540544))) ∧ ((Valid f 649037107316853454173242459684864 ∧ (Valid f 2305887127117758464 ∧ Valid f 44117904072704)) ∧ ((Valid f 649037107316853453610429945217024 ∧ Valid f 2305886989678813184) ∧ (Valid f 649037107316855759453301719957504 ∧ Valid f 649037107316853453610292506271744)))) ∧ (((Valid f 2306441280978157568 ∧ (Valid f 598271764471808 ∧ Valid f 649037107316853454164583805616128)) ∧ ((Valid f 2306441143539212288 ∧ Valid f 649037107316855760007455580356608) ∧ (Valid f 649037107316853454164446366670848 ∧ Valid f 2305878331024744448))) ∧ ((Valid f 649037107316855759444643065888768 ∧ (Valid f 649037107316853453601633852203008 ∧ Valid f 649037107316855759444505626943488)) ∧ ((Valid f 206574487426899142070581628995450307130248129354399744 ∧ Valid f 784844244642709600032650877012039105398868049697517338624) ∧ (Valid f 206527719377292146327015438973495350857700184701272064 ∧ Valid f 220855883097298041404439906967369367655634598190255755838819914674601984))))
def RootsLLRRR (f : Nat → Bool) : Prop := RootsLLRRRL f ∧ RootsLLRRRR f
def RootsLLRR (f : Nat → Bool) : Prop := RootsLLRRL f ∧ RootsLLRRR f
def RootsLLR (f : Nat → Bool) : Prop := RootsLLRL f ∧ RootsLLRR f
def RootsLL (f : Nat → Bool) : Prop := RootsLLL f ∧ RootsLLR f
def RootsLRLLLL (f : Nat → Bool) : Prop := (((Valid f 784652729468153758514249466151559963671972336297085763584 ∧ (Valid f 15012544821450627925604578494353623961986784269697024 ∧ Valid f 220855883097298041212924732411527849254223737711114028943106514243026944)) ∧ (Valid f 784652682700104151518505899961538008715699788352432635904 ∧ (Valid f 220855883097298825850594887694228739834519120754769120680908082405965824 ∧ Valid f 220855883097298041212877964361920853510657547689159072670558569589899264))) ∧ ((Valid f 784841298255408740932367778383416349372300423337510699008 ∧ (Valid f 203581332076433046043916810350739324290073824694632448 ∧ Valid f 220855883097298041401493519666510267372535969567499729271193554667962368)) ∧ ((Valid f 784841251487359133936624212193394394416027875392857571328 ∧ Valid f 220855883097298826039163674949211157952831352611154821008995122830901248) ∧ (Valid f 220855883097298041401446751616903271628969779545544772998645610014834688 ∧ Valid f 784649736312803292418222801332915252689132161992425996288)))) ∧ (((Valid f 220855883097298825847648500393369639551420492132013094113281722399326208 ∧ (Valid f 220855883097298041209931577061061753227558919066403046102932209583259648 ∧ Valid f 220855883097298825847601732343762643807854302110058137840733777746198528)) ∧ (Valid f 392428132016088898485700000221998028037602890565969510400 ∧ (Valid f 110427941548649020708229648217783153202379015073603216088275674548142080 ∧ Valid f 110427941548649413027064725859133598492526706595430761957176458629611520))) ∧ ((Valid f 110427941548649412931307138581212839291821276355859898509319758413824000 ∧ (Valid f 110427941548649413025591532208704048350977392284052748673363278626291712 ∧ Valid f 47890485652059026823698344598447161988226335056592896)) ∧ ((Valid f 713033290612736 ∧ Valid f 9224084520389574656) ∧ (Valid f 712483534831616 ∧ Valid f 2596148429267413814977731699408896))))
def RootsLRLLLR (f : Nat → Bool) : Prop := (((Valid f 9224076274052366336 ∧ (Valid f 704237197623296 ∧ Valid f 2596148429267413814969485362200576)) ∧ (Valid f 9224075724296585216 ∧ (Valid f 2596148429267423038340972461162496 ∧ Valid f 2596148429267413814968935606419456))) ∧ ((Valid f 9223522120191967232 ∧ (Valid f 150083337224192 ∧ Valid f 2596148429267413814415331501801472)) ∧ ((Valid f 9223521570436186112 ∧ Valid f 2596148429267423037786818600763392) ∧ (Valid f 2596148429267413814414781746020352 ∧ Valid f 9223513324098977792)))) ∧ (((Valid f 2596148429267423037778572263555072 ∧ (Valid f 2596148429267413814406535408812032 ∧ Valid f 2596148429267423037778022507773952)) ∧ ((Valid f 242632655823127178868502941188226441791199297054703616 ∧ Valid f 3138793313276953930741189684473362846808742405569706459136) ∧ (Valid f 242445583624699195894238181100406616701007518442192896 ∧ Valid f 883423532389192165034094333985008081208714817967448236625486438335512576))) ∧ ((Valid f 3138790507193810255407586733398484031545344666179223945216 ∧ (Valid f 239639500481023862291287106221591353303268127959678976 ∧ Valid f 883423532389192165031288250841332747605763743088632973227747047852998656)) ∧ ((Valid f 3138790320121611827424612468638396211720254474400611434496 ∧ Valid f 883423532389195303581968871972136309926945275263253340178953320504754176) ∧ (Valid f 883423532389192165031101178642904764631498983000813148137555269240487936 ∧ Valid f 3138601938406555272989468421166627645845016579138799009792))))
def RootsLRLLL (f : Nat → Bool) : Prop := RootsLRLLLL f ∧ RootsLRLLLR f
def RootsLRLLRL (f : Nat → Bool) : Prop := (((Valid f 51070713226041444172974874365205652975181087534743552 ∧ (Valid f 883423532389192164842719463586350329487451511232247272899660007428063232 ∧ Valid f 3138601751334356845006494156406539826019926387360186499072)) ∧ (Valid f 883423532389195303393400084717153891808633043406867639850866280079818752 ∧ (Valid f 883423532389192164842532391387922346513186751144427447809468228815552512 ∧ Valid f 3138598945251213169672891205331661010756528647969703985152))) ∧ ((Valid f 883423532389195303390594001573478558205681968528052376453126889597304832 ∧ (Valid f 883423532389192164839726308244247012910235676265612184411728838333038592 ∧ Valid f 883423532389195303390406929375050575231417208440232551362935110984794112)) ∧ ((Valid f 1569420695417413359248093089100595324757046665653696593920 ∧ Valid f 441711766194597651816519792593513690750327419028845567008905113643253760) ∧ (Valid f 441711766194597651815023214922462032461719501545528022764939529095741440 ∧ Valid f 441711766194597651720738821294970823402563385617335172600896008883273728)))) ∧ (((Valid f 191561942608236107294793378393788647952905340226371584 ∧ (Valid f 36894194033884135424 ∧ Valid f 10384593717069692151252827519320064)) ∧ (Valid f 36894088480767868928 ∧ (Valid f 600333348896768 ∧ Valid f 10384593717069655257661326007205888))) ∧ ((Valid f 36894086281744744448 ∧ (Valid f 10384593717069692151147274403053568 ∧ Valid f 36894053296395911168)) ∧ ((Valid f 10384593717069692151114289054220288 ∧ Valid f 10384593717069692151112090031095808) ∧ (Valid f 32592575621351777380295131014550050576823494298654980010178247189670100814660783383039246336 ∧ Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289313879368400896))))
def RootsLRLLRR (f : Nat → Bool) : Prop := (((Valid f 32592575621351777380295131014550050576823494298654980010183439486528635623842569805658914816 ∧ (Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289312779856838656 ∧ Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289296287182422016)) ∧ (Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289243510624288768 ∧ (Valid f 252173338511623313118536595776198337343513224695250944 ∧ Valid f 12554454895823034837562403262724474679805148338315302273024))) ∧ ((Valid f 251425049717911381221477555424919036982746110245208064 ∧ (Valid f 3533694129556768659418020051159146922479384102893085516680661789818486784 ∧ Valid f 12554443671490460136227991458424959418751557380753372217344)) ∧ ((Valid f 240200717143210046809673255909657983391788548315152384 ∧ Valid f 3533694129556768659406795718584445588067579803377824463089704227888431104) ∧ (Valid f 12554442923201666424296094399384608139451196613638922174464 ∧ Valid f 3533694129556768659406047429790733656170520763026545162728937113438388224)))) ∧ (((Valid f 12554407753626221091957873684666510583380066316555196039168 ∧ (Valid f 204282852904165776691899497460822611900724350138974208 ∧ Valid f 3533694129556768659370877854345401317949806044928989091598640029712252928)) ∧ ((Valid f 12554407005337427380025976625626159304079705549440745996288 ∧ Valid f 3533694129556781213573600338868615567234532173627470559403465120319275008) ∧ (Valid f 3533694129556768659370129565551689386052747004577709791237872915262210048 ∧ Valid f 12554395781004852678691564821326644043026114591878815940608))) ∧ ((Valid f 3533694129556781213562376006293914232822727874112209505812507558389219328 ∧ (Valid f 3533694129556768659358905232976988051640942705062448737646915353332154368 ∧ Valid f 3533694129556781213561627717500202300925668833760930205451740443939176448)) ∧ ((Valid f 6277323603027262994291194618817892945313276020633024593920 ∧ Valid f 1766847064778390606906900527983612061823572091627028553124978472811233280) ∧ (Valid f 1766847064778384329805165141325148971232679507102148169042182370282700800 ∧ Valid f 1766847064778390606906526383586756095875042571451388902944594915586211840))))
def RootsLRLLR (f : Nat → Bool) : Prop := RootsLRLLRL f ∧ RootsLRLLRR f
def RootsLRLL (f : Nat → Bool) : Prop := RootsLRLLL f ∧ RootsLRLLR f
def RootsLRLRLL (f : Nat → Bool) : Prop := (((Valid f 1766847064778390606900914217299405428669140421693758376149116134621184000 ∧ (Valid f 1766847064778390606882955285179883293610253542469340690403584035533094912 ∧ Valid f 766247770432944429179173513575154591811621360905486336)) ∧ (Valid f 623748548390813696 ∧ (Valid f 47287796087914496 ∧ Valid f 41538374868278621075531766721150976))) ∧ ((Valid f 587719751372374016 ∧ (Valid f 41538374868278621615963722005610496 ∧ Valid f 614741349136596992)) ∧ ((Valid f 41538374868278621642985319769833472 ∧ Valid f 41538374868278621066524567466934272) ∧ (Valid f 130370302485407109521180524058200202307293977194619920040712988758680403185166549387019812864 ∧ Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495680671372336431104)))) ∧ (((Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495392440996184981504 ∧ (Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495662656973827211264 ∧ Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495676167772709322752)) ∧ (Valid f 212250632409925606882631063260317821931195368422428901376 ∧ (Valid f 14134776518227074652757583185035181139382514960083198092969610393268781056 ∧ Valid f 199990668083176901977352532028247634208426642337007927296))) ∧ ((Valid f 14134776518227074836657048088941844142384158218120300127218305055301042176 ∧ (Valid f 14134776518227074640497618858286476234103983728013010370200884307847806976 ∧ Valid f 209185641328372235127502614191149489310139077070109540352)) ∧ ((Valid f 14134776518227074845852021334137177292534240381022155228930739788402655232 ∧ Valid f 14134776518227074649692592103481809384254065890914865471913319040949420032) ∧ (Valid f 14134776518227074833592057007388472387255709148951967506162013702981681152 ∧ Valid f 106508445936275027960310913694251961999725041061514444800))))
def RootsLRLRLR (f : Nat → Bool) : Prop := (((Valid f 7067388259113537424841635939157499042826726789188294959120872420661002240 ∧ (Valid f 7067388259113537326761921323829815088686639544134650080612162046934384640 ∧ Valid f 7067388259113537418711653775783146590187461173153201097736509377950515200)) ∧ (Valid f 7067388259113537423309140398380813165262502254604128648592726744501321728 ∧ (Valid f 3064991081731777716716694054300618367246485443621945344 ∧ Valid f 2461217196357976064))) ∧ ((Valid f 155374324583235584 ∧ (Valid f 155374187146379264 ∧ Valid f 166153499473114484268350069679325184)) ∧ ((Valid f 2317102145721073664 ∧ Valid f 2317102008284217344) ∧ (Valid f 166153499473114486430077890817163264 ∧ Valid f 11259136509476864)))) ∧ (((Valid f 166153499473114484124235019042422784 ∧ (Valid f 166153499473114484124234881605566464 ∧ Valid f 2458965533983244288)) ∧ ((Valid f 2458965396546387968 ∧ Valid f 166153499473114486571941279079333888) ∧ (Valid f 153122524771647488 ∧ Valid f 166153499473114484266098407304593408))) ∧ ((Valid f 166153499473114484266098269867737088 ∧ (Valid f 2314850345909485568 ∧ Valid f 166153499473114486427826228442431488)) ∧ ((Valid f 166153499473114486427826091005575168 ∧ Valid f 166153499473114484121983219230834688) ∧ (Valid f 837508813083208261092836650337643968847640930273338589184 ∧ Valid f 52871142927925560202256354954600313755903128705175650304))))
def RootsLRLRL (f : Nat → Bool) : Prop := RootsLRLRLL f ∧ RootsLRLRLR f
def RootsLRLRRL (f : Nat → Bool) : Prop := (((Valid f 52871096160586789459715952377214809819571247283525648384 ∧ (Valid f 56539106072908298599536616183646558119842457136705473494737898156698107904 ∧ Valid f 788469002543552212214262927986748721892897907353304694784)) ∧ (Valid f 788468955776213441471722525409363217956566025931654692864 ∧ (Valid f 56539106072908299335134475799273210131849030168853881631732676804827152384 ∧ Valid f 3831285620930740581142230026319562864828224363491753984))) ∧ ((Valid f 56539106072908298550496805643990509241268734785810226539994875236664213504 ∧ (Valid f 56539106072908298550496758876651738498728332208424722603662993815014211584 ∧ Valid f 836742612080827711252550859341983461176888189702088163328)) ∧ ((Valid f 836742565313488940510010456764597957240556308280438161408 ∧ Valid f 56539106072908299383408085336548709170136961524088620915722959153610620928) ∧ (Valid f 52104895158206239619430161381554302148818506712275222528 ∧ Valid f 56539106072908298598770415181266008279556666141044965823985157585447682048)))) ∧ (((Valid f 56539106072908298598770368413927237537016263563659461887653276163797680128 ∧ (Valid f 787702754773832891631436734413702710285813285360404267008 ∧ Valid f 56539106072908299334368274796892660291563239173193373960979936233576726528)) ∧ (Valid f 56539106072908299334368228029553889549022836595807870024648054811926724608 ∧ (Valid f 56539106072908298549730557874271188658442541212764214932910253243763785728 ∧ Valid f 420286925466853028622399853425194188560329892537869271040))) ∧ ((Valid f 28269553036454149693619685478382912952463105804939520397913217974455500800 ∧ (Valid f 28269553036454149693619662094713527581192904516246768429747277263630499840 ∧ Valid f 28269553036454149301300827017072177135902756824724940883878376479549030400)) ∧ ((Valid f 28269553036454149669099756824885503141906043340799144952375765803613552640 ∧ Valid f 28269553036454149693236561593523252661050009018416514594370906978005286912) ∧ (Valid f 12259964326927110866866776217202473468985941774487781376 ∧ Valid f 9405767821763280896))))
def RootsLRLRRR (f : Nat → Bool) : Prop := (((Valid f 182396334664318976 ∧ (Valid f 182395784916893696 ∧ Valid f 664613997892457936634299315048677376)) ∧ (Valid f 9403516571705409536 ∧ (Valid f 9403516021957984256 ∧ Valid f 664613997892457945855419552089767936))) ∧ ((Valid f 180144534859022336 ∧ (Valid f 664613997892457936632048064990806016 ∧ Valid f 664613997892457936632047515243380736)) ∧ ((Valid f 9261653183443238912 ∧ Valid f 9261652633695813632) ∧ (Valid f 664613997892457945713556163827597312 ∧ Valid f 38281146596851712)))) ∧ (((Valid f 664613997892457936490184676728635392 ∧ (Valid f 664613997892457936490184126981210112 ∧ Valid f 9259401383637942272)) ∧ ((Valid f 664613997892457945711304913769725952 ∧ Valid f 664613997892457945711304364022300672) ∧ (Valid f 664613997892457936487932876923338752 ∧ Valid f 3200616937098408880681407766203420729987736656680453144576))) ∧ ((Valid f 62066256477278077119086584671246109620785450407801389056 ∧ (Valid f 62066069407922994148924974361704093875457924721201381376 ∧ Valid f 226156424291633194248728149500162068789430993399666748576124528213891219456)) ∧ ((Valid f 3199850876400185514607802122761504163080153803078726844416 ∧ Valid f 3199850689330830431637640512451962147334826277392126836736) ∧ (Valid f 226156424291633197386512769423069506278146531489924802035492880884816674816 ∧ Valid f 61300008709699628075319330919787526967875071119475081216))))
def RootsLRLRR (f : Nat → Bool) : Prop := RootsLRLRRL f ∧ RootsLRLRRR f
def RootsLRLR (f : Nat → Bool) : Prop := RootsLRLRL f ∧ RootsLRLRR f
def RootsLRL (f : Nat → Bool) : Prop := RootsLRLL f ∧ RootsLRLR f
def RootsLRRLLL (f : Nat → Bool) : Prop := (((Valid f 226156424291633194247962088801938702715825349957750181668541674612164919296 ∧ (Valid f 226156424291633194247961901732583619745663739648208165923214148925564911616 ∧ Valid f 3151577266862910015569514191406269423796163520729943375872)) ∧ (Valid f 3151577079793554932599352581096727408050835995043343368192 ∧ (Valid f 226156424291633197338239159885794007239858600134690062751502598536033206272 ∧ Valid f 13026399172424129037031399564552787683884788770691612672))) ∧ ((Valid f 226156424291633194199688479264663203677537418602515442384551392263381450752 ∧ (Valid f 226156424291633194199688292195308120707375808292973426639223866576781443072 ∧ Valid f 3150811019095331566525746937654810841143253141441617068032)) ∧ ((Valid f 226156424291633197337473099187570641166252956692773495843919744934306906112 ∧ Valid f 226156424291633197337472912118215558196091346383231480098592219247706898432) ∧ (Valid f 226156424291633194198922231497084754633770164851056859731641012975055142912 ∧ Valid f 1606438544250200032644629996127199181539906037945026478080)))) ∧ (((Valid f 113078212145816598699769584296319569964883005646180508890239339691371397120 ∧ (Valid f 113078212145816598699769490761642028479802200491409501017575576848071393280 ∧ Valid f 113078212145816597130494150451076626698641609725322190834099973711745515520)) ∧ (Valid f 113078212145816598699386460412530345442999378770451217563784150047208243200 ∧ (Valid f 113078212145816598675249655643892595923855413092833847921789008872816508928 ∧ Valid f 49039857307708443467467104868809893875943767097951125504))) ∧ ((Valid f 37073634331537178624 ∧ (Valid f 37073632132547477504 ∧ Valid f 2658455991569831745987760304678764544)) ∧ ((Valid f 37046612733772955648 ∧ Valid f 37046610534783254528) ∧ (Valid f 2658455991569831745960736507924840448 ∧ Valid f 37037605534551769088))))
def RootsLRRLLR (f : Nat → Bool) : Prop := (((Valid f 2658455991569831782845219655078903808 ∧ (Valid f 2658455991569831745951731507693355008 ∧ Valid f 8343699359066055009355553539724812947666814540455674882605631280555545803849240526886646317056)) ∧ (Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722144333946909884416 ∧ (Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722144332847415033856 ∧ Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719703697589873217110016))) ∧ ((Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722139830347299291136 ∧ (Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722126319548417179648 ∧ Valid f 12618568283489728859722629421555645817916697932059780317184)) ∧ ((Valid f 64365561005205645473344695426947336448893106969173295104 ∧ Valid f 904625697166532776811013133096741612154722330340629892270249418193532616704) ∧ (Valid f 12615504040696835395428206847787979550286366517652875116544 ∧ Valid f 12615503292419415063547560406549811487305056414906475085824)))) ∧ (((Valid f 904625697166532789362151612788371362109584482701662106107722828877234438144 ∧ (Valid f 61300569934891849298275680421113005837251589815868063744 ∧ Valid f 904625697166532776807948890303848147860299756572963624639918003786627416064)) ∧ ((Valid f 904625697166532776807948142026427815979653315334795561658607901040227385344 ∧ Valid f 12606309067451640062278056765625077695184654082919773503488) ∧ (Valid f 12606308319174219730397410324386909632203343980173373472768 ∧ Valid f 904625697166532789352956639543176028959434400538760251006010394144132825088))) ∧ ((Valid f 52105596689696516148125598258211150735539155082766450688 ∧ (Valid f 904625697166532776798753917058652814710149674410061769538205569053525803008 ∧ Valid f 904625697166532776798753168781232482829503233171893706556895466307125772288)) ∧ ((Valid f 12603244076381326266102987750619243364573012565766468272128 ∧ Valid f 904625697166532789349892396750282564665011826771093983375678979737227624448) ∧ (Valid f 904625697166532789349891648472862232784365385532925920394368876990827593728 ∧ Valid f 904625697166532776795688925988339018535080659404227438926564051900220571648))))
def RootsLRRLL (f : Nat → Bool) : Prop := RootsLRRLLL f ∧ RootsLRRLLR f
def RootsLRRLRL (f : Nat → Bool) : Prop := (((Valid f 6333804444548846799077019162879778175142499804449089781760 ∧ (Valid f 452312848583266394707128604733324948358031200955703484543833011434469457920 ∧ Valid f 452312848583266394707128230594614782417707980336619453053177960061269442560)) ∧ (Valid f 452312848583266388430026869352353175293065617272270212319275547515965931520 ∧ (Valid f 452312848583266394705596109198168050270496693452786319238012252857816842240 ∧ Valid f 452312848583266394700998622575570383695421652371335391687156035491266035712))) ∧ ((Valid f 196159429230833773869868419475239575503775068391804502016 ∧ (Valid f 12107927598185578496 ∧ Valid f 12105684594464915456)) ∧ ((Valid f 2884564357423824896 ∧ Valid f 2882312557744357376) ∧ (Valid f 10633823966279326986112769039852896256 ∧ Valid f 9802093385064906752)))) ∧ (((Valid f 578721348344348672 ∧ (Valid f 10633823966279326983809177830452887552 ∧ Valid f 4120114261617942195696415982493606240158980129990614450176)) ∧ (Valid f 4119351007002862504956413290126568488514795015779370663936 ∧ (Valid f 981566387079955067467697752036310435055426663108445208576 ∧ Valid f 981563393970273739945111987083638183130186252122845085696))) ∧ ((Valid f 3618502788666131107968156675446098934193208291691040658340851908005882494976 ∧ (Valid f 980800139355194049205109294716600431486001137911601299456 ∧ Valid f 3618502788666131107967393420831019243453205599324002906696666793794638708736)) ∧ ((Valid f 3335479537849960353906118785739185341093809954782458150912 ∧ Valid f 3335476544740279026383533020786513089168569543796858028032) ∧ (Valid f 3618502788666131110322069826216104220631629325393915564379235199679895437312 ∧ Valid f 3618502788666131110321306571601024529891626633026877812735050085468651651072))))
def RootsLRRLRR (f : Nat → Bool) : Prop := (((Valid f 196928670202291898154814790329217284065016076914688786432 ∧ (Valid f 3618502788666131107183521951678117092402911094936619759275681732797726195712 ∧ Valid f 2158138342024900574711025799654624184816093418672105717760)) ∧ (Valid f 1809251394333065555651434982762813171835073951958325422421426246613624422400 ∧ (Valid f 1809251394333065555651433486207972508073781069481989296458806041120824360960 ∧ Valid f 1809251394333065555651051858900432662703779723298470420636713484015202467840))) ∧ ((Valid f 1809251394333065554082159548938978943959421954253341393907029307679739740160 ∧ (Valid f 1809251394333065555259116124323981587178632471104778846926220953516746211328 ∧ Valid f 784637716923335095479473677900958302015100273567218008064)) ∧ ((Valid f 39784799108190961664 ∧ Valid f 39775827093308309504) ∧ (Valid f 39775791909473091584 ∧ Valid f 42535295865117307972697617837907247104)))) ∧ (((Valid f 2891310961308729344 ∧ (Valid f 42535295865117307935813136889742884864 ∧ Valid f 42535295865117307935804129691025014784)) ∧ ((Valid f 39199366341541756928 ∧ Valid f 42535295865117307972121192269975912448) ∧ (Valid f 42535295865117307972121157086140694528 ∧ Valid f 133499189745056880149688856635597007162669032647290798121690100488888732861311079715086287241216))) ∧ ((Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277540628050504318976 ∧ (Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277540610458586710016 ∧ Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277536124451145383936)) ∧ ((Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515259093883977063202816 ∧ Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277252397674621042688) ∧ (Valid f 13538065608009262174737637637845831328087941405369941622784 ∧ Valid f 13535012589548943411777626868377680321511200948524966477824))))
def RootsLRRLR (f : Nat → Bool) : Prop := RootsLRRLRL f ∧ RootsLRRLRR f
def RootsLRRL (f : Nat → Bool) : Prop := RootsLRRLL f ∧ RootsLRRLR f
def RootsLRRRLL (f : Nat → Bool) : Prop := (((Valid f 13535000617110218101687283808566991313810239304582565986304 ∧ (Valid f 14474011154664524441481373743013518878679669026996601214652901928114715623424 ∧ Valid f 983874109857313661822764716016648107673727537841264656384)) ∧ (Valid f 983862137418588351732421656205959099972765893898864164864 ∧ (Valid f 14474011154664524428930235263321889128724806874635569000815428517431013801984 ∧ Valid f 980809118958269588772410886737808093396025437053889019904))) ∧ ((Valid f 14474011154664524428927182244861570365764796105167417994238688060586038657024 ∧ (Valid f 13341918151399841415624475142956741364375239819129832603648 ∧ Valid f 13341906178961116105534132083146052356674278175187432112128)) ∧ ((Valid f 14474011154664524441288279304864416882526517301575662257516940798719581749248 ∧ Valid f 13338853160500797342574121313677901350097537718342456967168) ∧ (Valid f 14474011154664524441285226286404098119566506532107511250940200341874606604288 ∧ Valid f 14474011154664524428734075834273743059521301319935790029401765287248504291328)))) ∧ (((Valid f 14474011154664524428731022815813424296561290550467639022825024830403529146368 ∧ (Valid f 7161357648868348994820090052554199922990384117392164782080 ∧ Valid f 7237005577332262221134544211819999383316282661769004873411715429158239600640)) ∧ (Valid f 7237005577332262221134538225600636728271111131863660369561234607187039354880 ∧ (Valid f 7237005577332262221133011716370477346791105747129584866272864378764551782400 ∧ Valid f 7237005577332262214857442476524662471813674670949068759354127673422700871680))) ∧ ((Valid f 7237005577332262221036464497295926348714529884419115387704883814066984845312 ∧ (Valid f 3138550867693340381917894711603833208060401094268872032256 ∧ Valid f 46729349733596266496)) ∧ ((Valid f 46693461674065657856 ∧ Valid f 46693320938724786176) ∧ (Valid f 170141183460469231778380624652461408256 ∧ Valid f 46152888983440326656))))
def RootsLRRRLR (f : Nat → Bool) : Prop := (((Valid f 170141183460469231777840192697176948736 ∧ (Valid f 46117000923909718016 ∧ Valid f 170141183460469231777804304637646340096)) ∧ (Valid f 170141183460469231777804163902305468416 ∧ (Valid f 9835861588324646912 ∧ Valid f 170141183460469231741523165302061268992))) ∧ ((Valid f 9799973528794038272 ∧ (Valid f 170141183460469231741487277242530660352 ∧ Valid f 170141183460469231741487136507189788672)) ∧ ((Valid f 170141183460469231740946845287246200832 ∧ Valid f 170141183460469231740910816492374720512) ∧ (Valid f 533996758980227520598755426542388028650676130589163192486760401955554931445188113936995565174784 ∧ Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061053957588852433485824)))) ∧ (((Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061053957518484763049984 ∧ (Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061053939574454997745664 ∧ Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061053669358477355515904)) ∧ ((Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061035510844779797676032 ∧ Valid f 15901173732024462794326208753711608089228037131777056178176) ∧ (Valid f 15888961658183187742486165675839004062921075304397155598336 ∧ Valid f 15888913768428286502124793436596248032117228728627553632256))) ∧ ((Valid f 57896044618658097727674406272041489610094334310314687635487879222756152180736 ∧ (Valid f 15705062193279281079483164032580966960886826609735123337216 ∧ Valid f 15705014303524379839121791793338210930082980033965521371136)) ∧ ((Valid f 57896044618658097727490506807137582947091332667056650533453630528094119919616 ∧ Valid f 15692802229683104787281748715465606903776018206585620791296) ∧ (Valid f 57896044618658097727478294733296307895251289589184046507146668700714219339776 ∧ Valid f 57896044618658097727478246843541406654889917349941290476342822124944617373696))))
def RootsLRRRL (f : Nat → Bool) : Prop := RootsLRRRLL f ∧ RootsLRRRLR f
def RootsLRRRRL (f : Nat → Bool) : Prop := (((Valid f 3347018151736753325681453605640873704185314328446555389952 ∧ (Valid f 3346970261981852085320081366398117673381467752676953423872 ∧ Valid f 57896044618658097715132462765595055193289622240116557276752118246805551972352)) ∧ (Valid f 3334758188140577033480038288525513647074505925297052844032 ∧ (Valid f 57896044618658097715120250691753780141449579162243953250445156419425651392512 ∧ Valid f 57896044618658097715120202801998878901088206923001197219641309843656049426432))) ∧ ((Valid f 3150858723236670370477036645267476545040257230635020582912 ∧ (Valid f 57896044618658097714936303337094972238085205279743160117607061148994017165312 ∧ Valid f 57896044618658097714924091263253697186245162201870556091300099321614116585472)) ∧ ((Valid f 9519886245467103026968189311380941080399672224717303971840 ∧ Valid f 28948022309329048865412632497273704580952959748240160882084997471781603246080) ∧ (Valid f 28948022309329048865412608552396253960772273628618782866683074183896802263040 ∧ Valid f 28948022309329048865406502515475616434852252089682480853529593270206851973120)))) ∧ (((Valid f 28948022309329048865314552783023663103350751268053462302512468922875835842560 ∧ (Valid f 28948022309329048859135530762252399226449896054583415674161712782231551868928 ∧ Valid f 12554203470773361527671578846415332832241604377075488129024)) ∧ ((Valid f 48566818381563428864 ∧ Valid f 48423266143440994304) ∧ (Valid f 48422703202077507584 ∧ Valid f 680564733841876926975171918057023995904))) ∧ ((Valid f 46261538322303156224 ∧ (Valid f 46260975380939669504 ∧ Valid f 680564733841876926973010190235886157824)) ∧ ((Valid f 46117423142817234944 ∧ Valid f 680564733841876926972866637997763723264) ∧ (Valid f 680564733841876926972866075056400236544 ∧ Valid f 39344009294662074368))))
def RootsLRRRRR (f : Nat → Bool) : Prop := (((Valid f 39343446353298587648 ∧ (Valid f 680564733841876926966092661208245075968 ∧ Valid f 39199894115176153088)) ∧ (Valid f 680564733841876926965949108970122641408 ∧ (Valid f 680564733841876926965948546028759154688 ∧ Valid f 37038166294038315008))) ∧ ((Valid f 680564733841876926963787381148984803328 ∧ (Valid f 680564733841876926963786818207621316608 ∧ Valid f 680564733841876926963643265969498882048)) ∧ ((Valid f 16526431912697745448536414340788934236144482693627965865984 ∧ Valid f 16477583617332645241176242029298518130916635384108363546624) ∧ (Valid f 16477392058313040279730753072327494007701249081029955682304 ∧ Valid f 231584178474632390863619362072765852711608916567201252421183851057544349876224)))) ∧ (((Valid f 15741985757717018589164235456266369722779640605460234502144 ∧ (Valid f 15741794198697413627718746499295345599564254302381826637824 ∧ Valid f 231584178474632390862883764213150226059596909994169104013046856278896220831744)) ∧ ((Valid f 15692945903332313420358574187804929494336406992862224318464 ∧ Valid f 231584178474632390862834915917785125852236737682678687907819008969376618512384) ∧ (Valid f 231584178474632390862834724358765520890791248725707663784603622666298210648064 ∧ Valid f 13388072606947013302725814422563494816741257313786221559808))) ∧ ((Valid f 13387881047927408341280325465592470693525871010707813695488 ∧ (Valid f 231584178474632390860529851062380220773158488960466229107008472987222207889408 ∧ Valid f 13339032752562308133920153154102054588298023701188211376128)) ∧ ((Valid f 231584178474632390860481002767015120565798316648975813001780625677702605570048 ∧ Valid f 231584178474632390860480811207995515604352827692004788878565239374624197705728) ∧ (Valid f 12603434892946681481908146581069906180161028922540082331648 ∧ Valid f 231584178474632390859745404907399493913786310075943664593643630899054476525568))))
def RootsLRRRR (f : Nat → Bool) : Prop := RootsLRRRRL f ∧ RootsLRRRRR f
def RootsLRRR (f : Nat → Bool) : Prop := RootsLRRRL f ∧ RootsLRRRR f
def RootsLRR (f : Nat → Bool) : Prop := RootsLRRL f ∧ RootsLRRR f
def RootsLR (f : Nat → Bool) : Prop := RootsLRL f ∧ RootsLRR f
def RootsL (f : Nat → Bool) : Prop := RootsLL f ∧ RootsLR f
def RootsRLLLLL (f : Nat → Bool) : Prop := (((Valid f 231584178474632390859745213348379888952340821118972640470428244595976068661248 ∧ (Valid f 231584178474632390859696365053014788744980648807482224365200397286456466341888 ∧ Valid f 14540413474168359243488546908495015261214855982129086464000)) ∧ (Valid f 115792089237316195438111398481394765459427628655931894467956156970386283560960 ∧ (Valid f 633825300851984463696733667336 ∧ Valid f 633825302622871894772850622472))) ∧ ((Valid f 633825338040620516295189725192 ∧ (Valid f 633834971668245570371425665032 ∧ Valid f 215679573588289187772803351252310881252771319732125794486844408201216)) ∧ ((Valid f 215679574190890954369924704580546665880707295677951917155391721439232 ∧ Valid f 38846776983896060233515008) ∧ (Valid f 13218873219329986380392622916859946213672957102231476712293531648 ∧ Valid f 52865851249054391579917239894885737879076695190963210092162318336)))) ∧ (((Valid f 3450925833558461282958202579007259792294620439938401036593871355641856 ∧ (Valid f 4722366482869645213696 ∧ Valid f 1606938044258990275541962092341162602522202993782792835301376)) ∧ (Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520152488589753575461093632 ∧ (Valid f 4218212366179849473297650492395551831620782858679831192666112 ∧ Valid f 826769623771250496766339496509528158997673440301246913762557952))) ∧ ((Valid f 210628600682225020871524910272571717544296496308582679490710208512 ∧ (Valid f 211450549491863494397464623882804222215486603139902578025966862336 ∧ Valid f 13803493519547282323990513353122566368259795640753111914680565792505856)) ∧ ((Valid f 825966154749121001628742740035221098189705586603360582669172736 ∧ Valid f 13803703321378340777760888111693342430449180939575980196113142740156416) ∧ (Valid f 210627797213202891376387313516097410483488528454884793159616823296 ∧ Valid f 13803492696795003663387492275812199661448063642678426896895699442466816))))
def RootsRLLLLR (f : Nat → Bool) : Prop := (((Valid f 6901852074174415902271879331324904386691752877928971835293985465696256 ∧ (Valid f 842768298939893003949635271100876773868384493307348399230818451456 ∧ Valid f 55214813285513363111043552447470268009250805731476911980472832257687552)) ∧ (Valid f 51422017416287688817342786954917203280861611528501199376482304 ∧ (Valid f 649037107505748112881097849708544 ∧ Valid f 649037109885820820247399037411328))) ∧ ((Valid f 649047010988283464060339880992768 ∧ (Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520304301502923260079464513536 ∧ Valid f 220855883971472337274802897490479785861844270774222763167121122753773568)) ∧ ((Valid f 220855883148920925869732250197437939844711663608170105724554040183881728 ∧ Valid f 220859253142053452444174209789881072037003222925907647921891329030750208) ∧ (Valid f 110429627014642060065334607835349649560525648475393505540067389016637440 ∧ Valid f 1685465993039466378514040311038896216068867013303049507524029972480)))) ∧ (((Valid f 110429627008214307888298646734575597766069162011650675956976740269555712 ∧ (Valid f 205688069665150755269371147819668813123446446114004797505929216 ∧ Valid f 34996011596528190789960035633881941845650710894291398982812329702560546081213522565836401994591371264)) ∧ ((Valid f 883423533417632513117402526729465369611351325622787254218114695992180736 ∧ Valid f 883423532607735738810871427856316475071405373951596945351587107000287232) ∧ (Valid f 883423532595683703478929000789751759378846654432680422898216160735526912 ∧ Valid f 883437012568213809776696839159524288148012891703630591687565316123000832))) ∧ ((Valid f 6740610560483343501641238513723558757445500734877047451684584816640 ∧ (Valid f 441711766818489778079377349670471597607960010433533981434732959005409280 ∧ Valid f 441718506804754831228261268855357861992543129069009065829407536699146240)) ∧ ((Valid f 441718506798728813562290055322075504146263769309550804602722063566766080 ∧ Valid f 158459356787810677499315093504) ∧ (Valid f 2578412099646826286809088 ∧ Valid f 10384593719496951629255990298411008))))
def RootsRLLLL (f : Nat → Bool) : Prop := RootsRLLLLL f ∧ RootsRLLLLR f
def RootsRLLLRL (f : Nat → Bool) : Prop := (((Valid f 1083076241830559445715282450237943594099964817809602370993127424 ∧ (Valid f 1031654224414271756942541153680087637102325758553849723275444224 ∧ Valid f 3533694130434156831332003691931748334073242574728360750848617290659790848)) ∧ (Valid f 877388172165408690490512792815336027260194271150701611086512128 ∧ (Valid f 3533748050276069115195305337144579586379672645736495336192530127150645248 ∧ Valid f 3533694130382734813915716003159007037515386617730721691592864642942107648))) ∧ ((Valid f 2678979616266018251148886016 ∧ (Valid f 911609524755948147353852927136772179760435669561003244295129399296 ∧ Valid f 13164036458569648337239753460458804039900572551296307040379469824)) ∧ ((Valid f 166153500130770129983334153577299968 ∧ Valid f 166153499511800700636454374833389568) ∧ (Valid f 56539106089363344119877580446036708178405969690376308300951944643041296384 ∧ Valid f 56539106296696918342349541757562825180632133318201027370783007424966033408)))) ∧ (((Valid f 56539109456065668399065142695103655690745102885053889387256345054295359488 ∧ (Valid f 56539106086072535872490700735511212558552811325736151845059007765448491008 ∧ Valid f 28269554841572749088323554442780110891284017638733805567669920738658222080)) ∧ (Valid f 1805118599814990794431250226561220765258988473730086595302071992320 ∧ (Valid f 28269554841572648654695788256244701441829736286335719422345183098201702400 ∧ Valid f 28269553156576082391408567276448479875733590506676850651246514453778268160))) ∧ ((Valid f 28269554839927244531002348400981953631903157104015641194398714659405299712 ∧ (Valid f 52656145834278593348959013841835216159602290205185228161517879296 ∧ Valid f 664613998666170461005266201960513536)) ∧ ((Valid f 664613998056871847919493097908600832 ∧ Valid f 664614037661281698494744861282926592) ∧ (Valid f 664613998047202802545817499333558272 ∧ Valid f 226156424554913923358055046842743134620505939359433537079837362173998268416))))
def RootsRLLLRR (f : Nat → Bool) : Prop := (((Valid f 226156424347580349135583085531217017618279775731608818010006299392073531392 ∧ (Valid f 226156437824262673596260570780414622762980411540215557549025380217181437952 ∧ Valid f 226156424344290143489962802942044850234211245302944607380236031061793964032)) ∧ (Valid f 113078219045417607675659039550901452966452722083301728472131609601654128640 ∧ (Valid f 6899601010582327999504781915646199712564320401121798307855309209600 ∧ Valid f 113078219045417205941147974804759815168635596673709383890832659039828049920))) ∧ ((Valid f 113078212305430940887999090885574928904251013555073908806437984462134312960 ∧ (Valid f 113078218940105316007101852854410672975488249645464919041031993483725897728 ∧ Valid f 2658455992188811210183269997334233088)) ∧ ((Valid f 276447979506051133062585906593819567162304669832428982628236918784 ∧ Valid f 904625697429816719794129805105720433237032518322759689465622718783269371904) ∧ (Valid f 263283943047481484736764134675008442170909070662956304812510019584 ∧ Valid f 904625697390324610418420860094001172855656106203174028690416802062902755328)))) ∧ (((Valid f 223791833671772539725044874293632030051323409887750388092143403008 ∧ (Valid f 904625751297053908261130801090791593434458649437600986846493125363334381568 ∧ Valid f 54130521131514482480721835294872434573285750368043826711392575029248)) ∧ ((Valid f 904625697377160573959851211768179400936844981211778429520944124247175856128 ∧ Valid f 1237940039285380274899124224) ∧ (Valid f 421249166674228746791672110734681729275580381602196445017243910144 ∧ Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540679703324797553667104309248))) ∧ ((Valid f 17692465000317607365250228650856632629574376027292250690724244226048 ∧ (Valid f 3618502792878622773728880749438218227761504313557071442255013950419724402688 ∧ Valid f 4212491666742287467962393033513408008949668967044348294536686993408)) ∧ ((Valid f 3618502802988602773910370672438348885393865816171000600707728630833578246144 ∧ Valid f 14322471666923777390962523691145769511563598125497062974950540836864) ∧ (Valid f 845789342463099905713326086001068875754991385958043894125432930304 ∧ Valid f 842511188852811565551220483332692904045846091850726996741418123264))))
def RootsRLLLR (f : Nat → Bool) : Prop := RootsRLLLRL f ∧ RootsRLLLRR f
def RootsRLLL (f : Nat → Bool) : Prop := RootsRLLLL f ∧ RootsRLLLR f
def RootsRLLRLL (f : Nat → Bool) : Prop := (((Valid f 3618502789508629440335050775150513268050641195546293540459826234646021013504 ∧ (Valid f 1809251403602199152635827312203628096484563627715727608553647173719822434304 ∧ Valid f 12418237134808922711228678144)) ∧ (Valid f 42535295877535393952003296811552866304 ∧ (Valid f 14474011212796909428989940183336739763044826723235163166035307413368800804864 ∧ Valid f 58132385001043567057433438986052441504805553265192644789836651167744))) ∧ ((Valid f 14474011158890180131147230242339949342466024180000736207879231090068369178624 ∧ (Valid f 4225655703200857116436648565473638961571126307036568466536219541504 ∧ Valid f 14474011158877067516706076881691526931792520293164155031449963500532309950464)) ∧ ((Valid f 4212543088759703755788226154800135074734545130607300877000160313344 ∧ Valid f 14474011158877016094688660594185397293671928240736334925043697828618571874304) ∧ (Valid f 170141183502713935572300905596816719872 ∧ Valid f 68295021147059335573599840952860275358803469367256098648420668932096)))) ∧ (((Valid f 57896044686900462713010549484594835865653432475464303839284616096750078263296 ∧ (Valid f 68242365001225056980981632757683891601745864235913965602621479714816 ∧ Valid f 57896044633033225524543548488609764705456006344349462541903745690170013253632)) ∧ (Valid f 14375127812758055984996561597486465470631022938533095196041414705152 ∧ (Valid f 57896044632980775066778935046016075062761990797003137836186675332025776340992 ∧ Valid f 14322677354993442542402871954792449923284698232816024837897177792512))) ∧ ((Valid f 57896044632980569378709269895991556510279622587291857410561612644370824036352 ∧ (Valid f 53919893334301279589334030174039261347432745170109673637394308399104 ∧ Valid f 680564734039947333212410058855986233344)) ∧ ((Valid f 680564734010236772269560932258407251968 ∧ Valid f 680564734000952221974920580196663820288) ∧ (Valid f 680564734000335669806917119317563670528 ∧ Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721038744803130322767222182772736))))
def RootsRLLRLR (f : Nat → Bool) : Prop := (((Valid f 231584178542032257515018569506966356698750851851781358800699165257897149988864 ∧ (Valid f 231584178531922277514837079583966226041118490349167429642246450577483296145408 ∧ Valid f 231584178528762908764780363983028685210608377379600576780229977239853966819328)) ∧ (Valid f 231584178528553106933721910212653926639832315190215277957361695807277019168768 ∧ (Valid f 115792089299766795759164727022063837011982190368371601295949615376685376471040 ∧ Valid f 62450600335593742014837430796043108620934722089208314388428179374080))) ∧ ((Valid f 115792089299661483467496169836827420621629422854256391033265349285086998036480 ∧ (Valid f 115792089298081799092467812036358650206374366369472964602257112616272333373440 ∧ Valid f 115792089293026809092377067074858584877558185618166000023030755276065406451712)) ∧ ((Valid f 316912650057057350374175801344 ∧ Valid f 107839786668602559178668060348078522694548577690162289924414440996864) ∧ (Valid f 13310331302396408715715383656448 ∧ Valid f 165428403329783936895319768301568)))) ∧ (((Valid f 41541543994779191601747712391774208 ∧ (Valid f 3169126500718147456331434426368 ∧ Valid f 3169126500570573503776117751808)) ∧ ((Valid f 173034306931153313304299987533824 ∧ Valid f 41549149898380560978156692611006464) ∧ (Valid f 10775030102087523865311653658624 ∧ Valid f 41701267970407948506336296995651584))) ∧ ((Valid f 162893102129475052044916038303744 ∧ (Valid f 41539008693578882716897308661776384 ∧ Valid f 36695977855841144185773134324833391052745039826692497979801421430190766038273046079975543094264329192603648)) ∧ ((Valid f 4529271040081307485504058534619297953171040262986816176825406521868288 ∧ Valid f 56292368641010535891264727501696988846554357554264715340544338200363008) ∧ (Valid f 14135854916093760662258166686546828911846816660781853287872093754750926848 ∧ Valid f 1078397866736242405669774049591471542331147108230441742799856686071808))))
def RootsRLLRL (f : Nat → Bool) : Prop := RootsRLLRLL f ∧ RootsRLLRLR f
def RootsRLLRRL (f : Nat → Bool) : Prop := (((Valid f 58880523521056997311552760950050873391223523418828610298730284784287744 ∧ (Valid f 14138443070973807123678454719995182796391485826646417182830279701334851584 ∧ Valid f 3666552746782703825957807497945356087000312972794336700985803269996544)) ∧ (Valid f 14190206168574736352084215388962260487284869143937695081993998633013346304 ∧ (Valid f 55429650347711932231718476465023046980383630264072235864704734948491264 ∧ Valid f 14134992197800462058598620435510154969980645933491660808396254151499055104))) ∧ ((Valid f 7097367719807433938191807116478044559388385737505336223639268499635830784 ∧ (Valid f 862718293348820473429344482784628181558923922721754778198308934385664 ∧ Valid f 692771053024727367917948301737984)) ∧ ((Valid f 166805705706931908140045936334209024 ∧ Valid f 652206233818014322880412504817664) ∧ (Valid f 652206233817424027070191238119424 ∧ Valid f 166156668599615054686479761732009984)))) ∧ (((Valid f 235737773657565194364568379920899650610283190830694765774769968019144704 ∧ (Valid f 56553987963468565699832176216101427342611332403741049055900967634221400064 ∧ Valid f 14881890560267153166702960380429425025230221635889317066198182698942464)) ∧ (Valid f 56761040353872282613455218891969738106184865672906160652555843360935378944 ∧ (Valid f 221934280963984066789745636248740188598763490801000913721073909412921344 ∧ Valid f 56540184470775185439512839078161316036967972831122023558164865434878214144))) ∧ ((Valid f 56540184470774984572257353472429267880599812703711355203847271575615176704 ∧ (Valid f 1078397866886892847365822440318119381870649016863819330095983355756544 ∧ Valid f 3450873173395281893717377931138512726235695690887019112793235737542656)) ∧ ((Valid f 667220921351827290216081500282028032 ∧ Valid f 2606923459369353764178519897669632) ∧ (Valid f 664624772922559876401816801873231872 ∧ Valid f 900893577829505779378592976147847978590258818023615770028558240087801856))))
def RootsRLLRRR (f : Nat → Bool) : Prop := (((Valid f 17470045440313614587131297985967076250046941244393975194271098806992896 ∧ (Valid f 227043514376769118838465803559516863953603295400158501636483826957095534592 ∧ Valid f 887090085136728120825852959561064908731527181380536098415124588057853952)) ∧ (Valid f 887090085135924651803910536632872283258886671737862681144749151005704192 ∧ (Valid f 226160090844380730142696284304283175676735724033021953258919915252866875392 ∧ Valid f 226160090844379926673674341881354983051263083523379279841649539815814725632))) ∧ ((Valid f 3666552747535956034391281399184006391315304601314303580837446777044992 ∧ (Valid f 113530276531531780755919174840199604848404367364196698032007645897278095360 ∧ Valid f 2668881150106118149138488747012128768)) ∧ ((Valid f 17254365870190285557853159045089910109930384269821109281535733692104704 ∧ Valid f 14666210990143824137565125596736025565261218405257214323349787108179968) ∧ (Valid f 908173194788786340409478302874135755110416307537217529653603478098524766208 ∧ Valid f 3547497622253563662830730782599788429038672623534973832247166874165444608)))) ∧ (((Valid f 904639500659229571750312456161488231501055460030100642474266329533401530368 ∧ (Valid f 55213970774324510299478046898216203619771131054192305804691771800682496 ∧ Valid f 3408078638713594745923886567653376)) ∧ ((Valid f 811930209483959863521595564752896 ∧ Valid f 811930209446180931667434496065536) ∧ (Valid f 2759041531396741292366370619523072 ∧ Valid f 162893102167106409964079616622592))) ∧ ((Valid f 1159709065834151921407396320983236433057175404480005265847152898480275456 ∧ (Valid f 276285533444959756618740725965030864319914602579598734410605147681980416 ∧ Valid f 3619441641848867960866802765654887492033265760718638179129131452370603999232)) ∧ ((Valid f 938853182749709384563556055594707315317469218190730520032214466001108992 ∧ Valid f 938853182736853880212477288743625307755221063907955843706207473166712832) ∧ (Valid f 3618558218316478768702014110059869286464528499916737772597694904619805704192 ∧ Valid f 55429650360517219774900460576501746580208416290323988595666715202813952))))
def RootsRLLRR (f : Nat → Bool) : Prop := RootsRLLRRL f ∧ RootsRLLRRR f
def RootsRLLR (f : Nat → Bool) : Prop := RootsRLLRL f ∧ RootsRLLRR f
def RootsRLL (f : Nat → Bool) : Prop := RootsRLLL f ∧ RootsRLLR f
def RootsRLRLLL (f : Nat → Bool) : Prop := (((Valid f 220855883097298041197912187592864814479084524216769223218767087202729984 ∧ (Valid f 11195890101215722074054067081969664 ∧ Valid f 42546329495941845557359905062317457408)) ∧ (Valid f 11033630824537624438114317718519808 ∧ (Valid f 42535944902224775902102879254031106048 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107306759232704456610423899261239296))) ∧ ((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344401839658826674126048013236849099145216 ∧ (Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107305491582179786244748316881453056 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423102114462374245186845619317255438336)) ∧ ((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107225629594365407792454024579514368 ∧ Valid f 14477765704677229916664153920963884526291836403689211905714007463537617666048) ∧ (Valid f 7239021318624697444018062370271429195969058002218360121237266679911048806400 ∧ Valid f 7239021318624671733009360212737727031953933505909794571884614665925380014080)))) ∧ (((Valid f 2015741292435230044881793539141462518036922908899674666416190116174233600 ∧ (Valid f 7239020887265550769607831641909894311033320186317124166483355492952980848640 ∧ Valid f 7237254471559919059688485059081392784831583480614559308174393584409452216320)) ∧ (Valid f 7238993711639310281762918617558686595245601160075546245586294540513849638912 ∧ (Valid f 883423532389192164791648750371459257916338096867076892875068348810919936 ∧ Valid f 13143001423770745344525133420691456))) ∧ ((Valid f 12990883351743357816345529036046336 ∧ (Valid f 170154164202616173263668437271294509056 ∧ Valid f 170154164202615568800758770694195511296)) ∧ ((Valid f 170143941868175328358865101279547359232 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413406757439969523511016741041864704) ∧ (Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413325627801857148284224609330397184 ∧ Valid f 57900461736320249360679115898851080594072380711375593909107300216942714945536))))
def RootsRLRLLR (f : Nat → Bool) : Prop := (((Valid f 57900461736320043672609498638581463281951384740907069514286084105057364606976 ∧ (Valid f 57896931493063660299232225760957908583432455998667804361563118473916891267072 ∧ Valid f 28950701912348293136318050371513140704023320143875147583436039950749631774720)) ∧ (Valid f 28950701912348190292283241741378332047962822158640885386025431894806956605440 ∧ (Valid f 2679603019244280425328064583989770219235826637305797152637991570133483520 ∧ Valid f 28950674305362905974062924577732517625434922188611558125470813343451520696320))) ∧ ((Valid f 28948935065283514751988491019255223815020904509150571188058912387347123273728 ∧ (Valid f 3533694129556768659166595001485837031665352387468307571500273395243679744 ∧ Valid f 680578363621130580849274107416400625664)) ∧ ((Valid f 13629779253653922525455502817624064 ∧ Valid f 680577714584023263995821104054312894464) ∧ (Valid f 680575767472701313435460405118189436928 ∧ Valid f 601226901190101306339707032778070279008174732520529886901066488712245510769633831397987922989529909076087013376)))) ∧ (((Valid f 231588816448177434106007126173315265867644016476510426578680237232104652406784 ∧ (Valid f 4637973545043258865347717882058397211341938607692288413021558668666077184 ∧ Valid f 4430921154639541951724675206190086447768405338527176816366682941952098304)) ∧ ((Valid f 231588595592295159560244588864148750487420816716275808494243288821261165133824 ∧ Valid f 231588595592294336807966119823070281238936832834401710914958424373719763779584) ∧ (Valid f 4417117662768713102810408715543016988142178373074203976073147825178804224 ∧ Valid f 3768353505347647828130938643411492004333098877198819707071080616467365888))) ∧ ((Valid f 231587933024645867666120995127585971892977381409814480137133993218935680401408 ∧ (Valid f 231587933024645044913842526086507502644493397527940382557849128771394279047168 ∧ Valid f 3754550013476818979216672152764422544706871911745846866777545499694071808)) ∧ ((Valid f 115796181972900253604036264120424776871658927510887306762651203779743679774720 ∧ Valid f 115796181972899842227897029599885542247416935569950257973008771555972979097600) ∧ (Valid f 4092735584058180465374892708173136442590241935939617517595943025686609920 ∧ Valid f 115796175071153906813472572466640218712687122456467531486588624788414592450560))))
def RootsRLRLL (f : Nat → Bool) : Prop := RootsRLRLLL f ∧ RootsRLRLLR f
def RootsRLRLRL (f : Nat → Bool) : Prop := (((Valid f 115796071544958704955015760945302284557305335689832948930790297350551235461120 ∧ (Valid f 115795740261134059007953964077020895260083618036602284752235649549388493094912 ∧ Valid f 14134776518227074636666380005943348126661409549873230286001093580974718976)) ∧ (Valid f 872306506059151155707824131660578816 ∧ (Valid f 207692508166693219258172401334091776 ∧ Valid f 706153006586036671597100048939220992))) ∧ ((Valid f 296830522562341904575112337460931006816062683772259365289009690646042116096 ∧ (Valid f 70674098270708710389216505136270381219323918485755293241253466441678585856 ∧ Valid f 3858794205155564713015040098958654734724270219873507184862167792451963584512)) ∧ ((Valid f 240291416492724615143089229521467552674697900082205030360385451931375501312 ∧ Valid f 240291416489433606029213065207590558738762372585814713220927661765770084352) ∧ (Valid f 3632637780863931518829144266633994109127531454587003112814411568247600054272 ∧ Valid f 14134992201091420957193397196806927077959134795700958312629227727011971072)))) ∧ (((Valid f 56539106072908298546665520023773392506645638199492921144004374323898875904 ∧ (Valid f 45359907891461454619301218925473169408 ∧ Valid f 45359905356198939789070084065657356288)) ∧ (Valid f 45359905356160254162851423131321499648 ∧ (Valid f 2824612026344146686388400195756883968 ∧ Valid f 42701451899930308499721272938503077888))) ∧ ((Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892219984310231864059347661074921947136 ∧ (Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892219984310212521246238330607754018816 ∧ Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166870952336377673210092891251710063804416)) ∧ ((Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166890890756314446948186448357614268973056 ∧ Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892199215122797724748838042689232437248) ∧ (Valid f 14544685037255659801132770017197437000008564133134395881624299727285213200384 ∧ Valid f 15435176820622258852060160395834618938897080879494028739448671169807854338048))))
def RootsRLRLRR (f : Nat → Bool) : Prop := (((Valid f 15435175957917129539698256614827375907729358127145269105075420413399115235328 ∧ (Valid f 7752925351613279130851030972100787716495319519704457692349302028383174000640 ∧ Valid f 7752925351606697112623278643473033728623448464711677058070386448051963166720)) ∧ (Valid f 7752924920254132456442326752969412213039587088537297240883761069847593615360 ∧ (Valid f 515919774281016916879376904598659364524303825129072749066821767010787000320 ∧ Valid f 7300612503030012742479239307451466465301841989131449548253789579974446940160))) ∧ ((Valid f 7745857963354165593534230277638681931290367931144105525700434342700187123712 ∧ (Valid f 226156424291633194186662080095093570026582552797971684576017497295595503616 ∧ Valid f 173464253450086263918857493900947357696)) ∧ ((Valid f 173464253449931521413982850163603931136 ∧ Valid f 3323080130667091508130758421345468416) ∧ (Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667564829945691270290687136857162896113664 ∧ Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667564829945691192919434699535294224400384)))) ∧ (((Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667479759353961035674821311219703463542784 ∧ (Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667563500717695485374814251064501125251072 ∧ Valid f 59026826740116263682731062869146348887631448803037880626395569885761310294016)) ∧ ((Valid f 58136335819467957980621080928771917955654396919012568671502280360309829926912 ∧ Valid f 29633560695925976746329151837823674423635840639254847982062355276524452577280) ∧ (Valid f 29633560695899648673418142523312658472148356419283725444946692955199609241600 ∧ Valid f 29633558970489390048694334961298172409812910914586206176200191442382131036160))) ∧ ((Valid f 685538386596927890442535567815161015751777860953308208932434231034904576000 ∧ (Valid f 29626493307666863209016948629984166305005964091775946742964343808208016506880 ∧ Valid f 29181247847342710357961957659796950839017438149763290765517699045482276323328)) ∧ ((Valid f 904625697166532776746648320380374280106330211191886738304069989182382014464 ∧ Valid f 684053957330812331093121708396772327424) ∧ (Valid f 3489264053754611469713341427738476544 ∧ Valid f 3489223489554374186015183670685466624))))
def RootsRLRLR (f : Nat → Bool) : Prop := RootsRLRLRL f ∧ RootsRLRLRR f
def RootsRLRL (f : Nat → Bool) : Prop := RootsRLRLL f ∧ RootsRLRLR f
def RootsRLRRLL (f : Nat → Bool) : Prop := (((Valid f 3489223488935404166516608721311760384 ∧ (Valid f 683887803831339216609152847702313140224 ∧ Valid f 3323110554281496985744480733279289344)) ∧ (Valid f 683389343332919873156813920054708011008 ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335177780887728225158152175533162496 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254002870781941499257004258004501004288))) ∧ ((Valid f 232771499702163465116621945937875056949176038509981544018772887383094899769344 ∧ (Valid f 1187321227531074269529015777806949686103536283569225833733519019178515759104 ∧ Valid f 232714960596301181401412394791247119612036899889919314402914094207162157891584)) ∧ ((Valid f 232714960596090556818124320275158992000137026130150334105988795636563411206144 ∧ Valid f 1130795924950859552109925127294900847647961701087150367846737945785599524864) ∧ (Valid f 1130782121668790554319464631179012348964397663506996217874725843245773881344 ∧ Valid f 232545357081364525503562858727291687933201025473399409132906432114377892036608)))) ∧ (((Valid f 232545343278082456505772398231175799434517461435819254982934420011838066393088 ∧ (Valid f 232545343277871831922484323715087671822617587676050274686009121441239319707648 ∧ Valid f 961164803450065658679468071107692171444959209406936797895051647921682382848)) ∧ (Valid f 116838069601516658028916641750581495919348978016018797728452679152856895324160 ∧ (Valid f 116838069601411345737272604492537432113399041136134307579990029867557521981440 ∧ Valid f 116838062699770311238377374244479487864057259117344230505004023816287609159680))) ∧ ((Valid f 1045980364200462605370176670547442287812726902812638635932994970898703319040 ∧ (Valid f 116809800048480203879667828919223463444829471826103192772060633279591151042560 ∧ Valid f 116724991389370841431847830639187803356069752599053163062070796181929105293312)) ∧ ((Valid f 75988558562831251580066916405534783750177790895377780914098432395227479146496 ∧ Valid f 18092513944173153868477583330421663597412666982032738469872838998910415405056) ∧ (Valid f 61514547408166727152316702708679629042388911231647949984669433001877839020032 ∧ Valid f 3632637566026856515167876584341618463880538770002672916605613847531615158272))))
def RootsRLRRLR (f : Nat → Bool) : Prop := (((Valid f 3618558003479403765041509682382573331957538507699445328033082298115064594432 ∧ (Valid f 14474011154664524427946373126085988481701283379070187812865119826918112231424 ∧ Valid f 723266832243574666197237582987083644928)) ∧ (Valid f 723266183206467349346089859684256186368 ∧ (Valid f 723100678744101551715430450113762295808 ∧ Valid f 42702098401697739272794211132760915968))) ∧ ((Valid f 249676913273846143680116134337170894173427882870774575662450180717837847363584 ∧ (Valid f 246114949591252920871676206575673170445519675334673327842877022616031925895168 ∧ Valid f 246114728735369823574419646380408912676184670577087176692520051845814768631808)) ∧ ((Valid f 246058410488550005906523371029982773938890649684177951089034702777728513343488 ∧ Valid f 246058410485180012573914178772572732148492669527874266338229925648148566376448) ∧ (Valid f 246058189632666908609266810834718516169555644926591799938677732007511356080128 ∧ Valid f 14530771116620530025318874275220689834459179681293158065974649030763670929408)))) ∧ (((Valid f 14530550264107426060671506337366473855522155080010691666422455390126460633088 ∧ (Valid f 14474232013917615060166038729530293327830154030797781312132329192460258377728 ∧ Valid f 132103731767291788203696905350101995571536292058290312138027532273913178357760)) ∧ ((Valid f 132103621341035236221373221381174887582067779757649078938251435453594573209600 ∧ Valid f 132075462215940330721120487577256797318221779233042623761106372354761472081920) ∧ (Valid f 16311642531660589446822835328580776161205034309752069624978734046069024358400 ∧ Valid f 57896044618658097711785492504343953926805133516280751251460479307672448925696))) ∧ ((Valid f 851373127448667884008702687357725310976 ∧ (Valid f 851370531300238616604111794146415476736 ∧ Valid f 850708513450775426081474155864439914496)) ∧ ((Valid f 170808393606790957091176844531043663872 ∧ Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874818394614025132754255672244086666952704) ∧ (Valid f 289707262941114510945278916250565234662458793344849927134762586416648925741056 ∧ Valid f 289706379531062095086689444499148370746710694939720061536553811854100084555776))))
def RootsRLRRL (f : Nat → Bool) : Prop := RootsRLRRLL f ∧ RootsRLRRLR f
def RootsRLRRRL (f : Nat → Bool) : Prop := (((Valid f 289706379517582121756252675469508203585118774314505322533334703335780296687616 ∧ (Valid f 289481106516822877754230805038163481474350770117653681116174198545115487666176 ∧ Valid f 289480223106770461895641333286746617558602671712523815517965423982566646480896)) ∧ (Valid f 58123084466482120101275497100882759337836718725172632263898596123054683717632 ∧ (Valid f 58122201056429704242686025349465895422088620320042766665689821560505842532352 ∧ Valid f 175610905180959356548813160966882096626509144017645024495997357080702290493440))) ∧ ((Valid f 175610905174219369883594776452062013045713183705037654994387802821542396559360 ∧ (Valid f 175610463469193161954300040576353581087839134502472722195283415540267975966720 ∧ Valid f 175497826968813539953289105360681220032455132404046901486703163144935571456000)) ∧ ((Valid f 173801653786626290996889139759968018257260747863046307286906421191694656471040 ∧ Valid f 59818815943643161126811451392040858964198106707806377060565361933905169481728) ∧ (Valid f 895899669159033298337165958628952244224 ∧ Valid f 893251597761180536246615405501049995264)))) ∧ (((Valid f 893241213325919791619887019695479455744 ∧ (Valid f 893241213167463466628251832655810658304 ∧ Valid f 853374757887633060059501193692639657984)) ∧ (Valid f 853364373452372315432772807887069118464 ∧ (Valid f 853364373293915990441137620847400321024 ∧ Valid f 850716302054519553342222254759166869504))) ∧ ((Valid f 850705917460802483723858681913927532544 ∧ (Valid f 725768870292281136260735715905726578688 ∧ Valid f 725758485698564066642372143060487241728)) ∧ ((Valid f 723110414300711304551821589932584992768 ∧ Valid f 723100029865450559925093204127014453248) ∧ (Valid f 683233574585620153356342565163843452928 ∧ Valid f 683233574427163828364707378124174655488))))
def RootsRLRRRR (f : Nat → Bool) : Prop := (((Valid f 683223189991903083737978992318604115968 ∧ (Valid f 680575118594050321647428439190701867008 ∧ Valid f 39402006196394479212279040100143613805079739270465446667948293404245721771497998848808063568532393673667944273412096)) ∧ (Valid f 39402006196394479212279040100143613805079739270465446667948293404245721771497998843615845938160080309475041488142336 ∧ (Valid f 304858859945121545763620483968186132394937381502506797510134420395833786630144 ∧ Valid f 303957767942084569755533002242807243951865364715100231841492401233174550544384))) ∧ ((Valid f 303954234301874906321175115237139788288872971094580769448657302982979185803264 ∧ (Valid f 303954234247955012999428039118579119642505288593721813435780868909700034330624 ∧ Valid f 290388382484586578104333277437101629750310288387095478243118465607247230664704)) ∧ ((Valid f 290384848790457021348228314312873505440950212265717059837406933283772714450944 ∧ Valid f 289483756841339938661887908706055285644245877979169450181641348194392629837824) ∧ (Valid f 289483756787420045340140832587494616997878195478310494168764914121113478365184 ∧ Valid f 289480223147210381905782945581827161334885801857791031775929815870918113624064)))) ∧ (((Valid f 246966349020593004820494158058843664305334044137480266728321871604279807049728 ∧ (Valid f 246962815326463448064389194934615539995973968016101848322610339280805290835968 ∧ Valid f 246061723323426472056301713209236651552901951228695282653968320118146054750208)) ∧ ((Valid f 232492337865928480405101988403531037351346874900690529055594384492218734870528 ∧ Valid f 268223286056941746695987912025668397733090292323998504829585271256495350087680) ∧ (Valid f 268221519236836914978808968522834669901594095513738773633167722131397667717120 ∧ Valid f 267770973235318426974765227660145225680058087120035490798846712550068049674240))) ∧ ((Valid f 260986280506569431149165365257292418579280548956033113999659744737104389734400 ∧ (Valid f 239275263774572644507245805568163435856792426831225508242261447735620677926912 ∧ Valid f 157608024785577916849116160400574455221245293795760316235181741497052390348815002322982189531855323235289816998346752)) ∧ ((Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640 ∧ Valid f 2521728396569246669585858566409191283526029650023687116312079345751795696638647639007838164824950261683687496416755712) ∧ (Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ Valid f 40347654345107946713373737062547060536402579349670515917542441013827688597275969825965533769514469276858050367111299072))))
def RootsRLRRR (f : Nat → Bool) : Prop := RootsRLRRRL f ∧ RootsRLRRRR f
def RootsRLRR (f : Nat → Bool) : Prop := RootsRLRRL f ∧ RootsRLRRR f
def RootsRLR (f : Nat → Bool) : Prop := RootsRLRL f ∧ RootsRLRR f
def RootsRL (f : Nat → Bool) : Prop := RootsRLL f ∧ RootsRLR f
def RootsRRLLLL (f : Nat → Bool) : Prop := (((Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840 ∧ (Valid f 645562469521727147413979793000752968582427374544019776737228227703041975007473124817288663444546773519647856298223992832 ∧ Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440)) ∧ (Valid f 10328999512347634358623676688012047497318824097653607949852200814730470557570627604678458738245063641404284751196027092992 ∧ (Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040 ∧ Valid f 1652639921975621497379788270081927599571011707410703048211621988186014478090778364562973026099288212118978030062558395760640))) ∧ ((Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ (Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240)) ∧ ((Valid f 630432099142311667396464641602297821829844623359541419597066203659102889477943084163555760689395178445730405855264768 ∧ Valid f 2521728396569246669585858566409191284473672108341882859658584287062897534509809193511440540923871129204448549389991936) ∧ (Valid f 161390617380431786853494948250188242146555180846858563824826103292981647717186562378733762080619850992936772606307074048 ∧ Valid f 10328999512347634358623676688012047497319771740111926145595547319671781659408498766232962340621162562271805512249000329216)))) ∧ (((Valid f 157608024785577916849116160400574459014594137210238878311367210381668251621939699969367067464485775334523944002650112 ∧ (Valid f 10086913586276986678343434265636765137894688433367531438634337148251590138039236774045762163695484516817794197559967744 ∧ Valid f 161390617380431786853494948250188242149400887231954846643555783820555161740588525521876544582453560577515245680338141184)) ∧ (Valid f 10328999512347634358623676688012047497322617446497022428414277000199355173431900729376105123122996271856383985323031396352 ∧ (Valid f 173291855882550928723650886508942731464777317226165636668668482154972127884910342898142203811603563640866735136172912967476576256 ∧ Valid f 630432099142311667396464641602298063714887356543581011619911047407794878644810251300068416554709867615941698495971328))) ∧ ((Valid f 2521728396569246669585858566409191526358714841525922451681429130811589523676676360647953196789185818374659842030698496 ∧ (Valid f 40347654345107946713373737062547060779235264541172751252911790798887482424313998547605648801478704833549022712725241856 ∧ Valid f 2582249878086908589655919172003011874572539404357439646695592094893587485347142049511162793436614382653266207623398555648)) ∧ ((Valid f 10328999512347634358623676688012047497561656782845110185187570164515530351397665633400098853277027876960975723541641035776 ∧ Valid f 157608024785577916849116160400575426554765069946397246402746585376436208289408368515417690925744532015369114565476352) ∧ (Valid f 10086913586276986678343434265636766105434859366103689806725716523246358094706705442591812787156743273498639368122793984 ∧ Valid f 40347654345107946713373737062547061507736099125821152847710005857707072415216563192157969270908358485638129664678428672))))
def RootsRRLLLR (f : Nat → Bool) : Prop := (((Valid f 2582249878086908589655919172003011875301040238942088048290390309952407075338044614155715113906044036305355314575351742464 ∧ (Valid f 10328999512347634358623676688012047498290157617429758586782368379574349941388568198044651173746457530613064830493594222592 ∧ Valid f 173291855882550928723650886508942731464777321096326320399613115627337645384889414724812078485787766134711770162896293649727881216)) ∧ (Valid f 630432099142311667396464641603292467354095401611757911183466336148132460645550065217509188031944969246931114595975168 ∧ (Valid f 10086913586276986678343434265637759780573232826523465111491056753167105685804880611956933089204324723040521832269611008 ∧ Valid f 630432099142311667396464641618212164446389000876419378627870961351146145169470496740723107338739754157307115861966848))) ∧ ((Valid f 2521728396569246669585858566425105627090216485858760818689389044754940790201336606088607887573215704916025259396694016 ∧ (Valid f 40347654345107946713373737062562974879966766185505589619919750712830833690838658793046303492262734720090388130091237376 ∧ Valid f 645562469521727147413979793000768882925991561379854850439605537402045120101035813784369433167295038962880194061203931136)) ∧ ((Valid f 165263992197562149737978827008192775871444735854242853793394139516868331023674661971424260704776081793001707407323856633856 ∧ Valid f 157608024785577916849116160464231829480771647277750714434586241149841274388049350278036454061864078180830784029458432) ∧ (Valid f 10086913586276986678343434265700422508360865943435043274757556179019763160805346424354431550292862819664101037586776064 ∧ Valid f 40347654345107946713373737062610717910662105703152506315741845513480477481315204173920588034044478031803591334142410752)))) ∧ (((Valid f 645562469521727147413979793000816625956686900897501767135427632202694763891512359165243717709076782274593397265255104512 ∧ (Valid f 157608024785577916849116161419092443387562000216084630876482254142717083918956967763727289696730312444894865052925952 ∧ Valid f 2521728396569246669585858567427709271692346356444011430953379858397460390208789604448583264989825250893292544471334912)) ∧ ((Valid f 161390617380431786853494948251206760133773855094960692396120898864316210572885542789670904804685805114625616601388417024 ∧ Valid f 645562469521727147413979793001771486570593691250440101051869528215687639701043266782729408544711648508857461346278572032) ∧ (Valid f 165263992197562149737978827008193778475089337984113439044006403507681973543274669424422620680153498402547684674608931274752 ∧ Valid f 630432099142311667396464706787449063584830588917709175787273848114920145653915390139122639418360242679680645713625088))) ∧ ((Valid f 10086913586276986678343434330821916376803968013829416376094864265133893370813245936878546540590739996473271363387260928 ∧ (Valid f 161390617380431786853494948315373393388310166812416731581016310937437464973362534684709328959348816057170722846165434368 ∧ Valid f 645562469521727147413979793065938119825130002967896140236764940288808894101520258677767832699374659451402567591055589376)) ∧ ((Valid f 157608024785577916849116421141179426034537999442909903072197788204937276325828923871634582380346032270324903436091392 ∧ Valid f 2521728396569246669585858827149796254339322355670836703149095392459680582615661560556490557673440970718722582854500352) ∧ (Valid f 40347654345107946713373737323287665507215872055317665504379457060535573483252983747514186162362959985893085453549043712 ∧ Valid f 2582249878086908589655919172263752479300520011871584560947059761155235576406081034711071330797498637805610270364222357504))))
def RootsRRLLL (f : Nat → Bool) : Prop := RootsRRLLLL f ∧ RootsRRLLLR f
def RootsRRLLRL (f : Nat → Bool) : Prop := (((Valid f 630432099142311667396481329001015952991294539434526596313068028097012459693720581045189371169766311507203102236213248 ∧ (Valid f 10086913586276986678343450953035483266210431964346233796620658445115985684853051127784613272342146065300793819909849088 ∧ Valid f 40347654345107946713373753749945778668511671724063696837604947779576700005362908877350769756093761277440284116465483776)) ∧ (Valid f 165263992197562149737978827024880158675233280759781411900611824713935076889989186221508565171039912819559057303310230880256 ∧ (Valid f 630432099142311667396731639981787934641575206040718340701498032533226129940198749983606037543881230321658918105776128 ∧ Valid f 2521728396569246669586125564788681397285402691023059780763016115937020774972064859331490817778357181080377061640503296))) ∧ ((Valid f 161390617380431786853495215248567732259366911429539740745930535121855770957648818044553812357474337044812701118557585408 ∧ (Valid f 2582249878086908589655919439001391364443466092206936784024673681878712916598437438009846331057603554015971924843008360448 ∧ Valid f 157608024785577916850184153918534910261516467934946562729094525878161213470962363249568174882429982838237993004695552)) ∧ ((Valid f 10086913586276986678344502259154725589141610764092239123052064463748083099888259437325963271113428724321508246562013184 ∧ Valid f 161390617380431786853496016243706202600647809562679554327973511136051654702437548185156745689871504785018959729340186624) ∧ (Valid f 2582249878086908589655920239996529834784746990340076597606716657892908800343226168150449264390000721756178183453790961664 ∧ Valid f 10576895500643977583230646022149699028760437113679613067365063400975208106387199746088330572011944157249421004156962244395008)))) ∧ (((Valid f 169230328010303641331690319950014748587577561025107105695680774266832598003101922744133741077543612520671311890162568237416448 ∧ (Valid f 676921312041214565326761276519182907175792357541675082106291049037576245672589036337879054695244951283621362725380507415085056 ∧ Valid f 42307582002575910332922597212103144813113294689731814975188445722917417784823417538976960747765771825253223357706911115902976)) ∧ (Valid f 2644223875160994395807731224154277215695198651928392641022286482519411747743211007960161960254835519419908000521758170939392 ∧ (Valid f 2644223875160994396094348559129843098264971343769885744738165804743658305412443988224122201269921740399117167238859144036352 ∧ Valid f 42307582002575910333209267041096105487969252321626758901817093521208005779591124737735474827652838831254589888740260642291712))) ∧ ((Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040 ∧ (Valid f 10576895500643977601578633856444908730141042089845195034926900637736741649681692248298410375743323022121607817281379225305088 ∧ Valid f 2707685248164858261325393090630150751230032148584112569716293985357312369893831983215070388969781685200293752879376681106669568)) ∧ ((Valid f 1732918558825509287236508865089427314647773172109885359481549737884138317378516014399984003815087236310869506850877232393108848640 ∧ Valid f 157608024858969872560798448772120723869985739187351866325178169576585729946370374480488578877780256262750533930975232) ∧ (Valid f 2521728396642638625297540854780737552174770095415278666402075773831329036236203011165344554170875194711148213349384192 ∧ Valid f 40347654345181338669085419350918606805051319795062107467632437441907221936873525198123040158860394209885511084043927552))))
def RootsRRLLRR (f : Nat → Bool) : Prop := (((Valid f 645562469521800539369691475289124514851076114989411368287318224131121508347070680189446169833892698452675317015156621312 ∧ (Valid f 41315998049390610826450418434336561535543942352049681695370203089646321555112319495606360483996063543568150275585929641984 ∧ Valid f 661055968790248672343871019715059411374673332631063324774728448659401750839154206206721245271229143088184911549045328052224)) ∧ (Valid f 630432174295674316159127934065676918140060704349288711753408557101242637374644173450098450916526598565504544866828288 ∧ (Valid f 2521728471722609318348521858872570380783888189331630151814926640505037282406510282797983231151002549324222688401555456 ∧ Valid f 161390617455585149502257611542651621242865396927848311116982445646423787465083263468020304770846982413056546745318637568))) ∧ ((Valid f 41315998049465690797143469415340653368372551470143598046855615940512995263358489802877993122673043670922763350060981813248 ∧ (Valid f 661055968790323752314564070696063503207501941749157241126213861510268424547400376513992877909906123215539524623520380223488 ∧ Valid f 157608325399028511899769330254090844255458461169228046936736624150227243208744057115537828373011455813620500048904192)) ∧ ((Valid f 10086913886890437273394087435490281523135552757326520607259706562020149129626041131191932924604010197296890753606221824 ∧ Valid f 161390617681045237448545601420041758534641751555913835812181153234323720732175329879022715343362086257994342236384395264) ∧ (Valid f 645562469822340598009030446170606484971461587711393244467929782585695149860333053872081219083387929652226186981274550272 ∧ Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440)))) ∧ (((Valid f 41315998049691150885089757405218043505664327824771663571550814648100895196625581869288995533245558774767701145552047570944 ∧ (Valid f 693167423530203716097057348415973538538523334400094701808969360194715100753539383184484622384714417577761689913352468909594247168 ∧ Valid f 630451338403149750638267512227346719130204089918887803643553528595570340200289108654997114700353418278121285456232448)) ∧ ((Valid f 2521747635830084752827661437034240181774031574901229243705071611999364985232155218002881894934829369036839428990959616 ∧ Valid f 40347673584368784796615539933172109434650581274548058044935433280075257885869477404960577499624348384211202299685502976) ∧ (Valid f 2582249897326169427739160974873636923227954721090814953487615737374775260808697528368517722134760026203928387210358816768 ∧ Valid f 41315998068629798272577948554918815038173541613529167645947506085484489591061315447813198021336827497742475966801571217408))) ∧ ((Valid f 661055968809487859789998549835641664877302931892542810725305751655239918875103202158928082808569907042359237240260969627648 ∧ (Valid f 157684981828930249816327642900770048216032003447624414497316510127538054511323797935132483508318734664087462406520832 ∧ Valid f 10086990543320339011310645748136960727096126299604916974820286447997459940928620872011527579739317476147357715963838464)) ∧ ((Valid f 40347731302151299046340948545047256129397366059322380015804575782458174261438478621577684063490932688286848012519473152 ∧ Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840) ∧ (Valid f 2582249955043951941988886383485512069922701505875589275458484879877158177184266529585134828698626610508004032923192786944 ∧ Valid f 41315998126347580786827673963530690184868288398313941967918375227986872507436884449029815127900694082046551612514405187584))))
def RootsRRLLR (f : Nat → Bool) : Prop := RootsRRLLRL f ∧ RootsRRLLRR f
def RootsRRLL (f : Nat → Bool) : Prop := RootsRRLLL f ∧ RootsRRLLR f
def RootsRRLRLL (f : Nat → Bool) : Prop := (((Valid f 661055968867205642304248275244253540023997678677327585047276620797742301791478771160144699915133773626663312885973803597824 ∧ (Valid f 693167423530204022722776955367639771789110051215936995978082945664957420297448626429694941347992796198302919028754336759024713728 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640)) ∧ (Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ (Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240))) ∧ ((Valid f 169230328030004644429887558462528906246143405741395861772102814924222029258618565416997043178274246048425808098809293721042944 ∧ (Valid f 709236111535100625821022721802585048491435306868378040023069281276422991886949791005456792587928481534519303825522688 ∧ Valid f 10165717598669775636767992345837052361710572731780085240330659698295396217046280337744880693760308235328110021499158528)) ∧ ((Valid f 161469421392824575811919506330388529373216771530367400445252106370598967819595569085575663112518384296025561504277331968 ∧ Valid f 2582328682099301378614343730083212161557315952307764443723995253127456113460384189050868181812647601267184785228728107008) ∧ (Valid f 50216837828336294440944925765456772088118110317241310445568 ∧ Valid f 6129982163485856178631918731742772600339571838426349568)))) ∧ (((Valid f 6277101735386703064580987953830807951986648789488926523392 ∧ (Valid f 26959946667150639794667037387764829204339514120920683419648336658432 ∧ Valid f 28948022309329048855892746252171999264147765288763517161596086254787406921728)) ∧ (Valid f 1532495546574879629182186551383453061421223301718474752 ∧ (Valid f 1532495546574879629182186551383453208995175857035149312 ∧ Valid f 6277101735392389754606613262731899560146174121672968241152))) ∧ ((Valid f 26959946667150639794672724077790454513240605729080208751832378376192 ∧ (Valid f 1766847064778384329583297506451909286656515717967297811122069832846016512 ∧ Valid f 7237005577332262213973186563048703231621465529059327050457931846594280292352)) ∧ ((Valid f 50216837828427615992532908667221360854444605357608568619008 ∧ Valid f 6277101735478024616168970855595396718313143829856184696832) ∧ (Valid f 26959946667150639794758358939352812106104102887247178460015594831872 ∧ Valid f 1532495906241298191084076578071517510267950226544263168))))
def RootsRRLRLR (f : Nat → Bool) : Prop := (((Valid f 6277101735752056173168515152758587624447446896042477355008 ∧ (Valid f 56493915618845502283854830538419918953118716499165077045248 ∧ Valid f 50216820243548571774775815408097723310082545117022400806912)) ∧ (Valid f 24331079258284871782254945095060679711303433231269888 ∧ (Valid f 24319387245186224558909315616399097021098775447339008 ∧ Valid f 50218346752778731156255820792831798813370919831452329705472))) ∧ ((Valid f 6130356307882712144580448251918412250519956495162933248 ∧ (Valid f 50314893971853282154332396655542268291939184122926420983808 ∧ Valid f 29931553532536891764811465374029476242641493770108928)) ∧ ((Valid f 29943245545635538988157094852691206506798706870714368 ∧ Valid f 29931553532536891764811465374029623816594049086783488) ∧ (Valid f 50216843814646978647578080197126705358295086197171686473728 ∧ Valid f 1538481851572396236711309320225115078871771048052785152)))) ∧ (((Valid f 1538493543585494883934654949703776809135928261153390592 ∧ (Valid f 1538481851572396236711309320225115226445723603369459712 ∧ Valid f 50218352364945018506923026694981556443897715326725969149952)) ∧ ((Valid f 6135980166183161459009696031154704360005656426586308608 ∧ Valid f 6135968474170062811786350401676042777315451768802377728) ∧ (Valid f 50222949851567616173498101736063007371448585054891402067968 ∧ Valid f 98085712618136492960510517660173255377400219735244668928))) ∧ ((Valid f 98085700926123394313287172030694593794710015077460738048 ∧ (Valid f 6277107721697387271214142385500741222163624669419302551552 ∧ Valid f 56493921604790833381900457771162072550834894272541902241792)) ∧ ((Valid f 1766847064778384329589283811449425894185638486808959828572617579180326912 ∧ Valid f 452312848583266388373330146500893647431518067889018175047283522917432819712) ∧ (Valid f 1556440783691918371770196199449532764617355923699007488 ∧ Valid f 1556452475705017018993541828928194494881513136799612928))))
def RootsRRLRL (f : Nat → Bool) : Prop := RootsRRLRLL f ∧ RootsRRLRLR f
def RootsRRLRRL (f : Nat → Bool) : Prop := (((Valid f 1556440783691918371770196199449532912191308479015682048 ∧ (Valid f 50218370323877138029058085581860780861583460911601615372288 ∧ Valid f 6153927406289584946845237280900460463061036644448600064)) ∧ (Valid f 50222967810499735695633160622942231789134330639767048290304 ∧ (Valid f 98103671550256015095569404539397673063145804610890891264 ∧ Valid f 98103659858242916448346058909919011480455599953106960384))) ∧ ((Valid f 6277125692321519891996424618009444301432060458952732704768 ∧ (Valid f 6277125680629506793349201272379965639849370254294948773888 ∧ Valid f 56493939563722952904035516658041296968520639857417548464128)) ∧ ((Valid f 1766847064778384329607254435582046676467870995512039097008407112610480128 ∧ Valid f 1766847064778434546421125837015058715559911027364706185587805577426239488) ∧ (Valid f 28948022309329048855892770209106816091563201952942153511041497924251213103104 ∧ Valid f 28948022309329048855892770197414802992915978607312674849458807719593429172224)))) ∧ (((Valid f 7662489396342542939015080765230207648380370856515207168 ∧ (Valid f 7662477704329444291791735135751546065690166198731276288 ∧ Valid f 50224476360797775554978107120797082874736959769321330966528)) ∧ (Valid f 99612210156282775793292556764770097083084729507389636608 ∧ (Valid f 50316426093249728886479607942426101425754354332629989326848 ∧ Valid f 6278634230927546652694147770234816725451999383849231450112))) ∧ ((Valid f 56495448114020992763380463155896148054123268986971831140352 ∧ (Valid f 1766847064778384331115793041608807374191023220884463116947332009109225472 ∧ Valid f 452312848583266388374856655731053028911523452623093678335658237347361718272)) ∧ ((Valid f 452312848583266438591670538824499139597838838284425007154501793025278083072 ∧ Valid f 7237005577332262264191532941677306240395315422223575544435026711893143191552) ∧ (Valid f 28948022309329048855894278747712842852260925105167525935061436849147711848448 ∧ Valid f 104209696778880442368367597846221024633954457672822554624))))
def RootsRRLRRR (f : Nat → Bool) : Prop := (((Valid f 6283231717550144319269222811316267653002869112014664368128 ∧ (Valid f 56500045600643590429955538196977598981674138715137264058368 ∧ Valid f 6582018235414806332083432163662790128551523157715076997110038528)) ∧ (Valid f 26959946667156769776830478642453064061824973821936903742174074503168 ∧ (Valid f 1766847064778384335713279664206473949266064302335390667817060174542143488 ∧ Valid f 452312848583266438596268025447096806172913879365875934705371521190711001088))) ∧ ((Valid f 28948022309329048906115690117428886629522315531910308191283576180435744456704 ∧ (Valid f 26959946673427741530053695850855420096924039001323212959824574676992 ∧ Valid f 1766847064778390606685032887423682351622099401400570054126277825042317312)) ∧ ((Valid f 1766847064778440823498915980869793037937485062731898725395880947642007552 ∧ Valid f 452312848583266444867239778670314014575269914464941114091680738841211174912) ∧ (Valid f 7237005577332262220250288298429675004686431112742760322700936054586476593152 ∧ Valid f 7237005577332262270467102181523121115372746498404091651372205657709076283392)))) ∧ (((Valid f 28948022309329048862169847987558657727238356181348042041998615794963644940288 ∧ (Valid f 28948022309329048912386661870652103837924671567009373370669885398086244630528 ∧ Valid f 1766874024725051480223092167758005535463349910106738988160907984452452352)) ∧ ((Valid f 452312875543213055523963954857202227072795779312315954354445765878021619712 ∧ Valid f 7237005604292208881123826357710009327870272363251466491634970684745886728192) ∧ (Valid f 28948022336288995523043386046838992050422197431856748210932650425123055075328 ∧ Valid f 454079695648044772702907457690930058568997781789677523085359083878489260032))) ∧ ((Valid f 1532495546597180374380717174524988779693871628864782336 ∧ (Valid f 6129982169194846949455758255975916330563599794297700352 ∧ Valid f 29931553554837636963342088515565194515289820916416512)) ∧ ((Valid f 1538481851594696981909839943366650797144419375199092736 ∧ Valid f 6135968474192363556984881024817578348014147540632010752) ∧ (Valid f 6277107721697409571959340916123882757734323365191132184576 ∧ Valid f 1556440783714219116968726822591068482890004250845315072))))
def RootsRRLRR (f : Nat → Bool) : Prop := RootsRRLRRL f ∧ RootsRRLRRR f
def RootsRRLR (f : Nat → Bool) : Prop := RootsRRLRL f ∧ RootsRRLRR f
def RootsRRL (f : Nat → Bool) : Prop := RootsRRLL f ∧ RootsRRLR f
def RootsRRRLLL (f : Nat → Bool) : Prop := (((Valid f 6153927406311885692043767904041996033759732416278233088 ∧ (Valid f 98103659858265217193544589533060547051154295724936593408 ∧ Valid f 6277125680629529094094399803003107175420068950066778406912)) ∧ (Valid f 7662477704351745036990265758893081636388861970560909312 ∧ (Valid f 6278634230927568953439346300857958261022698079621061083136 ∧ Valid f 452312848583266388374856655731075329656721983246235214053930885674508025856))) ∧ ((Valid f 104209696778902743113566128469362560204653153444652187648 ∧ (Valid f 7237005577332262220250288298429697305431629643365901858271634750358306226176 ∧ Valid f 5986407759350482358234205038251817814197566194057216)) ∧ ((Valid f 1532495911950288961907916102304661240491978182415613952 ∧ Valid f 6129982534547955536982957183755588791361706347848531968) ∧ (Valid f 6360460834654860323861960625125141499541855672467456 ∧ Valid f 24319392954176995382748839849542827245126731318689792)))) ∧ (((Valid f 1532869690994036340329246694700628429874256285601366016 ∧ (Valid f 6130356313591702915404287776151555980743984451034284032 ∧ Valid f 29931559241527662588650989607173354040622004958134272)) ∧ (Valid f 1538481857281387007535148844458258956669751559240810496 ∧ (Valid f 6135968479879053582610189925909186507539479724673728512 ∧ Valid f 6277107721703096261984966225024974365893848697375173902336))) ∧ ((Valid f 1556440789400909142594035723682676642415336434887032832 ∧ (Valid f 6153927411998575717669076805133604193285064600319950848 ∧ Valid f 6277125680635215784120025111904198783579594282250820124672)) ∧ ((Valid f 452312848583266388373348105438722160337400794292475736610827088304267067392 ∧ Valid f 7662477710038435062615574659984689795914194154602627072) ∧ (Valid f 99612210161991766564116396289003240813308757463260987392 ∧ Valid f 6278634230933255643464971609759049869182223411805102800896))))
def RootsRRRLLR (f : Nat → Bool) : Prop := (((Valid f 6582018230817319715194756359411588571333739337069376787548471296 ∧ (Valid f 452312848583266388374856655736762019682347292147326822213456217858549743616 ∧ Valid f 7237005577332262213974719058589569120479823876086477359493981136726414852096)) ∧ (Valid f 28948022309329048855894278747718551843031748944691759078791660877103583199232 ∧ (Valid f 104209696784589433139191437370454168364178485628693905408 ∧ Valid f 6283231717555853310040046650840500796733093139970535718912))) ∧ ((Valid f 452312848583266388379454142359359686257422333228777749764325946023982661632 ∧ (Valid f 28948022309329048855898876234341149509606823985773210006342530605269016117248 ∧ Valid f 7237005577332262220250288298435383995457254952266993466431160082542347943936)) ∧ ((Valid f 1532495997585150524265508965801819407461686365632069632 ∧ Valid f 6277101735843400025501696585146317926344640632181565161472) ∧ (Valid f 6360546469516422681454824122283308469250038888923136 ∧ Valid f 1532869776628897902686839558197786596843964468817821696)))) ∧ (((Valid f 29931644876389224946243853104331521010330188174589952 ∧ (Valid f 1538481942916248569892741707955417123639459742457266176 ∧ Valid f 6135968565513915144967782789406344674509187907890184192)) ∧ ((Valid f 1556440875035770704951628587179834809385044618103488512 ∧ Valid f 6153927497633437280026669668630762360254772783536406528) ∧ (Valid f 98103659949586768781527491297649313377649336092194766848 ∧ Valid f 6277125680720850645682382704767695941746563990434036580352))) ∧ ((Valid f 7662477795673296624973167523481847962883902337819082752 ∧ (Valid f 6278634231018890505027329202622547027349193119988319256576 ∧ Valid f 452312848583266388374856655822396881244704885010823980380425926041766199296)) ∧ ((Valid f 104209696870224294701549030233951326531148193811910361088 ∧ Valid f 6283231717641488171602404243703997954900062848153752174592) ∧ (Valid f 6360820501073422225751987313189442772316225181581312 ∧ Valid f 24319752620595557284638866537607128517901100827803648))))
def RootsRRRLL (f : Nat → Bool) : Prop := RootsRRRLLL f ∧ RootsRRRLLR f
def RootsRRRLRL (f : Nat → Bool) : Prop := (((Valid f 1532870050660454902231136721388692731147030655110479872 ∧ (Valid f 29931918907946224490541016295237655313396374467248128 ∧ Valid f 1538482216947805569437038871146323257942525928749924352)) ∧ (Valid f 6135968839545472144512079952597250808812254094182842368 ∧ (Valid f 98085701291498803646012901581615801826206817402841202688 ∧ Valid f 6277107722062762680546868115051662430195121471744683016192))) ∧ ((Valid f 1556441149067327704495925750370740943688110804396146688 ∧ (Valid f 6153927771664994279570966831821668494557838969829064704 ∧ Valid f 6277125680994882202681927001930886847880867056620329238528)) ∧ ((Valid f 7662478069704853624517464686672754097186968524111740928 ∧ Valid f 99612210521658185126018286315691305114581531832770101248) ∧ (Valid f 6278634231292922062026873499785737933483496186174611914752 ∧ Valid f 102844036365071283875983764993910984633240585751000035620814848)))) ∧ (((Valid f 26959946667152172290573256385210714750294444102417530816334022049792 ∧ (Valid f 1766847064778384331115793406984216706916752771805671148444134334489690112 ∧ Valid f 452312848583266388374856656096428438244249182174014886514728992228058857472)) ∧ (Valid f 7237005577332262213974719058949235539041725766113165423795253911095923965952 ∧ (Valid f 28948022309329048855894278748078218261593650834718447143092933651473092313088 ∧ Valid f 104209697144255851701093327397142232665451259998203019264))) ∧ ((Valid f 30305697951693602911871608691204844695674477653000192 ∧ (Valid f 1538855995991552947858369463542290447324804031935676416 ∧ Valid f 6136342618589219522933410544993217998194532197368594432)) ∧ ((Valid f 98086075070542551024434232174011769015589095506026954752 ∧ Valid f 6277108095841806427925289445644058397384503749847868768256) ∧ (Valid f 28948022309329048855892752612627102627492066780576767606993941215146349166592 ∧ Valid f 1556814928111075082917256342766708133070388907581898752))))
def RootsRRRLRR (f : Nat → Bool) : Prop := (((Valid f 6154301550708741657992297424217635683940117073014816768 ∧ (Valid f 98104034002662073159493119053236186701334680381673177088 ∧ Valid f 6277126054773925950060348332523282815070249334723514990592)) ∧ (Valid f 28948022309329048855892770571559222149627125667455992024679686800021995388928 ∧ (Valid f 7662851848748601002938795279068721286569246627297492992 ∧ Valid f 99612584300701932504439616908087272303963809935955853312))) ∧ ((Valid f 6278634605071965809405294830378133900672878464277797666816 ∧ (Valid f 6582018230817693853904922299734809190417770827724429260243337216 ∧ Valid f 452312848583266388374857029875472185622670512766410853704111270331244609536)) ∧ ((Valid f 28948022309329048855894279121857262008972072165310843110282315929576278065152 ∧ Valid f 104210070923299599079514657989538199854833538101388771328) ∧ (Valid f 6283232091694563475980369871459584828223748192443230584832 ∧ Valid f 1766847064778384335713653808625630660413124445652565888696140603108360192)))) ∧ (((Valid f 452312848583266388379454516498069852197745553847861781254980998496677527552 ∧ (Valid f 28948022309329048855898876608479859675547147206392294037833185657741710983168 ∧ Valid f 6375181824146516807481870693088603379241142755751888945152)) ∧ ((Valid f 7689318425915528602346511097377600537614953855274354450953047941068489752576 ∧ Valid f 36185027886661311069865933189359390360964355507818786707531252600313523208192) ∧ (Valid f 1562427094398425750123158492524338659865884181221343232 ∧ Valid f 6159913716996092325198199573975266210735612346654261248))) ∧ ((Valid f 98109646168949423826699021202993817228130175655312621568 ∧ (Valid f 6277131666940213300727554234673040445597044829997154435072 ∧ Valid f 26328072917169228228012043812682419545175174578835255540169310208)) ∧ ((Valid f 26959946667150669726220547623911395485181746614531079460156564570112 ∧ Valid f 1766847064778384329613229054275455407597487659108183261992778157032210432) ∧ (Valid f 452312848583266388373354091743719676944929917061317398628277636050601377792 ∧ Valid f 7237005577332262213973216494596526777742406501000467935908802554918466486272))))
def RootsRRRLR (f : Nat → Bool) : Prop := RootsRRRLRL f ∧ RootsRRRLRR f
def RootsRRRL (f : Nat → Bool) : Prop := RootsRRRLL f ∧ RootsRRRLR f
def RootsRRRRLL (f : Nat → Bool) : Prop := (((Valid f 28948022309329048855892776183725509500294331569605749655206482295295634833408 ∧ (Valid f 7668464015035951670144697428826351813364741900936937472 ∧ Valid f 99618196466989283171645519057844902830759305209595297792)) ∧ (Valid f 6278640217238253160072500732527891531199673959551437111296 ∧ (Valid f 6582018230823306020192272966940711340175401354519924533882781696 ∧ Valid f 1766847064778384331121779352315314752543985513959268864621907711314886656))) ∧ ((Valid f 452312848583266388374862642041759536289876414916168484230906765604884054016 ∧ (Valid f 7237005577332262213974725044894566637087352998855319021511431684472749162496 ∧ Valid f 28948022309329048855894284734023549359639278067460600740809111424849917509632)) ∧ ((Valid f 104215683089586949746720560139295830381629033375028215808 ∧ Valid f 6283237703860850826647575773609342458750543687716870029312) ∧ (Valid f 26959946667156775763141185149831417024118048627684578317876280164352 ∧ Valid f 1766847064778384335719265974912981327619026595410196415491635876747804672)))) ∧ (((Valid f 452312848583266388379460128664357202864951455997619411781776493770316972032 ∧ (Valid f 7237005577332262213979322531517164303662428039936769949062301412638182080512 ∧ Valid f 28948022309329048855898882220646147026214353108542051668359981153015350427648)) ∧ (Valid f 6375187436312804158149076595238361009767938251025528389632 ∧ (Valid f 28948022309329048855990831953098100357715853930171070219377375716324008787968 ∧ Valid f 102850311940297075021956788052219907302945239107719228379103232))) ∧ ((Valid f 6582024506392545866007147944371787520691508291698870349815873536 ∧ (Valid f 1766847064778390606691019198130189729975061694475375801800853527247978496 ∧ Valid f 452312848583266394650431881887574411267307491096684591168085711420817145856)) ∧ ((Valid f 28948022309329048862169853973869364234616709143641116847746290370665850601472 ∧ Valid f 7686422947155473805203584308050769499110326776583159808) ∧ (Valid f 99636155399108805306704405937069320516504890085241520128 ∧ Valid f 6278658176170372682207559619407115948885419544427083333632))))
def RootsRRRRLR (f : Nat → Bool) : Prop := (((Valid f 25711010264584628100589765247654801089963570381606489027510272 ∧ (Valid f 26959946667152196235450707005391400869915822117819454174586493468672 ∧ Valid f 1766847064778384331139738284434836887602872393183686550367492586961108992)) ∧ (Valid f 452312848583266388374880600973879058424935301795392901916652350480530276352 ∧ (Valid f 7237005577332262213974743003826686159222411885734543439197177269348395384832 ∧ Valid f 28948022309329048855894302692955668881774336954339825158494857009725563731968))) ∧ ((Valid f 104233642021706471881779447018520248067374618250674438144 ∧ (Valid f 6283255662792970348782634660488566876436289272592516251648 ∧ Valid f 25711014862071250698256340322695882540891121251334654460428288)) ∧ ((Valid f 26959946667156793722073304671966475910997273045370323902751926386688 ∧ Valid f 1766847064778384335737224907032503462677913474634614101237220752394027008) ∧ (Valid f 452312848583266388379478087596476725000010342876843829467522078645963194368 ∧ Valid f 7237005577332262213979340490449283825797486926815994366748046997513828302848)))) ∧ (((Valid f 28948022309329048855898900179578266548349411995421276086045726737890996649984 ∧ (Valid f 6375205395244923680284135482117585427453683835901174611968 ∧ Valid f 1766847064778384427686957358985834964178735103653165118631784061052387328)) ∧ ((Valid f 7237005577332262214071290222901237157298987748445012917765441560822486663168 ∧ Valid f 102850311958256007141478923111106786527362924853304104025325568) ∧ (Valid f 6582024506410504798126670079430674399915925977444455225462095872 ∧ Valid f 26328079194264977303986300270118880459766784804388915786031300608))) ∧ ((Valid f 1766847064778390606708978130249711865033948573699793487546438402894200832 ∧ (Valid f 452312848583266394650449840819693933402366377975909008853831296296463368192 ∧ Valid f 7237005577332262220250312243672501034199842961915059546134356215164328476672)) ∧ ((Valid f 28948022309329048862169871932801483756751768030520341265432035955541496823808 ∧ Valid f 29400335157912315244266094357604990132969143712908618218463268761594943766528) ∧ (Valid f 105742192319746331226725944873371333670003747804957114368 ∧ Valid f 6284764213091010208127581158343417962038918402146798927872))))
def RootsRRRRL (f : Nat → Bool) : Prop := RootsRRRRLL f ∧ RootsRRRRLR f
def RootsRRRRRL (f : Nat → Bool) : Prop := (((Valid f 25711016370621548738115685269193737391976723880464208743104512 ∧ (Valid f 26959946667158302272371344531311422408852124130972953032306209062912 ∧ Valid f 1766847064778384337245775205072362807624411329485699703866350306676703232)) ∧ (Valid f 452312848583266388380986637894516584344956840731694915070151208200245870592 ∧ (Valid f 7237005577332262213980849040747323685142433424670845452350676127068110979072 ∧ Valid f 28948022309329048855900408729876306407694358493276127171648355867445279326208))) ∧ ((Valid f 6376713945542963539629081979972436513056312965455457288192 ∧ (Valid f 26328073016751506830762282714210164844571242038103390998472163328 ∧ Valid f 1766847064778384429195507657025694309125232958504250721260913615335063552)) ∧ ((Valid f 452312848583266388472936370346469915846457662360713466087545771508904230912 ∧ Valid f 25717287342374771955324087625228836457156110189681859243278336) ∧ (Valid f 26328079195773527602026159615065378314617870407018045340313976832 ∧ Valid f 1766847064778390608217528428289571209980446428550879090175567957176877056)))) ∧ (((Valid f 452312848583266394651958391117733792747312875830760094456460425850746044416 ∧ (Valid f 7237005577332262220251820793970540893544789459769910631736985344718611152896 ∧ Valid f 28948022309329048862171380483099523616096714528375192351034665085095779500032)) ∧ ((Valid f 28948022309329151699929111323090477537834834939574087658136919898956788400128 ∧ Valid f 452312875543213055525496450398068115931154126339466263390495056010156179456) ∧ (Valid f 28948022336288995523044918542379857939280555778883898519968699715255189635072 ∧ Valid f 7689318425915528602348043218774047269762165142158187584768218150772058095616))) ∧ ((Valid f 29400335157912315244267602907903029992314090210763469304065897891149226442752 ∧ (Valid f 36185027886661311069867465310755837093111566794702619841346422810017091551232 ∧ Valid f 6381311432165561206204157021053887440607182693620890206208)) ∧ ((Valid f 1766847064778384433792994279623360884200274039955178272130641780767981568 ∧ Valid f 452312848583266388477533856969067582421532703442164393638415499674337148928) ∧ (Valid f 7237005577332262214077396259821874683219009287381314930918940418542202257408 ∧ Valid f 28948022309329048855996955948950857405770934355986596650216620158919370604544))))
def RootsRRRRRR (f : Nat → Bool) : Prop := (((Valid f 102850318064292927779004843132645722829376078352161823740919808 ∧ (Valid f 6582024512516541718764195999452213336217939130943312945177690112 ∧ Valid f 1766847064778390612815015050887237785055487510001806641045296122609795072)) ∧ (Valid f 452312848583266394656555877740331459322387916912211022007330154016178962432 ∧ (Valid f 7237005577332262220256418280593138560119864500851361559287855072884044070912 ∧ Valid f 7689318425915528602352640705396644936337240183239638512319087878937491013632))) ∧ ((Valid f 452312848583266394748505610192284790823888738541229573024724717324837322752 ∧ (Valid f 7237005577338844238479573122598294881416660514762710608829010255516989915136 ∧ Valid f 36185027886661311076143034550601651968088997870883135948283601755833024643072)) ∧ ((Valid f 1393796574908163946345982392040522594127872 ∧ Valid f 5575186299632655785383929568162090376511488) ∧ (Valid f 356811923176489970264571492362373784096735232 ∧ Valid f 1427247692705959881058285969449495136386940928)))) ∧ (((Valid f 1461501637330902918203684832716283019660227510272 ∧ (Valid f 23384026197294446691258957323460528314563640164352 ∧ Valid f 93536104789177786765035829293842113258254560657408)) ∧ ((Valid f 1496577676626844588240573268701473812132072970518528 ∧ Valid f 95780971304118053647396689196894323976452670113185792) ∧ (Valid f 383123885216472214589586756787577295905810680452743168 ∧ Valid f 24519928653854221733733552434404946937971883548975562752))) ∧ ((Valid f 392318858461667547739736838950479151007550136783609004032 ∧ (Valid f 1569275433846670190958947355801916604030200547134436016128 ∧ Valid f 110427941548649020598956093796432407239542262108384611609383543601364992)) ∧ ((Valid f 441711766194596082395824375185729628958169048433538446437534174405459968 ∧ Valid f 28269553036454149273332760011886696253322819099746460572002187161949437952) ∧ (Valid f 113078212145816597093331040047546785013291276398985842288008748647797751808 ∧ Valid f 115792089237316195423570985008687907853610267032561502502920958615344897851392))))
def RootsRRRRR (f : Nat → Bool) : Prop := RootsRRRRRL f ∧ RootsRRRRRR f
def RootsRRRR (f : Nat → Bool) : Prop := RootsRRRRL f ∧ RootsRRRRR f
def RootsRRR (f : Nat → Bool) : Prop := RootsRRRL f ∧ RootsRRRR f
def RootsRR (f : Nat → Bool) : Prop := RootsRRL f ∧ RootsRRR f
def RootsR (f : Nat → Bool) : Prop := RootsRL f ∧ RootsRR f
def Roots (f : Nat → Bool) : Prop := RootsL f ∧ RootsR f
end Cert112247
namespace Cert112247
open Q7.Orbit112247
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,35,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,37,38,41,42,47,55,59,61,62]
  else [5,6,9,10,15,17,18,20,23,24,27,29,30,53,54,57,58,63]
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
end Cert112247
namespace Q7.Orbit112247
open Cert112247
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
end Q7.Orbit112247
namespace Q7.Orbit112247
open Cert112247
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
end Q7.Orbit112247
namespace Q7.Orbit112247
open Cert112247
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 35 44 48 = [1,1,2,2,4,7] := by decide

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
end Q7.Orbit112247
namespace Cert112247
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 4] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.upC 3 0 [7, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 6, 0] (by decide)), (m.upC 4 0 [5, 0, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [6, 0, 20] (by decide)), ⟨(m.upC 4 1 [5, 6, 0] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 1 [5, 0, 20] (by decide)), ⟨(m.upC 4 1 [6, 0, 20] (by decide)), (m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [0, 20, 36] (by decide)), (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))⟩⟩, ⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [4, 7, 37] (by decide))⟩, ⟨(m.upC 5 0 [4, 13, 21] (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 5 0 [7, 1, 37] (by decide)), ⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [4, 7, 37] (by decide)), ⟨(m.upC 5 1 [4, 13, 21] (by decide)), (m.upC 5 1 [4, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 6 0 [7, 4, 14] (by decide)), (m.upC 6 0 [4, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 4, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [4, 14, 38] (by decide))⟩⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 2, 14, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 15] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 15, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [5, 15, 23] (by decide)), ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), ⟨(m.upC 7 1 [6, 15, 23] (by decide)), (m.upC 7 1 [6, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.upC 7 1 [5, 3, 23] (by decide)), (m.upC 7 1 [5, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 0, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [10, 0, 24] (by decide)), ⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [0, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 11, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 42] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 27] (by decide)), ⟨(m.upC 11 0 [10, 15, 27] (by decide)), (m.upC 11 0 [10, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 15] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [15, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.upC 12 0 [14, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)), ⟨(m.upC 12 1 [8, 28, 44] (by decide)), (m.upC 12 1 [4, 28, 44] (by decide))⟩⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [15, 9, 5] (by decide)), (m.upC 13 0 [15, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [15, 5, 29] (by decide)), ⟨(m.upC 13 0 [9, 5, 29] (by decide)), (m.upC 13 1 [12, 15, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 29] (by decide)), (m.upC 13 1 [15, 5, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)), ⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [5, 29, 45] (by decide)), ⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 30] (by decide)), (m.upC 14 0 [15, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 14 0 [10, 6, 30] (by decide)), ⟨(m.upC 14 1 [15, 10, 6] (by decide)), (m.upC 14 1 [15, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [15, 6, 30] (by decide)), ⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)), ⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)), ⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)), (m.upC 15 0 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 31, 47] (by decide)), (m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)), ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)), ⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)), ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩, ⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)), ⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)), ⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩, ⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.upC 18 1 [26, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 27] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 23, 51] (by decide)), ⟨(m.upC 19 0 [18, 27, 3] (by decide)), (m.upC 19 0 [18, 27, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [17, 23, 27] (by decide)), (m.upC 19 1 [18, 17, 23] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 27] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [17, 23, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)), ⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.sepC 20 (by decide)), ⟨(m.upC 20 0 [21, 22, 28] (by decide)), (m.upC 20 0 [21, 22, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)), ⟨(m.upC 20 0 [21, 28, 4] (by decide)), (m.upC 20 0 [22, 28, 4] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [28, 4, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩⟩, ⟨(m.upC 20 1 [21, 22, 52] (by decide)), ⟨(m.upC 20 1 [21, 28, 4] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 1 [22, 28, 4] (by decide)), ⟨(m.upC 20 1 [22, 28, 52] (by decide)), (m.upC 20 1 [28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 23, 17] (by decide)), ⟨(m.upC 21 0 [20, 23, 29] (by decide)), (m.upC 21 0 [20, 23, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)), ⟨(m.upC 21 0 [23, 17, 5] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 29, 5] (by decide)), (m.upC 21 0 [23, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 5, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.upC 21 0 [29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)), (m.upC 21 1 [20, 23, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)), ⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 17, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)), ⟨(m.upC 21 1 [23, 17, 5] (by decide)), (m.upC 21 1 [23, 17, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [23, 29, 5] (by decide)), (m.upC 21 1 [23, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)), (m.upC 22 0 [23, 20, 30] (by decide))⟩, ⟨(m.upC 22 0 [23, 20, 6] (by decide)), (m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)), ⟨(m.upC 22 0 [23, 18, 6] (by decide)), (m.upC 22 0 [23, 18, 54] (by decide))⟩⟩, ⟨(m.upC 22 0 [23, 30, 6] (by decide)), ⟨(m.upC 22 0 [23, 30, 54] (by decide)), (m.upC 22 0 [23, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 30, 6] (by decide)), (m.upC 22 0 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 6, 54] (by decide)), (m.upC 22 0 [18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [18, 30, 54] (by decide)), ⟨(m.upC 22 0 [18, 6, 54] (by decide)), (m.upC 22 0 [30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)), (m.upC 22 1 [23, 20, 30] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)), ⟨(m.upC 22 1 [23, 18, 6] (by decide)), (m.upC 22 1 [23, 18, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 30, 6] (by decide)), (m.upC 22 1 [23, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [23, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)), ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 30, 54] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [22, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)), ⟨(m.upC 23 0 [21, 31, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 23 0 [21, 19, 31, 7, 55] (by decide)), ⟨(m.upC 23 1 [22, 21, 19] (by decide)), (m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)), ⟨(m.upC 23 1 [22, 21, 55] (by decide)), (m.upC 23 1 [22, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)), (m.upC 23 1 [22, 19, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 7, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩⟩, ⟨(m.upC 24 0 [25, 26, 28] (by decide)), ⟨(m.upC 24 0 [25, 26, 8] (by decide)), (m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 0 [25, 28, 8] (by decide)), ⟨(m.upC 24 0 [25, 28, 56] (by decide)), (m.upC 24 0 [26, 28, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)), (m.upC 24 0 [26, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [25, 26, 28, 16, 8] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [25, 26, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.upC 24 1 [25, 26, 28] (by decide)), ⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)), ⟨(m.upC 24 1 [25, 8, 56] (by decide)), (m.upC 24 1 [26, 28, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩, ⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 24 1 [25, 26, 28, 16, 56] (by decide)), ⟨(m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)), ⟨(m.upC 25 0 [24, 27, 9] (by decide)), (m.upC 25 0 [24, 27, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 57] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 17, 57] (by decide)), ⟨(m.upC 25 0 [24, 9, 57] (by decide)), (m.upC 25 0 [27, 29, 17] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [27, 29, 9] (by decide)), (m.upC 25 0 [27, 29, 57] (by decide))⟩, ⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [27, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [27, 9, 57] (by decide)), ⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [29, 9, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 29] (by decide)), (m.upC 25 1 [24, 27, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)), ⟨(m.upC 25 1 [24, 27, 57] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 29, 9] (by decide)), ⟨(m.upC 25 1 [24, 29, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩, ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), ⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [29, 17, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [29, 9, 57] (by decide)), ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 24, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 26 0 [27, 24, 18] (by decide)), ⟨(m.upC 26 0 [27, 24, 10] (by decide)), (m.upC 26 0 [27, 24, 58] (by decide))⟩⟩, ⟨(m.upC 26 0 [27, 30, 18] (by decide)), ⟨(m.upC 26 0 [27, 30, 10] (by decide)), (m.upC 26 0 [27, 30, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [27, 18, 10] (by decide)), ⟨(m.upC 26 0 [27, 18, 58] (by decide)), (m.upC 26 0 [27, 10, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 30, 58] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [30, 18, 58] (by decide)), (m.upC 26 0 [30, 10, 58] (by decide))⟩, ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.upC 26 1 [27, 24, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 24, 18] (by decide)), ⟨(m.upC 26 1 [27, 24, 10] (by decide)), (m.upC 26 1 [27, 24, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)), (m.upC 26 1 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 30, 58] (by decide)), (m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 26 1 [27, 18, 58] (by decide)), ⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 18, 58] (by decide)), ⟨(m.upC 26 1 [24, 10, 58] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.upC 26 1 [30, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 11, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), ⟨(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), ⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)), ⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [25, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), ⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 30, 24] (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 24, 20] (by decide)), (m.upC 28 0 [29, 20, 12] (by decide))⟩, ⟨(m.upC 28 0 [29, 20, 60] (by decide)), (m.upC 28 0 [30, 24, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), ⟨(m.upC 28 0 [24, 20, 60] (by decide)), (m.upC 28 1 [29, 30, 24] (by decide))⟩⟩, ⟨(m.upC 28 1 [29, 30, 20] (by decide)), ⟨(m.upC 28 1 [29, 24, 20] (by decide)), (m.upC 28 1 [29, 24, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 24, 60] (by decide)), ⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [29, 20, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 60] (by decide)), (m.upC 28 1 [30, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)), ⟨(m.upC 28 1 [24, 20, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩, ⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)), ⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), ⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)), (m.upC 29 0 [28, 31, 21] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)), ⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)), ⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 1 [28, 25, 13] (by decide)), ⟨(m.upC 29 1 [28, 25, 61] (by decide)), (m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 26] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)), ⟨(m.upC 30 0 [28, 22, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 30 0 [31, 28, 26, 14, 62] (by decide)), ⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 22] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)), ⟨(m.upC 30 1 [28, 26, 14] (by decide)), (m.upC 30 1 [28, 26, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [28, 22, 14] (by decide)), ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)), ⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 29, 27] (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 27, 23] (by decide)), ⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 27, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 31 0 [29, 27, 15] (by decide)), ⟨(m.upC 31 0 [29, 27, 63] (by decide)), (m.upC 31 0 [29, 23, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 23, 63] (by decide)), ⟨(m.upC 31 0 [29, 15, 63] (by decide)), (m.upC 31 0 [27, 23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 23, 63] (by decide)), ⟨(m.upC 31 0 [27, 15, 63] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 29, 27] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 15] (by decide)), (m.upC 31 1 [30, 29, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 27, 23] (by decide)), ⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27, 15] (by decide)), ⟨(m.upC 31 1 [29, 27, 63] (by decide)), (m.upC 31 1 [29, 23, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [29, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [27, 23, 15] (by decide)), (m.upC 31 1 [27, 23, 63] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)), ⟨(m.upC 31 1 [23, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), ⟨(m.pinC 35 0 (by decide)), (m.pinC 35 1 (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 33] (by decide)), (m.upC 35 1 [34, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [34, 43] (by decide)), ⟨(m.upC 35 1 [39, 43] (by decide)), (m.upC 35 1 [39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [39, 3] (by decide)), (m.upC 35 1 [43, 51] (by decide))⟩, ⟨(m.upC 35 1 [43, 3] (by decide)), (m.upC 35 1 [51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 36 1 [37, 38, 44] (by decide)), (m.upC 36 1 [44, 52, 4] (by decide))⟩⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [36, 53, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.upC 37 1 [39, 53, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.upC 37 1 [45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 54, 6] (by decide)), (m.upC 38 1 [36, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [38, 37, 35] (by decide)), ⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [37, 35, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 40 0 [41, 42, 44] (by decide)), ⟨(m.upC 40 1 [41, 42, 44] (by decide)), (m.sepC 41 (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [43, 57, 9] (by decide)), (m.upC 41 0 [33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.upC 41 1 [33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [43, 58, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.upC 42 0 [46, 58, 10] (by decide))⟩, ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), ⟨(m.upC 42 1 [46, 58, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.pinC 44 0 (by decide))⟩, ⟨(m.pinC 44 1 (by decide)), (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 46] (by decide)), ⟨(m.upC 44 1 [45, 60] (by decide)), (m.upC 44 1 [45, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 60] (by decide)), (m.upC 44 1 [46, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 12] (by decide)), (m.upC 44 1 [36, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide)), (m.upC 45 0 [44, 41, 37] (by decide))⟩⟩, ⟨(m.upC 45 0 [44, 41, 61] (by decide)), ⟨(m.upC 45 1 [44, 47, 61] (by decide)), (m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)), ⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 37, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩, ⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)), ⟨(m.upC 46 1 [47, 44, 14] (by decide)), (m.upC 46 1 [44, 42, 62] (by decide))⟩⟩, ⟨(m.upC 46 1 [44, 42, 14] (by decide)), ⟨(m.upC 46 1 [44, 38, 62] (by decide)), (m.upC 46 1 [44, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 63, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [45, 63, 15] (by decide)), (m.upC 47 0 [43, 63, 15] (by decide))⟩, ⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)), ⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 63, 15] (by decide))⟩⟩, ⟨(m.upC 47 1 [39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [52, 32] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 48 1 [50, 52] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.upC 51 0 [55, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 48] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 48, 20] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [53, 54, 48] (by decide)), ⟨(m.upC 52 1 [53, 48, 20] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [52, 55, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [55, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [55, 61, 37] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [55, 52, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 38] (by decide)), ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)), (m.upC 55 0 [54, 63, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)), ⟨(m.upC 55 1 [54, 53, 23] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 58, 48] (by decide)), ⟨(m.upC 56 0 [57, 48, 24] (by decide)), (m.upC 56 0 [58, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 58, 48] (by decide)), ⟨(m.upC 56 1 [57, 48, 24] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [58, 48, 40] (by decide)), (m.upC 56 1 [58, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.upC 56 1 [48, 40, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 25] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 57 1 [59, 61, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)), ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 63] (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 59 0 [58, 57, 27] (by decide)), ⟨(m.upC 59 0 [58, 63, 27] (by decide)), (m.upC 59 0 [58, 51, 27] (by decide))⟩⟩, ⟨(m.upC 59 0 [57, 63, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 57, 63] (by decide)), ⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.upC 59 1 [58, 63, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 43, 27] (by decide)), (m.upC 59 1 [57, 63, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)), ⟨(m.upC 59 1 [57, 63, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 62, 44] (by decide)), (m.upC 60 1 [61, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 44, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 60 1 [52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [63, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [63, 57, 29] (by decide)), ⟨(m.upC 61 0 [63, 53, 29] (by decide)), (m.upC 61 0 [57, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), ⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [63, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [57, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)), ⟨(m.upC 61 1 [53, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 58, 54] (by decide)), ⟨(m.upC 62 0 [63, 58, 30] (by decide)), (m.upC 62 0 [63, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 62 1 [63, 58, 30] (by decide)), ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), ⟨(m.upC 62 1 [58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)), ⟨(m.upC 63 0 [62, 61, 31] (by decide)), (m.upC 63 0 [62, 59, 55] (by decide))⟩⟩, ⟨(m.upC 63 0 [62, 59, 47] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 55] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)), (m.upC 63 0 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [59, 55, 47] (by decide)), (m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)), ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩⟩, ⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)), ⟨(m.upC 63 1 [62, 61, 59] (by decide)), (m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)), ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)), ⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩⟩, ⟨⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨(m.bitC 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.conC 5 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), ⟨(m.conC 8 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩, ⟨(m.bitC 5 2 (by decide)), (m.bitC 5 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 0 (by decide)), ⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩⟩, ⟨(m.bitC 6 4 (by decide)), ⟨(m.bitC 7 4 (by decide)), (m.bitC 9 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 (by decide)), ⟨(m.bitC 9 2 (by decide)), (m.bitC 9 3 (by decide))⟩⟩, ⟨⟨(m.bitC 9 4 (by decide)), (m.bitC 10 0 (by decide))⟩, ⟨(m.bitC 10 1 (by decide)), (m.bitC 10 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.bitC 10 3 (by decide)), ⟨(m.bitC 10 4 (by decide)), (m.bitC 11 4 (by decide))⟩⟩, ⟨(m.bitC 15 0 (by decide)), ⟨(m.bitC 15 1 (by decide)), (m.bitC 17 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 (by decide)), ⟨(m.bitC 17 2 (by decide)), (m.bitC 17 3 (by decide))⟩⟩, ⟨⟨(m.bitC 17 5 (by decide)), (m.bitC 18 0 (by decide))⟩, ⟨(m.bitC 18 1 (by decide)), (m.bitC 18 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 3 (by decide)), ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩, ⟨⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩, ⟨(m.bitC 20 5 (by decide)), (m.bitC 23 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 23 1 (by decide)), ⟨(m.bitC 23 2 (by decide)), (m.bitC 23 3 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 (by decide)), (m.bitC 24 1 (by decide))⟩, ⟨(m.bitC 24 2 (by decide)), (m.bitC 24 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.bitC 27 0 (by decide)), ⟨(m.bitC 27 1 (by decide)), (m.bitC 27 2 (by decide))⟩⟩, ⟨(m.bitC 27 5 (by decide)), ⟨(m.bitC 29 0 (by decide)), (m.bitC 29 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 2 (by decide)), ⟨(m.bitC 29 3 (by decide)), (m.bitC 30 0 (by decide))⟩⟩, ⟨⟨(m.bitC 30 1 (by decide)), (m.bitC 30 2 (by decide))⟩, ⟨(m.bitC 30 3 (by decide)), (m.bitC 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 (by decide)), ⟨(m.bitC 35 2 (by decide)), (m.bitC 37 1 (by decide))⟩⟩, ⟨(m.bitC 38 0 (by decide)), ⟨(m.bitC 44 0 (by decide)), (m.bitC 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 2 (by decide))⟩⟩, ⟨⟨(m.conC 10 (by decide)), (m.bitC 48 0 (by decide))⟩, ⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.bitC 48 3 (by decide)), ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩, ⟨(m.bitC 53 0 (by decide)), ⟨(m.bitC 53 1 (by decide)), (m.bitC 53 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 4 (by decide)), ⟨(m.bitC 53 5 (by decide)), (m.bitC 54 0 (by decide))⟩⟩, ⟨⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩, ⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 4 (by decide)), ⟨(m.bitC 55 4 (by decide)), (m.bitC 57 0 (by decide))⟩⟩, ⟨⟨(m.bitC 57 1 (by decide)), (m.bitC 57 2 (by decide))⟩, ⟨(m.bitC 57 3 (by decide)), (m.bitC 57 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 5 (by decide)), ⟨(m.bitC 58 0 (by decide)), (m.bitC 58 1 (by decide))⟩⟩, ⟨⟨(m.bitC 58 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 58 3 (by decide)), (m.bitC 58 4 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 58 5 (by decide)), ⟨(m.bitC 59 4 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.conC 6 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 (by decide)), ⟨(m.bitC 63 0 (by decide)), (m.bitC 63 1 (by decide))⟩⟩, ⟨⟨(m.bitC 63 2 (by decide)), (m.bitC 63 3 (by decide))⟩, ⟨(m.poolC true [7, 22] [32] 0 1 (by decide)), (m.poolC true [7, 26] [32] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 31] [32] 0 0 (by decide)), ⟨(m.poolC true [7, 47] [32] 0 0 (by decide)), (m.poolC true [7, 62] [32] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [11, 25] [16] 0 0 (by decide)), ⟨(m.poolC true [11, 25] [32] 0 0 (by decide)), (m.poolC true [11, 31] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 47] [32] 0 0 (by decide)), ⟨(m.poolC true [11, 55] [32] 0 0 (by decide)), (m.poolC true [11, 61] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 22] [32] 0 1 (by decide)), (m.poolC true [13, 31] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 47] [32] 0 0 (by decide)), (m.poolC true [14, 25] [32] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.poolC true [14, 31] [32] 0 0 (by decide)), ⟨(m.poolC true [14, 31] [32] 0 1 (by decide)), (m.poolC true [19, 21] [32] 0 1 (by decide))⟩⟩, ⟨(m.poolC true [19, 22] [16] 1 0 (by decide)), ⟨(m.poolC true [19, 22] [32] 0 0 (by decide)), (m.poolC true [19, 25] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 26] [32] 0 0 (by decide)), ⟨(m.poolC true [19, 28] [32] 0 1 (by decide)), (m.poolC true [21, 22] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 22] [16] 1 0 (by decide)), (m.poolC true [21, 22] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22] [32] 0 1 (by decide)), (m.poolC true [21, 25] [16] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 25] [16] 1 0 (by decide)), ⟨(m.poolC true [21, 25] [32] 0 0 (by decide)), (m.poolC true [21, 25] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 26] [16] 1 0 (by decide)), (m.poolC true [21, 26] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 26] [32] 0 1 (by decide)), (m.poolC true [21, 28] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 28] [32] 0 0 (by decide)), ⟨(m.poolC true [21, 31] [32] 0 0 (by decide)), (m.poolC true [21, 31] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 55] [32] 0 0 (by decide)), (m.poolC true [21, 59] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 25] [16] 0 0 (by decide)), (m.poolC true [22, 25] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 25] [32] 0 0 (by decide)), ⟨(m.poolC true [22, 25] [32] 0 1 (by decide)), (m.poolC true [22, 26] [32] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [22, 26] [32] 0 1 (by decide)), ⟨(m.poolC true [22, 28] [16] 1 0 (by decide)), (m.poolC true [22, 28] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 31] [16] 1 0 (by decide)), ⟨(m.poolC true [22, 31] [32] 0 0 (by decide)), (m.poolC true [22, 31] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 55] [16] 1 0 (by decide)), (m.poolC true [22, 55] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [22, 62] [16] 1 0 (by decide)), (m.poolC true [22, 62] [32] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 26] [16] 1 0 (by decide)), ⟨(m.poolC true [25, 26] [32] 0 0 (by decide)), (m.poolC true [25, 26] [32] 0 1 (by decide))⟩⟩, ⟨(m.poolC true [25, 28] [32] 0 0 (by decide)), ⟨(m.poolC true [25, 28] [32] 0 1 (by decide)), (m.poolC true [25, 31] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [25, 31] [32] 0 1 (by decide)), ⟨(m.poolC true [25, 55] [32] 0 0 (by decide)), (m.poolC true [25, 59] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 59] [32] 0 1 (by decide)), (m.poolC true [25, 61] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [25, 62] [32] 0 0 (by decide)), (m.poolC true [26, 28] [32] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.poolC true [26, 31] [32] 0 0 (by decide)), ⟨(m.poolC true [26, 31] [32] 0 1 (by decide)), (m.poolC true [26, 41] [32] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [26, 47] [32] 0 0 (by decide)), ⟨(m.poolC true [26, 55] [32] 0 0 (by decide)), (m.poolC true [26, 59] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [26, 62] [32] 0 1 (by decide)), ⟨(m.poolC true [31, 47] [32] 0 0 (by decide)), (m.poolC true [31, 55] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 55] [32] 0 1 (by decide)), (m.poolC true [31, 59] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [31, 61] [32] 0 0 (by decide)), (m.poolC true [31, 61] [32] 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 62] [32] 0 0 (by decide)), ⟨(m.poolC true [31, 62] [32] 0 1 (by decide)), (m.poolC true [47, 55] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [47, 59] [32] 0 0 (by decide)), (m.poolC true [47, 61] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [47, 62] [32] 0 0 (by decide)), (m.poolC true [55, 59] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 11, 25] [] 0 0 (by decide)), ⟨(m.poolC true [7, 11, 26] [] 0 0 (by decide)), (m.poolC true [7, 21, 22] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 21, 25] [] 0 0 (by decide)), (m.poolC true [7, 21, 26] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 31] [] 0 0 (by decide)), (m.poolC true [7, 22, 25] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.poolC true [7, 22, 26] [] 0 0 (by decide)), ⟨(m.poolC true [7, 22, 28] [] 0 0 (by decide)), (m.poolC true [7, 22, 31] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 25, 26] [] 0 0 (by decide)), ⟨(m.poolC true [7, 25, 31] [] 0 0 (by decide)), (m.poolC true [7, 25, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 26, 28] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 61] [] 0 0 (by decide)), (m.poolC true [11, 13, 21] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 14, 25] [] 0 0 (by decide)), (m.poolC true [11, 14, 26] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 19, 21] [] 0 0 (by decide)), (m.poolC true [11, 19, 22] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 19, 25] [] 0 0 (by decide)), ⟨(m.poolC true [11, 19, 26] [] 0 0 (by decide)), (m.poolC true [11, 21, 22] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [11, 21, 25] [] 0 0 (by decide)), ⟨(m.poolC true [11, 21, 26] [] 0 0 (by decide)), (m.poolC true [11, 21, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 22, 25] [] 0 0 (by decide)), ⟨(m.poolC true [11, 22, 26] [] 0 0 (by decide)), (m.poolC true [11, 22, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 22, 59] [] 0 0 (by decide)), (m.poolC true [11, 25, 26] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 25, 28] [] 0 0 (by decide)), (m.poolC true [11, 25, 31] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [11, 25, 41] [] 0 0 (by decide)), ⟨(m.poolC true [11, 25, 59] [] 0 0 (by decide)), (m.poolC true [11, 25, 61] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [11, 25, 62] [] 0 0 (by decide)), ⟨(m.poolC true [11, 26, 28] [] 0 0 (by decide)), (m.poolC true [11, 26, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 26, 59] [] 0 0 (by decide)), ⟨(m.poolC true [11, 26, 62] [] 0 0 (by decide)), (m.poolC true [11, 31, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 14, 25] [] 0 0 (by decide)), (m.poolC true [13, 14, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 19, 21] [] 0 0 (by decide)), (m.poolC true [13, 19, 25] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 21, 22] [] 0 0 (by decide)), ⟨(m.poolC true [13, 21, 25] [] 0 0 (by decide)), (m.poolC true [13, 21, 26] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 22, 25] [] 0 0 (by decide)), (m.poolC true [13, 22, 26] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 22, 28] [] 0 0 (by decide)), (m.poolC true [13, 22, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [13, 25, 26] [] 0 0 (by decide)), ⟨(m.poolC true [13, 25, 31] [] 0 0 (by decide)), (m.poolC true [13, 25, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 26, 28] [] 0 0 (by decide)), (m.poolC true [13, 26, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 19, 21] [] 0 0 (by decide)), (m.poolC true [14, 19, 22] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [14, 19, 25] [] 0 0 (by decide)), ⟨(m.poolC true [14, 21, 22] [] 0 0 (by decide)), (m.poolC true [14, 21, 25] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [14, 21, 26] [] 0 0 (by decide)), ⟨(m.poolC true [14, 21, 28] [] 0 0 (by decide)), (m.poolC true [14, 21, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 22, 25] [] 0 0 (by decide)), ⟨(m.poolC true [14, 22, 26] [] 0 0 (by decide)), (m.poolC true [14, 22, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 25, 26] [] 0 0 (by decide)), (m.poolC true [14, 25, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 25, 31] [] 0 0 (by decide)), (m.poolC true [14, 25, 38] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 25, 47] [] 0 0 (by decide)), ⟨(m.poolC true [14, 25, 55] [] 0 0 (by decide)), (m.poolC true [14, 25, 59] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [14, 25, 61] [] 0 0 (by decide)), ⟨(m.poolC true [14, 25, 62] [] 0 0 (by decide)), (m.poolC true [14, 26, 28] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 21, 22] [] 0 0 (by decide)), ⟨(m.poolC true [19, 21, 25] [] 0 0 (by decide)), (m.poolC true [19, 21, 26] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 21, 28] [] 0 0 (by decide)), (m.poolC true [19, 21, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 21, 62] [] 0 0 (by decide)), (m.poolC true [19, 22, 25] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [19, 22, 26] [] 0 0 (by decide)), ⟨(m.poolC true [19, 22, 28] [] 0 0 (by decide)), (m.poolC true [19, 22, 31] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [19, 22, 62] [] 0 0 (by decide)), ⟨(m.poolC true [19, 25, 26] [] 0 0 (by decide)), (m.poolC true [19, 25, 28] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 25, 31] [] 0 0 (by decide)), ⟨(m.poolC true [19, 25, 41] [] 0 0 (by decide)), (m.poolC true [19, 25, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 25, 62] [] 0 0 (by decide)), (m.poolC true [19, 26, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 26, 31] [] 0 0 (by decide)), (m.poolC true [19, 26, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [19, 26, 59] [] 0 0 (by decide)), ⟨(m.poolC true [19, 26, 62] [] 0 0 (by decide)), (m.poolC true [19, 28, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 59, 61] [] 0 0 (by decide)), (m.poolC true [19, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 25] [] 0 0 (by decide)), (m.poolC true [21, 22, 26] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 22, 28] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 31] [] 0 0 (by decide)), (m.poolC true [21, 22, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 22, 47] [] 0 0 (by decide)), (m.poolC true [21, 22, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 59] [] 0 0 (by decide)), (m.poolC true [21, 22, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.poolC true [21, 22, 62] [] 0 0 (by decide)), ⟨(m.poolC true [21, 25, 26] [] 0 0 (by decide)), (m.poolC true [21, 25, 28] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [21, 25, 31] [] 0 0 (by decide)), ⟨(m.poolC true [21, 25, 41] [] 0 0 (by decide)), (m.poolC true [21, 25, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 25, 59] [] 0 0 (by decide)), ⟨(m.poolC true [21, 25, 61] [] 0 0 (by decide)), (m.poolC true [21, 25, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 26, 28] [] 0 0 (by decide)), (m.poolC true [21, 26, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 26, 47] [] 0 0 (by decide)), (m.poolC true [21, 26, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 26, 59] [] 0 0 (by decide)), ⟨(m.poolC true [21, 26, 61] [] 0 0 (by decide)), (m.poolC true [21, 26, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [21, 28, 31] [] 0 0 (by decide)), ⟨(m.poolC true [21, 28, 62] [] 0 0 (by decide)), (m.poolC true [21, 31, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 31, 41] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 55] [] 0 0 (by decide)), (m.poolC true [21, 31, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 31, 62] [] 0 0 (by decide)), (m.poolC true [22, 25, 26] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 25, 28] [] 0 0 (by decide)), (m.poolC true [22, 25, 31] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [22, 25, 37] [] 0 0 (by decide)), ⟨(m.poolC true [22, 25, 47] [] 0 0 (by decide)), (m.poolC true [22, 25, 55] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [22, 25, 59] [] 0 0 (by decide)), ⟨(m.poolC true [22, 25, 61] [] 0 0 (by decide)), (m.poolC true [22, 25, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 26, 28] [] 0 0 (by decide)), ⟨(m.poolC true [22, 26, 31] [] 0 0 (by decide)), (m.poolC true [22, 26, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 26, 47] [] 0 0 (by decide)), (m.poolC true [22, 26, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 26, 59] [] 0 0 (by decide)), (m.poolC true [22, 26, 61] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 26, 62] [] 0 0 (by decide)), ⟨(m.poolC true [22, 28, 31] [] 0 0 (by decide)), (m.poolC true [22, 28, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 28, 61] [] 0 0 (by decide)), (m.poolC true [22, 31, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 41] [] 0 0 (by decide)), (m.poolC true [22, 31, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 31, 55] [] 0 0 (by decide)), ⟨(m.poolC true [22, 31, 59] [] 0 0 (by decide)), (m.poolC true [22, 31, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 31, 62] [] 0 0 (by decide)), (m.poolC true [22, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 26, 28] [] 0 0 (by decide)), (m.poolC true [25, 26, 31] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [25, 26, 37] [] 0 0 (by decide)), ⟨(m.poolC true [25, 26, 47] [] 0 0 (by decide)), (m.poolC true [25, 26, 55] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [25, 26, 59] [] 0 0 (by decide)), ⟨(m.poolC true [25, 26, 61] [] 0 0 (by decide)), (m.poolC true [25, 26, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [25, 28, 31] [] 0 0 (by decide)), ⟨(m.poolC true [25, 28, 42] [] 0 0 (by decide)), (m.poolC true [25, 28, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 28, 59] [] 0 0 (by decide)), (m.poolC true [25, 31, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 31, 42] [] 0 0 (by decide)), (m.poolC true [25, 31, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 31, 59] [] 0 0 (by decide)), ⟨(m.poolC true [25, 31, 61] [] 0 0 (by decide)), (m.poolC true [25, 31, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 38, 62] [] 0 0 (by decide)), (m.poolC true [25, 47, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 47, 62] [] 0 0 (by decide)), (m.poolC true [25, 59, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [25, 59, 62] [] 0 0 (by decide)), ⟨(m.poolC true [25, 61, 62] [] 0 0 (by decide)), (m.poolC true [26, 28, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 28, 55] [] 0 0 (by decide)), (m.poolC true [26, 28, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 28, 61] [] 0 0 (by decide)), (m.poolC true [26, 28, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [26, 31, 38] [] 0 0 (by decide)), ⟨(m.poolC true [26, 31, 41] [] 0 0 (by decide)), (m.poolC true [26, 31, 55] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [26, 31, 59] [] 0 0 (by decide)), ⟨(m.poolC true [26, 31, 61] [] 0 0 (by decide)), (m.poolC true [26, 59, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [28, 31, 59] [] 0 0 (by decide)), ⟨(m.poolC true [31, 41, 61] [] 0 0 (by decide)), (m.poolC true [31, 61, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [5] [] 0 0 (by decide)), (m.poolC false [6] [] 0 0 (by decide))⟩, ⟨(m.poolC false [9] [] 0 0 (by decide)), (m.poolC false [10] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [15] [] 0 0 (by decide)), ⟨(m.poolC false [17] [] 0 0 (by decide)), (m.poolC false [18] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [20] [] 0 0 (by decide)), (m.poolC false [23] [] 0 0 (by decide))⟩, ⟨(m.poolC false [24] [] 0 0 (by decide)), (m.poolC false [27] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [29] [] 0 0 (by decide)), ⟨(m.poolC false [30] [] 0 0 (by decide)), (m.poolC false [53] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [54] [] 0 0 (by decide)), (m.poolC false [57] [] 0 0 (by decide))⟩, ⟨(m.poolC false [58] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
end Cert112247
namespace Q7.Orbit112247
open Cert112247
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 35, 44, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit112247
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
namespace Packed112247
open Replay
def leaf (v : Nat) : Store := .tip (readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 40133852274697))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 8247209713667) (leaf 23640372502531))))) (.fork (.fork (.fork (leaf 23640506720259) (.fork (leaf 78624544874627) (leaf 85221614641283))) (.fork (leaf 94017707663491) (.fork (leaf 94017841881219) (leaf 111610027925635)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111611906973827) (leaf 7453250302387237781643))) (.fork (.fork (leaf 1155085) (leaf 42332338626571)) (.fork (leaf 24740957888523) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 112709673787531) (.fork (leaf 95118293049483) (leaf 112710479093899))) (.fork (.fork (leaf 86321394720901) (leaf 112709673787525)) (.fork (leaf 112710479126669) (leaf 6346382602072256233604))))) (.fork (.fork (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046280383705464964) (leaf 7527046286980976582794))) (.fork (.fork (leaf 7527046286980775231620) (leaf 7527046286980976582788)) (.fork (leaf 17043571204107) (leaf 43432789794827)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 113809185431691) (leaf 96217938927759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955787))) (.fork (leaf 6420178585566483398790) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574581174410) (.fork (leaf 7600842271574581174406) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 18143082831885)) (.fork (leaf 26939175854093) (leaf 26940249612303))))) (.fork (.fork (.fork (leaf 26940249612301) (.fork (leaf 82209907429036952849072136) (leaf 88520417992845))) (.fork (leaf 97316511015053) (.fork (leaf 97317584773263) (leaf 114909770817679)))) (.fork (.fork (leaf 114910844559503) (.fork (leaf 97316510998665) (leaf 97317584773261))) (.fork (.fork (leaf 114910844559501) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 28038955950083)))) (.fork (.fork (leaf 28039090167811) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 98416425328771))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116010490421379) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46730922074131)) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)))) (.fork (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892))) (.fork (.fork (leaf 7822230220957885309060) (leaf 1237015)) (.fork (leaf 47830433718291) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (.fork (leaf 6715326495144419672198) (leaf 7896026205551489900690)) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 31337759301653) (.fork (leaf 31338296188951) (leaf 31337759301641)))) (.fork (.fork (leaf 31338296188949) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 88520954929301) (leaf 101715094462613)) (.fork (leaf 101715631349911) (leaf 101715094462601))))) (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 101715631349909) (leaf 101715094446217))) (.fork (.fork (leaf 119309428007061) (leaf 101715631349897)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 50031738740763)) (.fork (leaf 120407194837147) (leaf 120409073885339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 120409073868939))) (.fork (leaf 1286173) (.fork (leaf 18143888187405) (leaf 33537319477269)))) (.fork (.fork (leaf 33537319477261) (.fork (leaf 33537050976269) (leaf 88521223397517))) (.fork (.fork (leaf 86322065875085) (leaf 88521223348365)) (.fork (leaf 103914654638229) (leaf 103914654638221))))) (.fork (.fork (.fork (leaf 121506840682637) (.fork (leaf 103914386137229) (leaf 121508719730837))) (.fork (leaf 121508719730829) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 1302559) (leaf 18144022421519)) (.fork (leaf 34636831121431) (leaf 34636831121423)))))) (.fork (.fork (.fork (.fork (leaf 34636696838159) (.fork (leaf 88521357582479) (leaf 105014166282391))) (.fork (leaf 105014166282383) (.fork (leaf 122606352326799) (leaf 105014031999119)))) (.fork (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 18144022470681))))) (.fork (.fork (.fork (leaf 18144022470673) (.fork (leaf 35736342749213) (leaf 53328528793629))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201)))) (.fork (.fork (leaf 53328528793617) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 87045020344130017658339344) (.fork (leaf 87046201075363972919820304) (leaf 88521357631641)))) (.fork (.fork (leaf 106113677910173) (.fork (leaf 123705863954589) (leaf 88521357598865))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 7084274890716363292816) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)))) (.fork (.fork (leaf 8265006124671624741008) (.fork (leaf 8265006124671490523280) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 30239724199943) (leaf 88858040197222780681601030))) (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 6715398561535624495238))) (.fork (.fork (leaf 8486322024707362447522) (leaf 8486285992611741450374)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 31338833174565))) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31339370061863)))) (.fork (.fork (leaf 57727649128487) (.fork (leaf 31338833174537) (leaf 57728185999399))) (.fork (.fork (leaf 31339370061861) (leaf 97318121824421)) (.fork (leaf 101716168335525) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128104447402149) (.fork (leaf 101716705222823) (leaf 97318121824393))) (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 101716705222821)))) (.fork (.fork (leaf 97318121808009) (.fork (leaf 128104984289445) (leaf 101716168319113))) (.fork (.fork (leaf 128105521160357) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 25841543503883)))) (.fork (.fork (leaf 58827026571307) (.fork (leaf 32438613270539) (leaf 32438747488267))) (.fork (.fork (leaf 58827831861259) (leaf 90067113590792198824411146)) (.fork (leaf 90068884532267570048622626) (leaf 90068884478223274941366282))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643))) (.fork (leaf 129204361732267) (.fork (leaf 102815948431499) (leaf 129205167038635)))) (.fork (.fork (leaf 102816082649227) (.fork (leaf 129205167055019) (leaf 129205167022219))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810658)) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (leaf 26941055131685) (.fork (leaf 33538393350187) (leaf 26941055131661)))) (.fork (.fork (leaf 59926672416811) (.fork (leaf 33538124898341) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964965) (leaf 33538124898317)) (.fork (leaf 59927477723179) (leaf 59926403964941))))) (.fork (.fork (.fork (leaf 33538393350181) (.fork (leaf 26941055082509) (leaf 59926672416805))) (.fork (.fork (leaf 33538393350157) (leaf 59927477755949)) (.fork (leaf 59926672416781) (leaf 33538124849165)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149))) (.fork (.fork (leaf 97318390292645) (leaf 103915728511147)) (.fork (leaf 97318390292621) (leaf 130304007577771)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130303739125901)))) (.fork (.fork (leaf 103915728511141) (.fork (leaf 97318390243469) (leaf 130304007577765))) (.fork (.fork (leaf 103915728511117) (leaf 130304812916909)) (.fork (leaf 130304007577741) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 26941189349415) (leaf 34637904994347)) (.fork (leaf 26941189349391) (leaf 61026184060971)))))) (.fork (.fork (.fork (.fork (leaf 34637904994343) (.fork (leaf 26941189316623) (leaf 61026184060967))) (.fork (leaf 34637904994319) (.fork (leaf 61027123601455) (leaf 61026184060943)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61026049810447) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 61027123585039))) (.fork (.fork (leaf 97318524510375) (leaf 105015240155307)) (.fork (leaf 97318524510351) (leaf 131403519221931)))) (.fork (.fork (leaf 105015240155303) (.fork (leaf 97318524477583) (leaf 131403519221927))) (.fork (.fork (leaf 105015240155279) (leaf 131404458762415)) (.fork (leaf 131403519221903) (leaf 105015105904807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 105015105872015)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 62126769446959))) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 91880723694654925561987088) (leaf 91882494649641645491191848)))))) (.fork (.fork (.fork (.fork (leaf 91882494582086001678942224) (.fork (leaf 91882494649641645491191824) (leaf 91882494649641645491159056))) (.fork (leaf 91882494649641645356941328) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751783081))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 106114751783057) (leaf 132503030849681))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 132504104607889))) (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)) (.fork (leaf 8855234388183685070992) (leaf 8855301943827497320592)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497287824) (.fork (leaf 8855301943827363070096) (leaf 1466419))) (.fork (leaf 32439284441139) (.fork (leaf 30240126951443) (leaf 63225610018867)))) (.fork (.fork (leaf 32439150206995) (.fork (leaf 63225878454323) (leaf 32439284424723))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002451)) (.fork (leaf 92484965266054652776169490) (leaf 92487031319406406334308386))))) (.fork (.fork (.fork (leaf 92487031301390908245950482) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 102816485367955)))) (.fork (.fork (leaf 133603213615283) (.fork (leaf 133602810945683) (leaf 102816619585683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163411)) (.fork (leaf 133603213598867) (leaf 6863008549520194945170)))))) (.fork (.fork (.fork (.fork (leaf 8929061901273753084066) (.fork (leaf 8929043885775664726162) (leaf 8929061900174174208146))) (.fork (leaf 8929061901273685835922) (.fork (leaf 1482805) (leaf 33538930286643)))) (.fork (.fork (leaf 31339638579237) (.fork (leaf 31339638579221) (leaf 64325255864371))) (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 64325524299827) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 64324987412517) (.fork (leaf 64324987412501) (leaf 33538930286629))) (.fork (.fork (leaf 33538930286613) (leaf 64325524332597)) (.fork (leaf 31339638464533) (leaf 64325255864357)))) (.fork (.fork (leaf 64325255864341) (.fork (leaf 33538661720085) (leaf 64325524299813))) (.fork (.fork (leaf 64325524299797) (leaf 64324987297813)) (.fork (leaf 103916265447603) (leaf 101716973740197))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716973740181) (.fork (leaf 134702591025331) (leaf 103915996995749))) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 99517816152213)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 103916265447589))) (.fork (.fork (leaf 103916265447573) (leaf 134702859493557)) (.fork (leaf 101716973625493) (leaf 134702591025317))))) (.fork (.fork (.fork (leaf 134702591025301) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 6936804533563976614036)))) (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 34638441930803)))))) (.fork (.fork (.fork (.fork (leaf 31339772796967) (.fork (leaf 31339772796951) (leaf 65424767508531))) (.fork (leaf 34638441930791) (.fork (leaf 34638441930775) (leaf 65425170178103)))) (.fork (.fork (leaf 31339772698647) (.fork (leaf 65424767508519) (leaf 65424767508503))) (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 65425170161715) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (.fork (leaf 65425170161703) (leaf 65425170161687)) (.fork (leaf 65424633159703) (leaf 105015777091763)))) (.fork (.fork (leaf 101717107957927) (.fork (leaf 101717107957911) (leaf 135802102669491))) (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 135802505339063) (leaf 101717107859607))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802102669479) (.fork (leaf 135802102669463) (leaf 105015642841255))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375)))) (.fork (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 105015642742935))) (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524279136297))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524279119897) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))) (.fork (leaf 94300641436780481776877608) (.fork (leaf 94300641436780481776877592) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 94300641436780481776779288) (.fork (leaf 94300641436780481642561560) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7084382990303170461848) (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008))) (.fork (leaf 9150418326558640242840) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976)))) (.fork (.fork (leaf 1531963) (.fork (leaf 34638710399027) (leaf 34638710399019))) (.fork (.fork (leaf 33539064487979) (leaf 33539064422427)) (.fork (leaf 67624059232299) (leaf 34638576115755))))) (.fork (.fork (.fork (leaf 32439015923739) (.fork (leaf 67623924949035) (leaf 105016045559987))) (.fork (leaf 105016045559979) (.fork (leaf 103916399648939) (leaf 103916399648923)))) (.fork (.fork (leaf 138001394393267) (.fork (leaf 103916399583387) (leaf 138001394393259))) (.fork (.fork (leaf 105015911276715) (leaf 105015911276699)) (.fork (leaf 138001528610995) (leaf 138001528610987)))))) (.fork (.fork (.fork (.fork (leaf 102816351084699) (.fork (leaf 138001260109995) (leaf 7010609527555859234970))) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 68723839311931))))) (.fork (.fork (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 68723570860061))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 95507501207548606221221916)))) (.fork (.fork (leaf 95509714830349899919687724) (.fork (leaf 95509714830349899919687708) (leaf 95509714830349899919622172))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 95509714830349899516968988)) (.fork (leaf 106115557187765) (leaf 106115557187757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557187741) (.fork (leaf 139101174472891) (leaf 103916399665325))) (.fork (leaf 103916399665309) (.fork (leaf 139100906021045) (leaf 103916399599773)))) (.fork (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139100905971869))))) (.fork (.fork (.fork (leaf 139100905906333) (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964))) (.fork (leaf 9298023808194401697948) (.fork (leaf 9298023808194401632412) (leaf 9298010295745849426076)))) (.fork (.fork (leaf 9298023808193998979228) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 34638576148511) (leaf 69823216705591)))) (.fork (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216672815) (leaf 69823216607263)) (.fork (leaf 96111964126363120197550110) (leaf 96114251527134608856891438))))) (.fork (.fork (.fork (leaf 96114251527134608856891422) (.fork (leaf 96114251527134608856825886) (leaf 96114251527134608588390430))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691405471)))) (.fork (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038))))) (.fork (.fork (.fork (leaf 9371810785588483047582) (.fork (leaf 9371806279240076607646) (leaf 1581121))) (.fork (.fork (leaf 35738356260921) (leaf 35738356260913)) (.fork (leaf 35738356260897) (leaf 70922862583869)))) (.fork (.fork (leaf 35738356228145) (.fork (leaf 35738356228129) (leaf 70922862583865))) (.fork (.fork (leaf 35738356162593) (leaf 70922862583857)) (.fork (leaf 70922862583841) (leaf 35738222010417)))))) (.fork (.fork (.fork (.fork (leaf 35738222010401) (.fork (leaf 70922862567481) (leaf 35738221944865))) (.fork (leaf 70922862567473) (.fork (leaf 70922862567457) (leaf 35737953509409)))) (.fork (.fork (leaf 70922862534705) (.fork (leaf 70922862534689) (leaf 70922862469153))) (.fork (.fork (leaf 106115691421881) (leaf 106115691421873)) (.fork (leaf 106115691421857) (leaf 141300197744829))))) (.fork (.fork (.fork (leaf 106115691389105) (.fork (leaf 106115691389089) (leaf 141300197744825))) (.fork (.fork (leaf 106115691323553) (leaf 141300197744817)) (.fork (leaf 141300197744801) (leaf 106115557171377)))) (.fork (.fork (leaf 106115557171361) (.fork (leaf 141300197728441) (leaf 106115557105825))) (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 106115288670369) (leaf 141300197695665))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141300197695649) (.fork (leaf 141300197630113) (leaf 7121298999747529801888))) (.fork (leaf 9445602264933595545776) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 46734412161093)) (.fork (leaf 117111747322053) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127008023060679) (.fork (leaf 72) (leaf 200))) (.fork (leaf 812120101089506725772311166984) (.fork (leaf 13490512069) (leaf 14027399367)))) (.fork (.fork (leaf 14564270279) (.fork (leaf 14564335817) (leaf 15638077641))) (.fork (.fork (leaf 14027399305) (leaf 15638143177)) (.fork (leaf 14564270217) (leaf 15638012041)))))) (.fork (.fork (.fork (.fork (leaf 70125667467947571360071816) (.fork (leaf 120410416455883) (leaf 129207314768011))) (.fork (leaf 1679437) (.fork (leaf 59928551710733) (leaf 59928820162573)))) (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 130306155323533))) (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 8707854109071898132676) (leaf 8117504253868195217548))))) (.fork (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 100949364644900102929465414))) (.fork (.fork (leaf 131405666967695) (leaf 131405532717199)) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 8191291231262545068174) (.fork (leaf 8781587041621250719886) (leaf 8781650092566125297806))) (.fork (.fork (leaf 8781650092566125265038) (leaf 53331750412361)) (.fork (leaf 44535388905489) (leaf 62127843385361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858317001) (.fork (leaf 114912858284177) (leaf 132505178579145))) (.fork (leaf 114912724066449) (.fork (leaf 132506252353737) (leaf 132505178546321)))) (.fork (.fork (leaf 50033618231379) (.fork (leaf 120410953392339) (leaf 1744981))) (.fork (.fork (leaf 64327403610133) (leaf 64327135043605)) (.fork (leaf 134704470319253) (leaf 134704738771093))))) (.fork (.fork (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 9003002018649834406084))) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 65426915254295))) (.fork (.fork (leaf 65426781003799) (leaf 65427317907479)) (.fork (leaf 65426780905495) (leaf 135804250415255)))))) (.fork (.fork (.fork (.fork (leaf 135804116164759) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 9076798002144061571270) (.fork (leaf 8191327264458147414166) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 9076770979996205891734) (.fork (leaf 9076798001593970114710) (leaf 66526426767385))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043081)) (.fork (leaf 119311441666201) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136903761928345) (leaf 90)) (.fork (leaf 218) (leaf 856691382891383663476418887706)))) (.fork (.fork (leaf 14967087323) (.fork (leaf 16846135515) (leaf 14832853147))) (.fork (.fork (leaf 16846151899) (leaf 14967070875)) (.fork (leaf 14698569883) (leaf 14698504347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846119067) (.fork (leaf 75566055071195379099320474) (leaf 51133398294605))) (.fork (leaf 68725718605909) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766861))) (.fork (.fork (leaf 121510733389981) (leaf 139103053766813)) (.fork (leaf 69825364451415) (leaf 123710025195735))))) (.fork (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202699612375))) (.fork (leaf 122610245099679) (.fork (leaf 140202699612367) (leaf 122610245034143)))) (.fork (.fork (leaf 140202699612319) (.fork (leaf 1843297) (leaf 70925010329633))) (.fork (.fork (leaf 70925010313249) (leaf 70925010280481)) (.fork (leaf 70925010214945) (leaf 106390194929471083827036192)))))) (.fork (.fork (.fork (.fork (leaf 141302345490593) (.fork (leaf 141302345474209) (leaf 141302345441441))) (.fork (leaf 141302345375905) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)))) (.fork (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 16309313731)))) (.fork (.fork (leaf 73148646198864834995962018) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365607)) (.fork (leaf 65427854876711) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 9076870068535266164902) (leaf 66528037642313))) (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 61030211084387))) (.fork (.fork (leaf 59930565173323) (leaf 59930565173291)) (.fork (leaf 61030076801067) (leaf 58830516477995)))) (.fork (.fork (leaf 131407546245347) (.fork (leaf 130307900334251) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728683) (leaf 129207851638955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 62129722712109) (leaf 68727060930637))) (.fork (leaf 62129722466349) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623630434348) (leaf 110016824868412175078228012))) (.fork (.fork (leaf 110016824881924623227781164) (leaf 139104396091597)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929871)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 110621361578709332567834670)) (.fork (leaf 110621361578709332299202606) (leaf 140203907735759)))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (leaf 9372026984762366017710) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)))) (.fork (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 70926084202605))) (.fork (.fork (leaf 62129856946225) (leaf 70926084202545)) (.fork (leaf 70926084186161) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 141303419363565) (.fork (leaf 132507192107185) (leaf 132507192074417))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 132507191877809) (leaf 132507057856689)))) (.fork (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 132507057660081))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 1990771))) (.fork (leaf 65428794531939) (.fork (leaf 64329148555315) (leaf 65428660183091)))) (.fork (.fork (leaf 135806129692899) (.fork (leaf 134706483716275) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344083) (leaf 135805995344051)) (.fork (leaf 138005018599603) (leaf 133605898215603))))) (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300565)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 112434676557187076642734132)) (.fork (leaf 139104664576181) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (.fork (leaf 9298276040563618513108) (leaf 9298276040563618513076))) (.fork (leaf 9298276040563618382004) (.fork (leaf 9150688575524852891828) (leaf 9298262528114529304756)))) (.fork (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672183))) (.fork (.fork (leaf 140204310421687) (leaf 9372063017957968363734)) (.fork (leaf 9372063017957968363702) (leaf 9372063017957968232630)))) (.fork (.fork (leaf 9150697582724241866934) (.fork (leaf 9372063017957162926262) (leaf 9372058511608756486326))) (.fork (.fork (leaf 2039929) (leaf 70926621139061)) (.fork (leaf 66528440393833) (leaf 66528440393817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440393785) (.fork (leaf 70926621139001) (leaf 66528440295481))) (.fork (leaf 70926621122617) (.fork (leaf 113643749955258445950943320) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956300021) (.fork (leaf 136905775554745) (leaf 141303956299993))) (.fork (.fork (leaf 141303956299961) (leaf 136905775456441)) (.fork (leaf 136905775325369) (leaf 141303956283625))))) (.fork (.fork (.fork (leaf 141303956283609) (.fork (leaf 141303956283577) (leaf 136905641107641))) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 140204713140443) (leaf 139105067032763)) (.fork (leaf 140204578660539) (leaf 138005018534075)))))) (.fork (.fork (.fork (.fork (leaf 138004481663163) (.fork (leaf 2072701) (leaf 70926889558125))) (.fork (leaf 70926889558077) (.fork (leaf 70926889492541) (leaf 68727329366077)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 141304224719085) (leaf 141304224719037))) (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 139104664527037))))) (.fork (.fork (.fork (leaf 139104664395965) (.fork (leaf 139104127525053) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (leaf 70927023792239) (.fork (leaf 70927023792191) (leaf 70927023726655))) (.fork (.fork (leaf 69826975227967) (leaf 115457138711704186097745982)) (.fork (leaf 141304358953199) (leaf 141304358953183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358953151) (.fork (leaf 141304358887615) (leaf 141304358756543))) (.fork (leaf 140204310388927) (.fork (leaf 140204310257855) (leaf 9445881521099734106334)))) (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 116061638510497148659695680))) (.fork (leaf 116061638510497148659564608) (.fork (leaf 141304359002361) (leaf 141304359002353)))) (.fork (.fork (leaf 141304359002337) (.fork (leaf 141304359002305) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904033)) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751857) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))) (.fork (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (leaf 3293443) (.fork (leaf 3318163) (leaf 3350935)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3383707))) (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3244301) (leaf 3293453))))) (.fork (.fork (.fork (leaf 3162383) (.fork (leaf 3211535) (leaf 3244303))) (.fork (leaf 3293455) (.fork (leaf 3490065) (leaf 3178773)))) (.fork (.fork (leaf 3195157) (.fork (leaf 3227925) (leaf 3277077))) (.fork (.fork (leaf 3293461) (leaf 3162391)) (.fork (leaf 3211543) (leaf 3227927)))))) (.fork (.fork (.fork (.fork (leaf 3277079) (.fork (leaf 3293463) (leaf 3490073))) (.fork (leaf 3178785) (.fork (leaf 3211553) (leaf 3178789)))) (.fork (.fork (leaf 3195173) (.fork (leaf 3227941) (leaf 3260709))) (.fork (.fork (leaf 3326245) (leaf 3162407)) (.fork (leaf 3211559) (leaf 3227943))))) (.fork (.fork (.fork (leaf 3260711) (.fork (leaf 3162411) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3260715)) (.fork (leaf 3326251) (leaf 3178801)))) (.fork (.fork (leaf 3211569) (.fork (leaf 3244337) (leaf 3260721))) (.fork (.fork (leaf 3162419) (leaf 3195187)) (.fork (leaf 3227955) (leaf 3277107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3178809) (.fork (leaf 3211577) (leaf 3227961))) (.fork (leaf 3326265) (.fork (leaf 3178813) (leaf 3195197)))) (.fork (.fork (leaf 3244349) (.fork (leaf 3277117) (leaf 3162431))) (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3277119) (leaf 3375433))))) (.fork (.fork (.fork (leaf 3408201) (.fork (leaf 3424585) (leaf 3391821))) (.fork (leaf 3359055) (.fork (leaf 3359067) (leaf 3391835)))) (.fork (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3440993))) (.fork (.fork (leaf 3514795) (leaf 3162467)) (.fork (leaf 3195235) (leaf 3228003)))))) (.fork (.fork (.fork (.fork (leaf 3260771) (.fork (leaf 3309923) (leaf 3342691))) (.fork (leaf 3178861) (.fork (leaf 3195245) (leaf 3244397)))) (.fork (.fork (leaf 3309933) (.fork (leaf 3342701) (leaf 3162479))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3309935) (.fork (leaf 3506545) (leaf 3178869))) (.fork (.fork (leaf 3195253) (leaf 3228021)) (.fork (leaf 3277173) (leaf 3309941)))) (.fork (.fork (leaf 3342709) (.fork (leaf 3162487) (leaf 3211639))) (.fork (.fork (leaf 3228023) (leaf 3252619)) (.fork (leaf 3277175) (leaf 3309943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3342711) (.fork (leaf 3506553) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3416479) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (.fork (leaf 3178881) (leaf 3211649))) (.fork (.fork (leaf 3244417) (leaf 3277185)) (.fork (leaf 878297594512916496) (leaf 819734301515366416))))) (.fork (.fork (.fork (leaf 864770297789153296) (.fork (leaf 1008885487811190800) (leaf 1143993478645571600))) (.fork (leaf 810731499300347928) (.fork (leaf 810731500307120152) (leaf 864774695835664408)))) (.fork (.fork (leaf 1008889885857701912) (.fork (leaf 1080947480969371672) (leaf 1134990677303123992))) (.fork (.fork (leaf 878297595318222876) (leaf 864776894858919964)) (.fork (leaf 1008892084880957468) (leaf 810734798842003486)))))) (.fork (.fork (.fork (.fork (leaf 864777994370547742) (.fork (leaf 878307491057238046) (leaf 878296496611885096))) (.fork (leaf 783718705078321192) (.fork (leaf 783718698635870248) (leaf 878300894658461736)))) (.fork (.fork (leaf 819747495654899752) (.fork (leaf 878304193193394216) (leaf 783720896249823267))) (.fork (.fork (leaf 783720904101576748) (leaf 783720897659125804)) (.fork (leaf 878297596391964716) (leaf 810742494416699427))))) (.fork (.fork (.fork (leaf 810742501865848876) (.fork (leaf 810742495423397932) (leaf 878300894926897196))) (.fork (.fork (leaf 819749701120606252) (leaf 819749694678155308)) (.fork (leaf 878301994438541356) (leaf 837764099630121004)))) (.fork (.fork (leaf 837764093187670060) (.fork (leaf 864785690951942188) (leaf 878307491996762156))) (.fork (.fork (leaf 1080958476085649452) (leaf 1116987273641295907)) (.fork (leaf 810743593928343587) (leaf 810743601377476654))))))) (.fork (.fork (.fork (.fork (.fork (leaf 810743594935025710) (.fork (leaf 878300895061114926) (leaf 819750794189783086))) (.fork (leaf 878301994572759086) (.fork (leaf 837765199141748782) (leaf 837765192699297838)))) (.fork (.fork (leaf 864786796906020910) (.fork (leaf 864786790463569966) (leaf 878307492130979886))) (.fork (.fork (leaf 1080959579020197934) (leaf 1080971124630487086)) (.fork (leaf 1144009973803499566) (leaf 1144009971319988270))))) (.fork (.fork (.fork (leaf 819754099167117364) (.fork (leaf 819754092724666420) (leaf 878301994975412276))) (.fork (leaf 837768491234181172) (.fork (leaf 878304193998700596) (leaf 864790088998453300)))) (.fork (.fork (leaf 878307492533633076) (.fork (leaf 1080962874132160564) (leaf 1116991671687872547))) (.fork (.fork (leaf 1116999922052169780) (leaf 1135014320561684532)) (.fork (leaf 1144013269854871604) (leaf 837769590745808950)))))) (.fork (.fork (.fork (.fork (leaf 864791188510081078) (.fork (leaf 878307492667850806) (leaf 954863182198366262))) (.fork (leaf 1008906378532118582) (.fork (leaf 1080963973643788342) (leaf 1116999922186387510)))) (.fork (.fork (leaf 1144021519950659638) (.fork (leaf 1008911876090257472) (leaf 1080969471201927232))) (.fork (.fork (leaf 1080971125838446656) (leaf 1116999922857476160)) (.fork (leaf 1135012667535679552) (leaf 1135014321366990912))))) (.fork (.fork (.fork (leaf 1144019866924638272) (.fork (leaf 1144021520621748288) (leaf 1080987063388209219))) (.fork (.fork (leaf 1117015860944044099) (leaf 1135030259721961539)) (.fork (leaf 1144037459110920259) (leaf 1117024657037197379)))) (.fork (.fork (leaf 6641512492847125954576) (.fork (leaf 6715299469142098378768) (leaf 6420241635954756255760))) (.fork (.fork (leaf 6641602564839673528336) (leaf 6715389541134645952528)) (.fork (leaf 7084324422609508073488) (leaf 6641611572038928285712))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6715398548333900709904) (.fork (leaf 6862972500923845558288) (leaf 7084333429808762830864))) (.fork (leaf 6715425569931664982032) (.fork (leaf 7084360451406527102992) (leaf 9150395787665754980368)))) (.fork (.fork (leaf 6863008529720864587792) (.fork (leaf 9298023783451228373008) (leaf 6346382606463792283672))) (.fork (.fork (leaf 6641539518842936737816) (leaf 6715326495137909162008)) (.fork (leaf 6346436649659320827928) (leaf 6420223625954293252120))))) (.fork (.fork (.fork (leaf 6641584554839210524696) (.fork (leaf 6715371531134182948888) (leaf 6420241640352802766872))) (.fork (leaf 6641602569237720039448) (.fork (leaf 6715389545532692463640) (leaf 7084324427007554584600)))) (.fork (.fork (leaf 6641611576436974796824) (.fork (leaf 6715398552731947221016) (leaf 7084333434206809341976))) (.fork (.fork (leaf 9150368770466037219352) (leaf 6715425574329711493144)) (.fork (leaf 6862999526919656341528) (leaf 7084360455804573614104)))))) (.fork (.fork (.fork (.fork (leaf 7822230218754297856024) (.fork (leaf 9150395792063801491480) (leaf 9297969744653746339864))) (.fork (leaf 9371756720948718764056) (.fork (leaf 6863008534118911098904) (leaf 7084369463003828371480)))) (.fork (.fork (leaf 9150404799263056248856) (.fork (leaf 9371765728147973521432) (leaf 9298023787849274884120))) (.fork (.fork (leaf 6641539521041959993372) (leaf 7084261378811794538524)) (.fork (leaf 6346436651858344083484) (leaf 6641584557038233780252))))) (.fork (.fork (.fork (leaf 6420241642551826022428) (.fork (leaf 6641602571436743295004) (leaf 6715389547731715719196))) (.fork (.fork (leaf 6641611578635998052380) (leaf 6715398554930970476572)) (.fork (leaf 6862972507520915324956) (leaf 7084333436405832597532)))) (.fork (.fork (leaf 6715425576528734748700) (.fork (leaf 7084360458003596869660) (leaf 9150395794262824747036))) (.fork (.fork (leaf 6863008536317934354460) (leaf 7084369465202851627036)) (.fork (leaf 6346436652957855711262) (leaf 6420223629252828135454))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6641584558137745408030) (.fork (leaf 6420241643651337650206) (leaf 6641602572536254922782))) (.fork (leaf 6715389548831227346974) (.fork (leaf 6862963501421172195358) (leaf 7084324430306089467934)))) (.fork (.fork (leaf 6641611579735509680158) (.fork (leaf 6715398556030482104350) (leaf 7084333437505344225310))) (.fork (.fork (leaf 6715425577628246376478) (leaf 6862999530218191224862)) (.fork (leaf 7084360459103108497438) (leaf 7600869293167915466782))))) (.fork (.fork (.fork (leaf 8264952079822667284510) (.fork (leaf 8855247890182446678046) (leaf 9150395795362336374814))) (.fork (leaf 9297969747952281223198) (.fork (leaf 9371756724247253647390) (leaf 6863008537417445982238)))) (.fork (.fork (leaf 6420241649148895789096) (.fork (leaf 6641602578033813061672) (leaf 6715389554328785485864))) (.fork (.fork (leaf 6862963506918730334248) (leaf 7084324435803647606824)) (.fork (leaf 9371720700947792756776) (leaf 6641611585233067819048)))))) (.fork (.fork (.fork (.fork (leaf 6715398561528040243240) (.fork (leaf 6862972514117985091624) (leaf 7084333443002902364200))) (.fork (leaf 9371729708147047514152) (.fork (leaf 6715425583125804515368) (leaf 6862999535715749363752)))) (.fork (.fork (leaf 7084360464600666636328) (.fork (leaf 7822230227550390878248) (leaf 9150395800859894513704))) (.fork (.fork (leaf 9371756729744811786280) (leaf 6863008542915004121128)) (.fork (leaf 7084369471799921393704) (leaf 8855256902879259574312))))) (.fork (.fork (.fork (leaf 9150404808059149271080) (.fork (leaf 9371765736944066543656) (leaf 7084387486198430908456))) (.fork (.fork (leaf 9298275998224501112872) (leaf 9372080988917983051816)) (.fork (leaf 6641611587432091074604) (leaf 6715398563727063498796)))) (.fork (.fork (leaf 6862972516317008347180) (.fork (leaf 7084333445201925619756) (leaf 7895990184446622285868))) (.fork (.fork (leaf 8264925065921484406828) (leaf 8855220876281263800364)) (.fork (leaf 9150368781461153497132) (leaf 9297942734051098345516)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9371729710346070769708) (.fork (leaf 6715425585324827770924) (leaf 6862999537914772619308))) (.fork (leaf 7084360466799689891884) (.fork (leaf 7822230229749414133804) (leaf 8855247897879028072492)))) (.fork (.fork (leaf 9150395803058917769260) (.fork (leaf 9297969755648862617644) (leaf 9371756731943835041836))) (.fork (.fork (leaf 6863008545114027376684) (leaf 7084369473998944649260)) (.fork (leaf 8264961094718503436332) (leaf 8855256905078282829868))))) (.fork (.fork (.fork (leaf 9150404810258172526636) (.fork (leaf 9297978762848117375020) (leaf 9371765739143089799212))) (.fork (leaf 7084387488397454164012) (.fork (leaf 9371783753541599313964) (leaf 7600923344060025405484)))) (.fork (.fork (leaf 7822284272944942678060) (.fork (leaf 8855301941074556616748) (leaf 9150449846254446313516))) (.fork (.fork (leaf 9371810775139363586092) (leaf 6715425586424339398702)) (.fork (leaf 6862999539014284247086) (leaf 7084360467899201519662)))))) (.fork (.fork (.fork (.fork (leaf 7527082325669036064814) (.fork (leaf 8264952088618760306734) (leaf 8855247898978539700270))) (.fork (leaf 9150395804158429397038) (.fork (leaf 9297969756748374245422) (leaf 9371756733043346669614)))) (.fork (.fork (leaf 6863008546213539004462) (.fork (leaf 7084369475098456277038) (leaf 7527091332868290822190))) (.fork (.fork (leaf 8264961095818015064110) (leaf 8855256906177794457646)) (.fork (leaf 9150404811357684154414) (leaf 9297978763947629002798))))) (.fork (.fork (.fork (leaf 9371765740242601426990) (.fork (leaf 7084387489496965791790) (leaf 8855274920576303972398))) (.fork (.fork (leaf 9297996778346138517550) (leaf 7600923345159537033262)) (.fork (leaf 7822284274044454305838) (leaf 7896071250339426730030)))) (.fork (.fork (leaf 8855301942174068244526) (.fork (leaf 9150449847353957941294) (leaf 9298023799943902789678))) (.fork (.fork (leaf 9371810776238875213870) (leaf 9372062977818008420398)) (.fork (leaf 6863008549512073887796) (leaf 7084369478396991160372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7527091336166825705524) (.fork (leaf 8264961099116549947444) (leaf 8855256909476329340980))) (.fork (leaf 9150404814656219037748) (.fork (leaf 9297978767246163886132) (leaf 9371765743541136310324)))) (.fork (.fork (leaf 7084387492795500675124) (.fork (leaf 7896044232040197341236) (leaf 8855274923874838855732))) (.fork (.fork (leaf 9150422829054728552500) (leaf 7527136372163099492404)) (.fork (leaf 7896071253637961613364) (leaf 8855301945472603127860))))) (.fork (.fork (.fork (leaf 9150449850652492824628) (.fork (leaf 9298023803242437673012) (leaf 9371810779537410097204))) (.fork (.fork (leaf 9371873829932193398836) (leaf 9150593965840568942644)) (.fork (leaf 9371954894725486215220) (leaf 9298276004821570879540)))) (.fork (.fork (leaf 9372062981116543303732) (.fork (leaf 9372080995515052818484) (leaf 7084387493895012302902))) (.fork (.fork (leaf 8855274924974350483510) (leaf 9150422830154240180278)) (.fork (leaf 9297996782744185028662) (leaf 9371783759039157452854)))))) (.fork (.fork (.fork (.fork (leaf 7600923349557583544374) (.fork (leaf 7822284278442500816950) (leaf 8855301946572114755638))) (.fork (leaf 9150449851752004452406) (.fork (leaf 9298023804341949300790) (leaf 9298276005921082507318)))) (.fork (.fork (leaf 9150449853951027707962) (.fork (leaf 9298113881832055013440) (leaf 9372081002112122585152))) (.fork (.fork (leaf 1146892) (leaf 1163278)) (.fork (leaf 1212436) (leaf 1228822))))) (.fork (.fork (.fork (leaf 1310752) (.fork (leaf 1343524) (leaf 1359910))) (.fork (.fork (leaf 1392682) (leaf 1441840)) (.fork (leaf 1458226) (leaf 1507384)))) (.fork (.fork (leaf 1540156) (.fork (leaf 1556542) (leaf 1933420))) (.fork (.fork (leaf 1949806) (leaf 1998964)) (.fork (leaf 2015350) (leaf 2097280))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem exactSeed (f : Nat → Bool) : Claims f s0 ↔ Cert112247.Roots f := Iff.rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem start {f : Nat → Bool} (c : Cert112247.Roots f) : Good f s0 := init ((exactSeed f).mpr c)
def a0 : List Nat := [1879214080,2952955905,5100439554,9395406851,17985341444,2953021445,5100636166,2555188035206958122131335022599,36243146760,39464372234,37316954123,39464437772,52349339661,39464568846,52349732879,234555518615963271040206864,46182978193425,81367350282258,81369497765907,310099059050516,327692318836757,362876690925590,85768081213464,367275274373145,94561490012186,314498179500059,340886458566684,376070830655517,376071367526430,50583172646943,112155823802400,112156360673313,340888606312482,393665164445731,393665701316644,393666775058469,464041961687078,58257344559,62549952560,280502669871783687831685169,530020714317874,477245765093427,547615046142004,67382380597,486039173892151,560810798319672,490437757339705,27652163642,28725905467,30873389116,27114178621,28725971006,30873454655,30873585728,3505984024444309669313946650689,62016096322,63089838147,65237321796,63089903685,65237518407,63088724040,292594584795459331124430921,239720648050763,257312834095180,538824324319309,521229988694094,538822174738511,503629212715088,244119231498321,261711417542738,543222907766867,525628572141652,543220758186069,512433895802966,244120844339287,239722258860120,244120305371225,525630184982618,521231599503451,525629646014556,552017925081181,261715178129502,257316592650335,261714639161440,543224518772833,556420267083875,560818313594980,552017925605477,353022425987294463746279530,202051661828731119609428141756334213228,2377131419184566610148530260079,36158626923176451999867,23692280998384141451974216397162626,3862443047057118653405671360663,29694695637512498611782542853343394,3441134989209962659,103894124712,80271804585,3116853809968973995,31642272360835463559853892797794482,282914322756426450675861683,282914322576040541612574904,33650085875543639951555,275661653102068305696819397,371671710271687,411260035107016,9933261001,10470131914,11543873739,13691357388,44297193677,44834064590,45907806416,48055290065,52888176851,53425047765,3188929005054462166,3188928996192946391,275662391278311355369785566,198069170712633038203964258041693931744,198070144347661220324365094587392788707,3369086163080251621,27599553819366906824935,3116867004108507369,2258220262213422608950779807994,35863695177577019148542,26714110068639107090690,228513545957147322876332292,14767377028239172534301662793304326,124297422713736307454894760349428812055,296213392143832121478351128,35273201455162630572395,24795432795888016623981,4634826301405064603541579149301326400303777555611099007347,23690844842848729084210849460062580,30181503189442594663347047697615221,21743347263049597364352637181495672,30181414054132545845193605859903865,3684386425277847604003574778238,1720579315691380703708760777766693524375947,230930955270861966878607759,360275980850921449468627346,3405132581545380243,27894845839734872443286,2951458222173887030779429882267,276870874177907632082454940,223677842948939959867378086,369958605244274602220816814,36454207422440534149554,22392384386087061391557792362826165,2891959712359624566314975529399,1891782757916106566098951571896,36454207422440264632763,1891782757767938138358462253501,2892056445462233627315085052356,1891782757766514992072603666886,4030870601101310905871175322056,30182612527588821389443590468012495,279287545297582564763142612,27599409717371359431128,15497533869241097130536054678817245,8341458836447046971972722685265815920653273598,292586614883140016191277567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 2048 (Replay.Compact.unpack 512 2048 469573894669314143152790883812637211875204187051780892365858886574876694889087930328634545035172554025674715420039577386676744000564871410974379804813549189397202906637631564836398547044154950656748406163296422071604923941651043611697093995615090641576073513486826117962108827516488708985830539970649581101452699763736746902963267515898034607472252740365924427234266525539728596862474312136044852512904400570872582997515531411173923315507010658429609993158299910942837901557561502032552960108126542006615498569536861132203443140669418722797906748176919037805694376236633365416856832814881883724710659405655105774401282280365865241674927333064594794089800312112445772241750522889082932078905277519803785862124719410528359971327776198369490940605617442834911241428167850240918276110438088574283542783322156549985910519926719443213347077818109763678714232012203498278703850721714651576919213304635986344568579756181127243945192495872621858614245131619997592543439998403948758678170669088904503352489597747085535681140737242266052933264523600130543614467681301350396639900951379544205617510111157107596629195475780772306022612065486383774330337535856085880146110607351670124506747753719804141049322165550846721026443123482223984858887753467744443485817067581217738106916249398301491712791306721429567633876519588659509985396532309673585973073601737476835471149519967824195122284077155336191863877367551186674259863860045767942368087713472077473255480393377528906239040834730359329299920391055134241854277823604357120180087748604730565190462093814335205954433777907693228886006594445258302959346067840169590209066191832903012951239448685110344008833655778776976274813011992431253946476712994484680330635781397915424784434944969229888210338909139348459194421213031238796673787892952804397622708854734073996222693874869274229690779964708715427286219453733110304972370985849850531785767331267900181617250006323172830667770496680289724536031089116074829207019971852710566934981613381409434482826724404883026555756957521287286372503837468760494225694726787695541750595329005899134106246347643096192876115023485540104435480873921026675445589910682497835360696323971239097265844741491698343208667420711863343194752171162441799552254976574294044095385388230911741262218351528875176451242604981098688272601998460131409963350110520994128952074702370864826230818964944593314610947274218831324721094864764905686543599780712846302016272925072881511213406120583535155157377639099905599539980922828385629497286821510541159534495292171261330785779879283788973419450317971171857801176063904175883382746289254507037335273826015704026124909238166173629786771440075544577470858579432550612267803845292607509954694570076718787780272708022057352742927180116836155264059614798231818327935583630147073803831733513431629371706782230030804139701904198851087589983510514567284240264673020495570973659774949427050610105240562582237497762129036159294664840860798447336571821396314909337934475841896590912014140275237724557937132254796902763484251576440415262944950974192478646694907032111670579285205928754942134969711418879701004545647564332623733166821020476794244091330184541219896354289520351946057074658569675177483652190867668452664547495309724296083815829417974395782536563776718524744706580502003393286014937315995941300588825839627094593644756582593729339309123163139283411554232404802520969863759676341280688127457830355926306242783609934277337544684941856398173973327739476616586059466624496063809821059801367447737099727405058)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4431667392422840847,26726662556385298023167232086209430543491327306797859758217274683858291231,2278040603535518486159859845664,18661589769828904792019052916050472,3441134990286850702,124297422644409238696410966932706200383,25638124582674842701772816926509947,26726082906013221368767145503427699625172312009493668598837777820740127743]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 2560 (Replay.Compact.unpack 512 2560 4093397408620353941187212500456135463593550719866387509703407263941619107347154958124145269450214457201759401320172285209277366768811757856820298314655380357146692651805676029672248955226031881922439043578730004038456037058761952944418868324327059194075025658234289720343909021938467773090980466535297218993739469589450752634220384592056652384926183810124422195550283154287996484098065515116993182086042838912124444256921221671604052313513523082799052049244891213083529366224573491294117734340421943292514008800279662245827077185273341462935681033182334161306126306905097020866699102943616485244279344934545887715685723019192819746891660024077896528105307291663674884148977986214482403918617697431354631821197636398272373722057254232375164217642598569863342947965691761670742487990740824397130028868632812543679067185269805807788714677075096110220115648366467197917397846783128865571626043549409108942543348421793751312706602766571705170308484347220707645988233261046340154380043895436638993508867743843129813473380244586873876402168356252824707775780353667122403727098145749034776911711305119213351088904438574417868609405157724843645912377864533765221346677416729616883776127234131056250643209713251968206822784468660844946446408828150927392133143212955712356490220164021556210610571515933466264390268235360428496493392634939198445871937387237255668449764570604731406186609799339516258560383512285008166366369442388648827017548999866807271643963141401673478375425595789943208346958444068220300447245553314672080359599022105661718115948099692071414937075682633326253458853037930495874708458754505137341535000393988812314358571984125977899958264451140270450246955559296494468013105271181591425628018528714917516522317570513263365737279596246284431803466618831212102089496383684728840958363059504617003882166224401232026639538772832755029643169115186483228993377811104585719046156075297759510326183884939394734800902681179023209960001953221363796452403792732051821013864333198792783499352385576690187624790471260408387460038550644918108090046942990538232238805686024733384483166431815167851572737350395162150255404625823417795697735429703064235945304099771718724829630647918964779358139478208632966279957681067197403907623486396212903571387520176715133748504102583306881285958321168084310665896259173469591690720924910089819023562988046854018528202440229154803600775524064826972341501807280000487192718679610476323126523775566362742275497014870916214091874668533666333731618802012154637300393385201749339252167897790043394932885329547139628890680703387430742181853888049701140540128132123797688772376585877922444451357166308294237420852792049785403016327723240736850014445878357697488321003278998153030844071866196073025801637902876818074674154130128534747048059020)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [103894912018,19878593782887844543892139315596330,307103613362438920287751212,367273122925617,288960132482140314886409266,288960132482140314886704179,220050180046373935871626293,103896484918,2278040604420962203898284674107,82419485899,14767377041536618391833933892750541,126956284363416246300750495557681089742,2961290400074291796367660092634,15173025216669340941214913073941779,207959149089050616482172187,207960183944218178509802787,516816371060007,207959148836844637155429764,124296530149014887715966047321485118973,24795342682114028146175]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 3072 (Replay.Compact.unpack 512 3072 47547514978622186392247987869141853917373731222804094428826456461961827328068754801048443609579077969692128322161605099612369323187046135853232059234428373319140108617303395488348435108047984305807317967107316375966154676245491757545837646614258703375444197434338546224989309944968692425084377040205158500911203689835350675441053433095500346957711299703606243099900054712946271589026621701548152661658201018354803129221398503649390079258844582234010653379033146774660514141013677814816944514531586006821609776087105864471180145733843394546628185449451790381689095248193713573274666061957106361305471993256840550261158667362834485872408537762301901436972498902111152469133846057849639734573550236689792222194386325374004413384849841998751795231257144301719532669779520207199000770112989168734178491884105151462380102343931184179205978801477414681973217311806492930660079642009535529467516676962411567401244509899991410683500710474884423236426561426146570879241306670885532072787523225084806469745212320823352798361176231365375989955564972922077010531142628610328556867626841871057512281308179814935155161623288296382004575979352914531710698414068205461575429595220349291390506806750885784536312886799539672445486664601196537265266191283320836717313600507625320775110084854990862268152075429157180444815749726025619024018030997760379220059758198890340644053034572331990335314557123264118657816775821277607819134475003013483350322335079227105496395433604156739822522347996103374023304843268774856638942680816829131934609063002338839775044071424199063070653915151411411197320716322791156606254919985571358707586892297138402609063472953641824458754301940006095145176626279479988923073519729033903577018454238681310962047640069079268140225295085792691932641067765506885009937577585920906606077124563902760419747137854801081665556011403322121920626315059524803194317085501174446364109460109127969991488424909162995682756423198793757150908075144179617570193388840603069431079152496809873713376062169993359023692480557089345201376523392128841514862970760705215537182158860366098767630050169241413667358465739474948569433554259794758406846469173887095032178109269793257077863632055942353033231111725422080706378332597851585513557703092620626391039680671628222145074346788513585422258098077019585132694675076960877472529997336003100623502588829773477765567103115984110647576290499710845791381008589772963034412612422754930948837968241220330331731615878346502859713888721206316390481524523906842497028455867753589138584394391597318581949220939751263130640772318620659790984731561793969945861519023210815024778016791755831343571102123518198062457788694585242918724288908286568505632722933984616104928119408494279413519030437356517916463832780524821408814004239094990610888503767848738250602955922550418944824381887234249737309790744423619985317638901076371734853663072256)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2278012795730910293515051666966,2278040603535518488360226197015,307103760972446709757709918,25638193851706012204892105660042897,15172876616716519730611387365494575,126955878705306145843223598863365902128,27156778182317624659762,82419289908,1802642611719504657723733511994,307746517075438068048160750141484758167332622473910254976402362239,1852165033203533194161694674819,8341458832459281835120520228974848969990639579,2951371163724209631208933756892,223676219635201969354117098,559766093221910406865763012369807398307522661232840687,2521051238953082158963791064776337920938679745127626282552655863779325,3852597556953064544481369722879]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 3584 (Replay.Compact.unpack 512 3584 1086803985253011436124122455139227218119871857841815411630084898726546872076127423095065128835652864916314689543750335416737114179332011072465964335446085699225744868540470568178725120469960450639293908703567451303719056896768732540307373145750265601060065324910497852629384657677769696856696224769059575050670567971889927546248635255695274110765994360714894537963622925091665872342350033211621044444484385674591646586273684509428390125025362089615186948796653644907221922823608275962079285014644934407168703793765355959821157365855406126588156420380961449757747424393354755026420057576609681835772167095325343473219969308712847316283021986761585831955250264493215791447545358375182535025741820124628769194604344915653524016974432877606720515835922541120818095153436372947453406043868991023660552030210966721982786279853782501335880860694808186848072559711288895576027470639433248617083955924980160467547130337066363644915947808272771214892328298029545211598453841413646145542601622897558393093062386715650834729717948151728523242053570403822948834800063176184051472071991023760127191135345237852238430875363107423301520818836731674918945539207839276864419422358904928130164999992168397421717711325517019297823590749810471204472839013656970891575561824243170630032052544529923816457151904186121456118783130996021282141694084450957169227054145248435277859257216375507832102220030957377865739782024947841772902709972673883421332932303510143947330232635968450016124720477071990479237609545138713111501739415318874363686844974040979452111008859007130486278933650833225830822983139513895506915911657452784078713943887009142376502687539693746886883883255911280171958531076572218878192045876002789795033026053793438031354980386263847781313192648573498368655407980118444559298880654898347104466989999552035545747491323486374254060676103955821537808815710091056854786687560926093867030365551931824937072432736941263286279511871282747902169587591417132339208059157230448680522600696975421459444367320234981890307349968031002673135088392244163275617449649419658791354832419762263633849351911798503418000171945678846190345596659683976799636189616943907215125341067866956527321893059319010031105346011004944787823243350924843826033005735370956126625510333386114144016333932912750421408162437957152894646735704135469327948722324251460721307662574420867995062077667940086580531524293958909208943854001284703678199604489733840470060748972708484542266156537300593720430617600305261234369121428078059101080453298375272967069304355608241598096426329803098514250665294996479834757850396931081254803781837417246063908458273012414708685770213046744617674718656609807976426060521271731746636851982216592336160866227308085934967350450867233154899999646658149146582069419826335367226076458350738179833276775020224390380001101934869402526684925)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [559783634052051238808660224119670850979222876407894213,112178591829898853212322599230878786327303667486928,15173015321628185179917885656764630,4585780454863289538888187402086723132097380866075574571315,559766091081022532259044423987498394654418489378509227,49217112425747402342027050358838570760817905153922765138137530,8341458829800501255672387856459156299058418173,2347365245440315856373932265983]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 4096 (Replay.Compact.unpack 512 4096 2213524553847316409285118290732160982850351202751071908288954217201929561407477103535539818385701650783153696780733217060662322978581660762829093143801832526472517221224801083947961074353772760972887269798958605728625884043885202947396717986503276936728579248588740274147178242082024992983482636474544430918024655428459107487598505816857159162753151482419181973756155743861318975500244737076022669068970217449958595516408730100093439019828247696555774181157762732596074172049015223130918462733002477608300565564371831037879335377484050101546009342163347412378850529145701419762415354383873839193803629835241419879126618293575194479202300125174683650486062733880986918703027708969261330681022754576689092355720473312814598686520342327787653673616997809129771364791972678223264763850700686803553495374140828895618683303579924627856281733322432185504590091733695699542625664811164219598050092547790022643829159529958582096286824358765759366472808769715640154618518970738413500774215167093918783087929416946460330676627605075077357034043590935712174059318333556001776691080694136609440894642335855306078758548060859965969737555881191087712802043909095438658594856471907757122316047107065521737302037854030974300499885543630349261045125606148646576146961635438838761008567165763924735954522966425351735418342936672500296912849857296111627227656908134544774958574348821962621904357282900129180718307607577078679962409589976214071134056623350473213344531408693541425209567124589536246853225820115281460127195432801897503956134875141980341856430005907320329329503041237576826604129157426959161410106289901701216356672366816411850646309852300476258663767286462412308739383308801289237667803587726272538121712109778639710432167970494120733556737574638222044271515789207301743223849792738046917082617785560093439986469774191057463561127059678656444288937624123314725121261838089978375774966968669538775130779269762718408862203657837011078212369856885594854492822893765722880194936461710582290684588851513941658288111057339069833966568066103798297226843748992423311920660341997435511799237889592962277282256120999824829718465810626945842954577803298368550343062899798102552115237089205027037565821284658919312897490605665731042970324486897730258635250753988570249193460792303705130199455149830326811182207954889932495559674365188968084251225019333126938981686672732132919346476478814340436297294790815246053653654124728636898896977805658115256934862819427096015576576080474947991027683773390865440864532259137455444691531541948510068512658480511834833693473033438927465457769543505305260469814314553879969819528411094626237108066620361801201528512205132687631966312270351096329202088510405573111670507546823174796942616401690155922634499302188870589358370524070260043465435934127699138726468749)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [571761005345387320947445656437506494464265298385211911,209164976972703107380679283,360268454363168795296699043,26713569817012052005659,8341442498239838430114068778957254700881318751,124293040514800550348497417961302299500,15172916230797776862780184137470905,1018243821607486715236198847189803822388217,1018238501043996406325109489166883171243003,111668701899984962000849021662011003903]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 4608 (Replay.Compact.unpack 512 4608 104987008042743696205345383920105779282844254404887846883462804086762898416330976976811498020329522082959900346408115377929997060214945071672638019926890358985185570947713908776190317075336476405525732038048299853675141746703774640995103383560750587836166917805156863121852947342617643598047402935567873780118321139532179822661987982805976908602680793284731711805738073652116303415410211444467648308306211735562964405383782612596923918893884083666199854433078851502433242148865245751261241087548727698611699696543377786582399295216925141358666224227617924597046244864198634891133018505633749541706135013388965700945604626434691062839156181061547398616837937427985834846185743164255560442383277146701196441376700711637410913397143615819561317481492816006900680063421406841558026237299261250963129512117330436267453085284856581947427493964268200593823672958112692014968162945141151745876296317446280571276770008558889053393021856412029638751711207612674466489593143970794512934580585763064828822370868146435745090604188681232247110163772305939385099059515338470190851566618629828025376716754881410556944955480671311797417805481335281043915262192307729038208204141741017864340344572881877572677780335728669141034057443012733287693698972298940229390277040744790071547385150945704447886425015746911380486630306650947031890783926919523969672175923758200562734142716271683312133386989044667131485487947566892697533101858732075482144548838595402486994150177723096530904013622163497887034774500918378280906825243948421321314345726933131302645817486734845383580568788683554422153471425265048638356010953254034757306679447222855994830501360692344530345345911180472725789216289282375871819493759283519208947903352234826830796100939774441391131984900723019768487313991325405744718057427925197256584597306211737693897583516031843941173639668457391989432090049016683032070705738994642517231062242637109547813890325275532826050857705027256898002403749279588838921451696269293436819542874261788851001050359390158861730074374674377463331203180711232889902210808230494597682209225316617070500160969362928085732988917151867833626063404630355520217953615284292198581584842552234689024893834003811241110282297590175630448812704801027701326987225263876056871262739715176495907758131368497594632470997678473347366849344675926433604281924102490601056071389244539751666562670495675542086794984950992073476116319413455705132783327422159960606262999689087759420644608426458542850554123451456811212121368675619955427041470659827286896090367304882410388891826941094458664723281317217499812756951705674029599521021970102532739523216259934933768888360343830922047071370464164627207825343782881285095989620257579065022490231735119235138819705164009680251827651834331287040327736257702120436097039797591008505200868975800146994357186731005)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4431662993302590465,15172936037838405428864582523458974,1018244486870521715010988806702841532159439,8341388046412556419519064532807012969986823634,367273122928083,1018243821282968161577772174449843330258394,307745311700256386453746955027517207613852007556064260858845500927]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 5120 (Replay.Compact.unpack 512 5120 2704458024490156887131600559323177380624958144782537737271007079866232001269548187277449534614060949207467193587925926130283275085608865394051185330032124751655102856295148985952224941660677362103133801362536936215164910684607726279558383996744499662199434902845839124298115531430453312787065556139614006645142874259344917567039998483026092110475696317735046298158666177573144091327348415175528677248073050494795670772469489826899933247247552602991732434253260048022420700796803863115017953776375537662400268272731584977932676511473599144374278919357192993280764749857334150684713902987647816319521589235374571430870349900112838154155044913668060524020005543329346329863851621800321592999344149646260348009209150865761532394287709517647734618800857247075580674494511431809728472774781278906634361054387343329632134836869953925430443824305372797687891042998106828655311165423073284193916050380879179211999264444589052852925632512822979353635220290279687349851881130526669858510694918619400846221565112499584334738785703559527034970550382590470107431784732277057613787001526410929862409331448617901758360008884143093559184421970773990159517522451698406038066909371117799316443434814782823683623545760717111506932339399260337857964620303006879471193351884043997278654023705861027528616303797588446272341310358081503859771769375807679812998391683890315751177419409733713369063204106288505031515110893786237780656837750276213245426614649135383479676380900213421172200191767695227730353427434027751966791751868458130684623141403043466311907451734306621892397139847711098805932100371586127058058155837729767661874483405162443083173296716938296246368419127586153181036596137727267917561267263849948709442729694546214151887528365571632184531942942700276581039420253223707580015017879060620617676186614248725901239917117680530622249191937020113268548942900624960190236861576429846305382455653839018274631140144310054958165014994338148383168034594132753296591907659977883803842125426136010906293301300401632653163408323952243015121881820001636158653051526783814058513759502782314060896292978264924003636478163149763096568176271201685448715132573046357494463861666367806420429970385378253362577819596972325210967884932582197966804452258520593493431444313547996926715041576612878358241112464642732906106561060698397849866307066804119175281511153247013324904443577582393998563186037622471385421835525401714072653744441049250737992588324497716912727375502896635354075092466513722819489789919874893572532941821731836672513085976953841707621199867057279128481866833270815036156709413441295433434719894925268652593792676153794559192014779741794482350086810714874128272055992096314999172769579357169332720603530281634896273101955706506442905152160811859068414131886805963328771944772513849162020930559451877092)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2367227898870283581151803348699,1852110631984480427225649420129,282914027590487050730018675,279287545297582563151648628,2733445359629768236274144417653,15173025233610978272515133928839033,26416620322444678731652,15173025233595040285635448876242832,1782847660350377739504138753943,21204685836808895898867390610855098519249188329777834110578193011881482156,3441161380711765933,66170709772938416085244086427067229724433006251960217472778264496150354040164581424786506891299067862,120363577031416419115701164026369141788695439496395892578271685844603886627559400211421183]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 5632 (Replay.Compact.unpack 512 5632 3818754100474609496719493573779175616933545870329373466839534082231097155446513527686530261337448611860482997861532607612274181454982184271733283970164220918144357398665215214310705156365143965578344205222213793015779344439989451154794726457246039903306032729261039380202640941701658600698646510604090542569654544856385242333852591283693053374163307486072264996335796943110666858429875327379629374596284772124593640212259351453128506052337170510935602058994832605458314961199906518533957783262975097324396054075759601793910748579689791753164654478094687944805805244550562691209581608778189355007725443063305849467278311292707182914673493247403339469600000949323786497935551206451475390317200782793776999630605188935534651491656576724215197524850168937800830149931989138877842930180894690110687032934873194896950800771842560164681295463707928376416779830202983580031594213034854956126063148738562866995124081474566355290010895978154424843336228346114742554402719454568926710691421413811995761071360428373678769542774359901467293316914494601100849361447688320890997043303340424438691221515442335425065622491703360187878605067173791576015332333750372120007355503246013389252641887143354737399457977035225679159578305681747049102612215022411787321460477666332251463570171567440742950155730331349617140599606503396574224828195247130405921419178773087931419334896492031925286182375077311536117714470926355919559253611391744666277980433043349904007747764966616995672874738134664488250403900738148373062246797820370983962415789830046361463679449988576896140559945941495738450249568992303480838000385773603483018067231921325775992432176854836081995576600902540699631764796025625977137020439829583502367240373583084340222657257280277233169875977213370511181329979203088274058841802526218765466231061141734200573720752875604726787188405482033836498297285552621162458613838085857784865102621559011657476337045895233267851223362221688800142162050669763321494131522154556815885894425599028509840510577353086972837573636775368104975059646241053497260169909766979883770879569656099305676695428660610255140868407625680724929566455055365265970486745462616905747717272444434812526959065647527486116310748011334915541355353900549632077446631655210356785255445284464059441742623197279991171919389477995286698455228424529487973651997023634666944422260880694163382777273618163428839046203191900221873090072667943677668048854486129628234245906138253222631479055725209089649493296028392220967828559745067351276011116290141970238261406627808946401489310198566130137329749285198031348731921386742858094087278884009879794300371277012039728095151376105240665408224053830863797136299014368877979099575923352065967325281216686033910230597815095594787006508587569028951052139629083861905994005682493364393514444767753277001912289021)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [120309657576943366124990812791091107973,1832371307289301222946079447188,210037171315316852419258598674800482456,1832371308765131038538693286144,124297341059079534127144637883929270639,106697960689907967269058781107749949126821034793328,106697960689935881300388890145843823289051516442993,106697960689935881300388899817840676016443619744114,94275196772600609619729213406148757244079442696563,126291426976608546315465194909813119356,1852175931837277621150189820292,559786557412181387911024099683063152677736622313642401,24178365565506962671382355717331362,2521054531368512870213726312591000011525879476172970849958824895781375]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 6144 (Replay.Compact.unpack 512 6144 424258509562432418030702121886088026176188246227092782112723969064266671597731645828148149841679151689739302081959425931471151225647069871819176464679649232172178562837901840329803620792708324816628164157606781415549534966669037175505394742427354206684702039529326440507133349994663830015806615737557174754711711708181543346466677161348605367316341077359551494949331274722495686033645494331432829151750349796220530193831333237910600170627075438071865292645575964519412644375206402438343786865511679777580678325131950516720881632194171711335469062739292599396936450105841530495747115039585333790937350582788114401906066524705333718494370206988910049795912862492880389871226831706077769680157821068597259136871503848838024065887746094580433807360416157602745130958742868724824929965248350001477996954359247598907520521026522671251521748474697351292952797963576665938404852077399526068830898483966372802294046831132378542855707093196824369438890164345628125050788502736564671430477672953781059804444469061277041628590364614162980533562435493725788035014033079238110667801561375650189960339780893357064990134575043535905740476203749602550361162039810357593746065244303075207878826397063891196726757836286578011278109962918827712542486920852286863727342151648824625345684549233560859566444691102726336597660151762049269895714842315114813717558380541431476828842791589539410978844445497521772782611963789220500486565842967054356328327603733413836918153764903143083879283352619050383472867567442410120460436496349767560351244080231873892525379560241719201820456408213908549420182743304482321144965321219606191207483124954817605201536998625801994880563968484686355327485917081151911953653012043397297714305128426498842228499882106377974030973498672149244659134301823990968634695301145483966614793399429350753186202253073282030794924137852827787570136291370641795431492574838561164605938839632606293970289608653520419970508345474301752545331139683596228218665380412555880519949425698653996440932105782711879072070406222906353793525376092619663048377432292345516552637314929804272872989020086175737847677183527949923210232140545594097340496884852275141370563515335245477543849951726443267681966260864518875920731325072150670730647460522497951953482707519270820969703837942126726990227355800931791625601645970528807920334291031092896097787124792306130116373243522754315377741440908577342087332964897307096079742810561700228186033708646547726867835561105410282426805860215732934570633650191496284112165592082527610613544228090297073292732023072063756719054028533246451155027351029781457189385961370448426694409281251020587731781485067603794685583052379479294355737117044325273979723931877165857726664423145770892605915257569993998743734910600918739799820353297562531255888610672743605413333103821367148127765486312159710807200)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [198069738620227670506899512073474480942,124297341554337757239896515584564075411,120974352724275234079134075045812837272,106697960896844840352264689509920240869937865235402,275660472618762708097342415,124297341465206074411349135791827131359,124297341059085579199108683986907896801,4585603817039476535459846704450281497785480426820504591339,15497543784851700879976232361860077,223463751885970404752320849832713467754673653599447445048720089316117826706431]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 6656 (Replay.Compact.unpack 512 6656 70684288255327034334279619121871778789641988052108024602573778491311967837826257522431664105636210554192111032814711779852227018876599759307795598955200851032884067581841310061121798343621631325769072917712224133720082309217885318792484527430705228787375302246168857990581691822248214011331199271129914520823879040384492832376486937230643473276389752526873129214356291639505679130049865673734812520684081184562965264778010788368462395372085623707937607330219788063283527391796104064669195156635756248533352211193180442941507427783982014868780853524659492413694656846002975725171012644858421335709766225729841333557977575151182756574322066081826762062874780701858331556183954746646092405894158422810284521826560782032551709984746241212262014850455573187734722832778304289212526619111469897067957106592918192553645165677328440686166642897992750203648249882602852020732879889150664731483956184747796175133576131731594467344679124277755426509397388249039188879916224329668743889804229480488561188112527878809902175490665688791215552425499191840743823910546071398833396096422678789176720723231930966942820320654875745611507854237504227726243593160149927641463067171872405281578474861833650244889864284060406585999164296401760382857279504964110697603500154060829195391779436893288517987137955144607374639175936042159361444304661127211518974253280770500594911798920286654854981381500415418240752826890644043530956831042220021888134614050426284376148649474940475295868141595269950435631220592022955844339976382842496561307809899923464297708696537152209540464912376188851594931541686628053262531977885896732949063692969129226970744366850353085413791712522775331116865225681700252614465314426211844902609578689040220590463192569581787043653851342851608188609827195403084199934053072466458213687796478502009737211275749071254996381810080223316175477598138995723711838823630288626882419863571040172942764449632456247759477889708919892716729177831920927944847021627582857824205783054049244145717361342321529979504235328953819663051023830036969982623987716235132984752589184319290637275811263247692346614021751323484136434389991238943276069816591159425570874993214508862198550959646031147676055457144543207466169016326345734154805176798334970281363581572586652212954174027643738566496463833780229830711881483191935680720582788173891326597432647460373244382036222601989344353590228796224432198673465212525980765237262988372195670134893245971775240545598313610212920967654225253422953330592919680251385677597962333734447346353082745601422515365064699463677097979546599795281302238769669581266379751227612707313347806945148987163652724353702202104826646267639659847512389243136093997795248550093076114116495948303892242168357578294304070057503866034459135861096827618889519128662631982441649671933)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1852110631984480486601693535553,1852110631984480453616344702274,1891796056100122562314287652172,1852110631984516526393828777325,141408624576516911576396295884761670843649432690030,15172490303261936056279167620554102,126291913823752788737646839633621228927,15172490300844084417067501457186186,1852110631984516526393828777355,1852110632722404303740720323985,1040027210246214911441758711053808591904147,124297098056483790405513889180239207853,1852110632722404303740720324014,17217193501853538311382492321170000389471673829,635202325839483746057572129687991816783964211286999464075810250239]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 7168 (Replay.Compact.unpack 512 7168 55607373436670831867390744572226951527421477171152574002889544598231309647224571301692366861067497817375820353858730533718465388860639221478335795745062836050240090563920917296135522111159875296279402635446585520037634276895047918757121474840275782299739765644365619826905476431555656079260866563987112955833616899153090668980128136625638613235774659660991532303054446198257874193056242681623112412763611070751430716742250059470494687130065700488616108065159207081588462847644377909235090386367118176159029030822745941910317011750592316664485387608702926677686238735450445733130011387152646424197418559183128479337415031027108649229488604744004776219488558912559780488406587096401048552658181660926197071655168722107090979923577000293551752802784899742121756404853875620546797996122697148978086208500631779000099108834984121485030576406545465033276699320790840606730713449516386183063248673889285974752948815896851460947148617197798639003968668810790494949737288401323093362463560195732890603867447908659255018952525756367122560632555480804031901384449193311488945190984561688532947801229637239443594430353661202909872045487315317076574529656125586532292035828660279637895423361223438093565627610380753131261353747159327727450089292881058277691328408976650414750153891875761260951283748003557868952961028134324180430014546358594316767075061809871221876074270606848015217423360335379036728593661071905193593491927694780363718340670637990844564229199660981712782390430487694505552619086585583747667829416086480497628337623019978336782876369728374284528906132613415798048687269567718939204560487887919671859123555949073309866683104836064890294493206559457600693240037307602928212442289390668315330813224332612727897658954270549514833032182626575918137477291866019638785811569944234135597182554170487997981667892666250008884784792659338388214366675612127865193814627007681469601145454148957989710095111759039472847222543556911706431178815954168323309847782449121130343054806358162078890875571464147146178847951151503158619058358324227120726407023474184495165117116674478166401203153150709180671509242040704209203286687276344286854834351822370791654643388914867290905950021824157343484859462345123663846326481165273534460486768717197664022536459765984219574443836391828836729138094304036757065508895237272656669323630754598377685398152829863924974975051537641805627398622725103717662169134640303678752634561315644334264328374219591038750268390895847320708623443420805294131601983598814286225255086765770322938969006056719536704157674297130000123951606531376742178288564112269553713673131530150881581200683454746747195383449359691998726032422816850800313904666834768738319747864423017516115207774258441164781210044514924396479881608495469180241067867360669277275713551561177304696330789648123640736633067076422521800128825411253103853145735991934988278078279506522230466463297678672320425901)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [226087723630918020901576528]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 337 s11 7680 (Replay.Compact.unpack 337 7680 618909586811538452281228783339014997352577990258515539054064232115649863458196603780920428234814566429024459788935981336500031141852651176826628856703474526089693211688256726901849786388074338479080448687929669189329065858306033314662154801597929733292096875340831415504038155167208435294703477603991433426351097817516905970635728083063869539490448440105686991763574821928673381590499314442200730492069325180828556329215375694338970365667017046667950211941347300664503888557037679454425929532473779362295510779717897711578354465243400837604152382739801496185857611193916685387828661498327409626104697182195783785516518552782514115049165722377013806902828677720911612644974709059885070793795361108248910774739754197937569856401906310952063969102661726906920212440502505763889020424189291620079649039193383528626466404398888652840325923055621295311336623791486851233458298312819148201428758154823801097065099890757579981798930952893878402402567548092585133004006153372478844658823380119949109792683347277461125323574864922069797665753503985284938822994851139185417712888098489257942456878407107523866086423385794300192263220777847347725927140548492697943856808128240285120524040169333387635610457852992760232543955868592439542575350134075603305429509485199049308750424805148195235384972869521506830716902715172050270192859650676407699006910527768821957675807992040727181091785354494607081034426058855095187087531478970713052884160607801960977261175656635143666080701246885239630362890856229999190333974081253927997145316710059938678435361552991001507887450641504923546777597545209082962704378139709788175718021511359663545616147516004848850861336380313176419171766312414231070090140490625378828380868398352505920657681561984897701900581873197426907967811856532183814309959480601376999901922564655986723478403451333894714000197809988051295073694631664754070092431897251855013668044426962076296898713760297078846580210911635695611384560754472599424590190722287604)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112247.Roots f) : Sat f 196159429230833773954939011205474191369366518670622212096 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 8016
  rw [show get s12 8016 = 196159429230833773954939011205474191369366518670622212096 by decide +kernel] at h
  exact h
end Packed112247
open Q7.Orbit112247
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed112247.last (assign z) (Cert112247.linkRoots (h.model cut))
  have bit0 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 11 = true := by
    have eq : assign z 11 = true ↔ Seen z 10 0 := cell (x:=10) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 7 = false := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (196159429230833773954939011205474191369366518670622212096 : Nat).testBit i → i=14 ∨ i=23 ∨ i=55 ∨ i=58 ∨ i=126 ∨ i=187 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (196159429230833773954939011205474191369366518670622212096 : Nat) < 2^k := lt_of_lt_of_le (show (196159429230833773954939011205474191369366518670622212096 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (196159429230833773954939011205474191369366518670622212096 : Nat).testBit i.val → i.val=14 ∨ i.val=23 ∨ i.val=55 ∨ i.val=58 ∨ i.val=126 ∨ i.val=187 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
