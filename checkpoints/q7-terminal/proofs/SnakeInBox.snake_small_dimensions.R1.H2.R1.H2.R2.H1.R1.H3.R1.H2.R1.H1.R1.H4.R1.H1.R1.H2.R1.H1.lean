import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333556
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 39 else 56
def common (b : Bool) : List Nat := if b then [] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8,16,32] else [15,23,27,29,30,63]
def exclR (b : Bool) : List Nat := if b then [7,35,37,38,47,55] else [24,40,48,57,58,60]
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
    (degree : ∀ p ∈ [0,31,39,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333556
namespace Q7.Orbit333556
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
    (ports : Ports p a b c d e len = [0,31,39,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit333556
namespace Cert333556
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
end Cert333556
namespace Cert333556
def RootsLLLLLL (f : Nat → Bool) : Prop := (((Valid f 4 ∧ (Valid f 1361129467683753853853498429727072845824 ∧ Valid f 168)) ∧ (Valid f 2088 ∧ (Valid f 524328 ∧ Valid f 34359738408))) ∧ ((Valid f 147573952589676412968 ∧ (Valid f 2184 ∧ Valid f 524424)) ∧ ((Valid f 34359738504 ∧ Valid f 147573952589676413064) ∧ (Valid f 34359740424 ∧ Valid f 147573952589676414984)))) ∧ (((Valid f 34360262664 ∧ (Valid f 147573952589676937224 ∧ Valid f 147573952624036151304)) ∧ (Valid f 463168356949264781694283940034751631413079938662562256157904123007964536898648 ∧ (Valid f 57167437642717661861846934048537059524608 ∧ Valid f 710509582130919511711526180317532025520128))) ∧ ((Valid f 178419572882921822670824281165484162776301568 ∧ (Valid f 11692013112258518022467017200265248454518188802048 ∧ Valid f 50216813883093446124297610062498869867353827852983004561408)) ∧ ((Valid f 743176689355329604204010142630981773819904 ∧ Valid f 178452239990146232763316765127797612524601344) ∧ (Valid f 11692013144925625246877109692749210767967937101824 ∧ Valid f 50216813883093446156964717286908962359837790166432752861184))))
def RootsLLLLLR (f : Nat → Bool) : Prop := (((Valid f 179105582134634434613166444374066607490596864 ∧ (Valid f 11692013798267769735078959542428457036962903097344 ∧ Valid f 50216813883093446810306861775110812209517036435427718856704)) ∧ (Valid f 11692191507331070525982118655183442203593653878784 ∧ (Valid f 50216813883093624519370162566013971322272021602058469638144 ∧ Valid f 50216813894785459212055797666658317698256104572413882138624))) ∧ ((Valid f 25108406947392819186041555504221542509420207914052143284224 ∧ (Valid f 10889035741470030830827987437816582766624 ∧ Valid f 8744)) ∧ ((Valid f 2097704 ∧ Valid f 137438954024) ∧ (Valid f 590295810358705652264 ∧ Valid f 2105384)))) ∧ (((Valid f 137438961704 ∧ (Valid f 590295810358705659944 ∧ Valid f 137441050664)) ∧ (Valid f 590295810358707748904 ∧ (Valid f 590295810496144605224 ∧ Valid f 2975429016356685924523747567383381240971264))) ∧ ((Valid f 713811682219520298560974767508049904244097024 ∧ (Valid f 46768052582424759922875946478703839931325894098944 ∧ Valid f 200867255532373784630581128083003357147058157525185157136384)) ∧ ((Valid f 716425050797473105960373484493125884108079104 ∧ Valid f 46768055195793337875683345877420825007305758081024) ∧ (Valid f 200867255532373787243949706035810756545775142601165021118464 ∧ Valid f 46768766032046541039295982328440765673828761206784))))
def RootsLLLLL (f : Nat → Bool) : Prop := RootsLLLLLL f ∧ RootsLLLLLR f
def RootsLLLLRL (f : Nat → Bool) : Prop := (((Valid f 200867255532374498080202909199423392996795083267688024244224 ∧ (Valid f 200867255579141836850945449602000778500731415149109674246144 ∧ Valid f 100433627789571276722388150533946108376024856780575407603712)) ∧ (Valid f 43556142965880123323311949751266331066496 ∧ (Valid f 33416 ∧ Valid f 8389256))) ∧ ((Valid f 549755814536 ∧ (Valid f 2361183241434822607496 ∧ Valid f 549764203136)) ∧ ((Valid f 8421512 ∧ Valid f 549755846792) ∧ (Valid f 2361183241434822639752 ∧ Valid f 549764202632)))) ∧ (((Valid f 2361183241434830995592 ∧ (Valid f 2361183241984578420872 ∧ Valid f 11370875573030079695092125881939966554013696)) ∧ (Valid f 2854715888385684530240896205644606058566516736 ∧ (Valid f 187072209798858547294839782911950972131745166524416 ∧ Valid f 803469022129495137991484019935349425585368242507182218674176))) ∧ ((Valid f 2865692036413086321318370816981925173995241472 ∧ (Valid f 187072220775006574696630860386562309450860595249152 ∧ Valid f 803469022129495148967632047337140503059979579826297647398912)) ∧ ((Valid f 187075064120019387351081406190642072116952607752192 ∧ Valid f 803469022129497992312644859991591048864059342492389659901952) ∧ (Valid f 803469022316567347395615021601900590879804670018076259909632 ∧ Valid f 174224571863520493293247799005065324265984))))
def RootsLLLLRR (f : Nat → Bool) : Prop := (((Valid f 29642774844752946028434172162224104410437116074403984394101141506026860716294736 ∧ (Valid f 29642774844752946028434172162224104410437116074403984394105863872508630849880656 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872509730344731216)) ∧ (Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361442896 ∧ (Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361508416 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361508368))) ∧ ((Valid f 748288883132693406010933534038733200116892129296384 ∧ (Valid f 748300256512744656628735717255052250781260179308544 ∧ Valid f 3213876089266269389615127193632012456011702642385754787938304)) ∧ ((Valid f 748288883100026298786523441546249237803442380996608 ∧ Valid f 748300256480077549404325624762568288467810431008768) ∧ (Valid f 3213876089266269389582460086407602363519218680072305039638528 ∧ Valid f 374150150649674330647486262225282291260432549150720)))) ∧ (((Valid f 1606938044258996007034925275928505547572116832011306653450240 ∧ (Valid f 1606938044633134717200865599149124631603607487062679853465600 ∧ Valid f 1606938044633140403890891224458025723211767012394863878471680)) ∧ (Valid f 1606938044633140426186191905117913849332071291324317093068800 ∧ (Valid f 696898287454081973172991196020261297063936 ∧ Valid f 43016))) ∧ ((Valid f 134227976 ∧ (Valid f 8796093032456 ∧ Valid f 37778931862957161719816)) ∧ ((Valid f 134252552 ∧ Valid f 8796093057032) ∧ (Valid f 37778931862957161744392 ∧ Valid f 8796227241992))))
def RootsLLLLR (f : Nat → Bool) : Prop := RootsLLLLRL f ∧ RootsLLLLRR f
def RootsLLLL (f : Nat → Bool) : Prop := RootsLLLLL f ∧ RootsLLLLR f
def RootsLLLRLL (f : Nat → Bool) : Prop := (((Valid f 37778931862957295929352 ∧ (Valid f 37778931871753254733832 ∧ Valid f 14637586295471088944340522113284941383991296)) ∧ (Valid f 45675413380286921971238723685360805124878893056 ∧ (Valid f 2993155356740902872686923910975610601216110479015936 ∧ Valid f 12855504354071922207822910434935078193750286927223103313412096))) ∧ ((Valid f 45683776159736370954916799579713048260443635712 ∧ (Valid f 2993155365103682322135907589051504953459246043758592 ∧ Valid f 12855504354071922216185689884384061871826181279466238878154752)) ∧ ((Valid f 2993201025879476313586789883434668200979429538660352 ∧ Valid f 12855504354071967876961483875834944166209344526986422373056512) ∧ (Valid f 12855504357065077558289006461599896838461269767397407973179392 ∧ Valid f 2787593149816327892691964784081045188255744)))) ∧ (((Valid f 35184909099008 ∧ (Valid f 35184908967968 ∧ Valid f 151115727487013555806208)) ∧ (Valid f 474284397516047136454946754595585670566993857190463750305618264096429771459732496 ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960138093597107216 ∧ Valid f 474284397516047136454946754595585670566993857190463750305693821960155685514716176))) ∧ ((Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783151616 ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783086096 ∧ Valid f 11972804104203914506059771476080836012500162868936704)) ∧ ((Valid f 11972621460414729288543630356206019813836984175034368 ∧ Valid f 11972804148108506615666935785979281361776624583835648) ∧ (Valid f 11972804103517905254347159533738672803917718154641408 ∧ Valid f 51422017428260310233156025846399587353845079069589631892717568))))
def RootsLLLRLR (f : Nat → Bool) : Prop := (((Valid f 5986402075801943544339407841337532664657873825955840 ∧ (Valid f 25711008708143935777965958668835716406886885316671859494748160 ∧ Valid f 25711008714130155140621003840365621751390735797493830694993920)) ∧ (Valid f 25711008714130246484467892503927274466277366571463650899394560 ∧ (Valid f 25711008714130246462172591823267386340157062292534197684797440 ∧ Valid f 25711008714130246484124887878070968495106284967172428542246912))) ∧ ((Valid f 11150372599265311570767859136324180753022976 ∧ (Valid f 140739636002816 ∧ Valid f 140739635873792)) ∧ ((Valid f 140739635871872 ∧ Valid f 604462909948054223224832) ∧ (Valid f 1897137590064188545819787018382342682267975428761855001222473056385719085838730304 ∧ Valid f 1897137590064188545819787018382342682267975428761855001222775287840552374388229184)))) ∧ (((Valid f 1897137590064188545819787018382342682267975428761855001222775287840622742058665024 ∧ (Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132406784 ∧ Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132405824)) ∧ (Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132341312 ∧ (Valid f 730806614084590751539819578965772881998062288896 ∧ Valid f 47891216458629555271484004294702815811216329299460096))) ∧ ((Valid f 47891216414724963161876839984804370461939867584561152 ∧ (Valid f 47891216414071621017388638134954691215670872618565632 ∧ Valid f 205688069713041971683399212694091571134473362470117089206075392)) ∧ ((Valid f 23945608235260191150584638980983489046656018840289280 ∧ Valid f 102844034832575743043916251648569873243180899654711961515458560) ∧ (Valid f 102844034856520620494536432334689494621196301577999846316441600 ∧ Valid f 102844034856520985869923986988936105480742824673879127134044160))))
def RootsLLLRL (f : Nat → Bool) : Prop := RootsLLLRLL f ∧ RootsLLLRLR f
def RootsLLLRRL (f : Nat → Bool) : Prop := (((Valid f 102844034856520985869597315916692004555817985050744629651046400 ∧ (Valid f 102844034856520985847645019861888422400868762376106398793596928 ∧ Valid f 44601490397061246283071436545296723012091904)) ∧ (Valid f 2417851639229258349584384 ∧ (Valid f 2417851639229258349576704 ∧ Valid f 2417851639229266939510784))) ∧ ((Valid f 2417851639792208302997504 ∧ (Valid f 2417851639229258349552128 ∧ Valid f 822752278660603021136024047424818138237899193282491880627503104)) ∧ ((Valid f 822752278660603021133410678846865330838500476297415900763521024 ∧ Valid f 822752278660605944136511116080838217714872661064450147304341504) ∧ (Valid f 822752278852164963741472561569795188738995876450753225712205824 ∧ Valid f 822752278660603021125047899397416347160424581945172765198778368)))) ∧ (((Valid f 822752278660605944128148336631389234036796766712207011739598848 ∧ (Valid f 822752278660605944125534968053436426637398049727131031875616768 ∧ Valid f 178405961588244985132285746181186892048367616)) ∧ (Valid f 11010056 ∧ (Valid f 136839176 ∧ Valid f 9671406556917033400270856))) ∧ ((Valid f 143130632 ∧ (Valid f 30354201441027016733116592294117482916287606860189680019564404605449963873009926144 ∧ Valid f 3746527915612080055285708376801784187150401536)) ∧ ((Valid f 46563958696790876487034287460286638278632800256 ∧ Valid f 766247771324976959379333806744291029712163475476709376) ∧ (Valid f 3291009114642412085201970895314861303134608169169953641082126336 ∧ Valid f 48704830235849816308621716414460880983206920192))))
def RootsLLLRRR (f : Nat → Bool) : Prop := (((Valid f 766247773465848498438273628331719983886406180050829312 ∧ (Valid f 3291009114642412087342842434373801124722037123344196345656246272 ∧ Valid f 766247816283279279617070060080299067371260271533228032)) ∧ (Valid f 3291009114642412130160273215552597556470616206829050437138644992 ∧ (Valid f 713623846352979940529142984724747568193470464 ∧ Valid f 38685626227668134130089984))) ∧ ((Valid f 9007199827263488 ∧ (Valid f 38685626227668134163120128 ∧ Valid f 38685626236675332880990208)) ∧ ((Valid f 38685626236675333384306688 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421795351892408401936) ∧ (Valid f 13164036458569648349549764810047708013989603411570534458090061824 ∧ Valid f 13164036458569648520819487934762893740983919745509950824019656704)))) ∧ (((Valid f 3064991276551087771080217818756653197093564360612118528 ∧ (Valid f 13164036458569648532059063514822327804317921754924725023033786368 ∧ Valid f 13164036461634639431103136565176157083157936032626825810409422848)) ∧ ((Valid f 13164036461634639602372859689891342810152252366566242176339017728 ∧ Valid f 1532495638721564234028592107224456377993468318717050880) ∧ (Valid f 6582018229284824266475552105899647100005090656909048649927884800 ∧ Valid f 6582018230817319807341435519740123392139984426534068863820103680))) ∧ ((Valid f 6582018230817319715997588631076561739425097795760099043615703040 ∧ (Valid f 6582018230817319801632450193434154602922255962729807226580500480 ∧ Valid f 6582018230817319807252237983463871634589256967437194326087565312)) ∧ ((Valid f 2854495385411919762116571938898990272773881856 ∧ Valid f 36028797061431296) ∧ (Valid f 36028799208390656 ∧ Valid f 154742504910672536551817216))))
def RootsLLLRR (f : Nat → Bool) : Prop := RootsLLLRRL f ∧ RootsLLLRRR f
def RootsLLLR (f : Nat → Bool) : Prop := RootsLLLRL f ∧ RootsLLLRR f
def RootsLLL (f : Nat → Bool) : Prop := RootsLLLL f ∧ RootsLLLR f
def RootsLLRLLL (f : Nat → Bool) : Prop := (((Valid f 154742504946701331423297536 ∧ (Valid f 36028799175360512 ∧ Valid f 154742504910672536518787072)) ∧ (Valid f 154742504946701333537226752 ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687181407569582489664 ∧ Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968075194432))) ∧ ((Valid f 745201701554099302897557561798817648083841581056 ∧ (Valid f 12259965071950406459377834129627749521586374169262555136 ∧ Valid f 52656145834278594093982309434346274071872823752911016818949226496)) ∧ ((Valid f 52656145846538557690158601635761591187232880863719419968451772416 ∧ Valid f 52656145834278594082742733854286840008538821743496242619935096832) ∧ (Valid f 52656145846538557678919026055702157123898878854304645769437642752 ∧ Valid f 52656145846538558409491438759565371240609009466264968705356070912)))) ∧ (((Valid f 52656145846538557678740663650256878018889916420073210143720865792 ∧ (Valid f 6129982537491675681260482378499965259308151300203479040 ∧ Valid f 26328072917139297048507627168744702349622502374970472625046814720)) ∧ (Valid f 26328072923269278846595773269452360907302530930374674199798087680 ∧ (Valid f 26328072923269279211881979621383967965657596236354835667757301760 ∧ Valid f 26328072923269279206262191831354250933990595231647448568250236928))) ∧ ((Valid f 11417981541647679048466287755595961091095527424 ∧ (Valid f 8633974784 ∧ Valid f 44040704)) ∧ ((Valid f 618970019642690137493602304 ∧ Valid f 8631878144) ∧ (Valid f 618970019642690146081439744 ∧ Valid f 618970019642690137491505664))))
def RootsLLRLLR (f : Nat → Bool) : Prop := (((Valid f 8625586688 ∧ (Valid f 618970019642690146075148288 ∧ Valid f 618970019642690137485214208)) ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872304971776 ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872303923456 ∧ Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872300777728))) ∧ ((Valid f 2937989375435218415158481668111785738243883925504 ∧ (Valid f 14986274997984442271605295927018703997343105024 ∧ Valid f 210624583337114373410822156140753443388902193480317921440640794624)) ∧ ((Valid f 210624583337114373410108706518972326968866343743392178937773686784 ∧ Valid f 2935135054274378358916858389420685753036442697728) ∧ (Valid f 49039857319840223080039627378298617863919365634452881408 ∧ Valid f 210624583337114373407967834979913387147278914789217936233199566848)))) ∧ (((Valid f 210624583386154230714962654601027512075559665680292840574883463168 ∧ (Valid f 24519930128557987334452531298125571495490178155072716800 ∧ Valid f 105312291693077116826475927905837031856774020272139786876721561600)) ∧ (Valid f 105312291693077116826119203094946473646756095403676915625288007680 ∧ (Valid f 105312291693077116825048767325417003735962380926589794273000947712 ∧ Valid f 45671926166590716193865151022383844364382109696))) ∧ ((Valid f 2819096576 ∧ (Valid f 576460755121995776 ∧ Valid f 2475880078570760552616820736)) ∧ ((Valid f 576460752975036416 ∧ Valid f 2475880079147221302772760576) ∧ (Valid f 576460754585649152 ∧ Valid f 2475880078570760552080474112))))
def RootsLLRLL (f : Nat → Bool) : Prop := RootsLLRLLL f ∧ RootsLLRLLR f
def RootsLLRLRL (f : Nat → Bool) : Prop := (((Valid f 2475880079147221304383373312 ∧ (Valid f 2475880079147221302236413952 ∧ Valid f 7770675568902916283677847627294075626569627356208558085007249638955905371198462362624)) ∧ (Valid f 7770675568902916283677847627294075626569627356208558085008487578994902521097209775104 ∧ (Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751473361224704 ∧ Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751472287745024))) ∧ ((Valid f 196159430189944223368273459546407746973259339288706809856 ∧ (Valid f 842498333348457494542454670967768498622328934674453621683693551616 ∧ Valid f 842498333348457493811882258263905284505618804062493298747775123456)) ∧ ((Valid f 196159429459194101601109454526538503606313849722037600256 ∧ Valid f 842498333544616923042537626172185458995726093819510719495228358656) ∧ (Valid f 842498333348457494359945372262993878832000616331099431118749827072 ∧ Valid f 842498333544616923590600740171274053322107906088116851866203062272)))) ∧ (((Valid f 842498333544616922859850618404110048302238662721171362299533852672 ∧ (Valid f 98079715117897626197369937403689178366510195403149803520 ∧ Valid f 421249166674228747294152849997117456941649772217107336600643174400)) ∧ (Valid f 421249166772308461909480533951257544186703417095616046974369792000 ∧ (Valid f 421249166772308461544194327599325937128348351789635885506410577920 ∧ Valid f 421249166772308461818225884598870234291539257923938951691897929728))) ∧ ((Valid f 182687704666362864775460604089535377457528438784 ∧ (Valid f 9263120384 ∧ Valid f 9261031424)) ∧ ((Valid f 673193984 ∧ Valid f 2305843009886879744) ∧ (Valid f 9903520314283042199866179584 ∧ Valid f 9903520314283042199864090624))))
def RootsLLRLRR (f : Nat → Bool) : Prop := (((Valid f 9128910848 ∧ (Valid f 9903520314283042199731970048 ∧ Valid f 31082702275611665134711390509176302506278509424834232340028998555823621484792842817536)) ∧ (Valid f 31082702275611665134711390509176302506278509424834232340033950315980763005892439310336 ∧ (Valid f 31082702275611665134711390509176302506278509424834232340033950315980763005892438265856 ∧ Valid f 3152076529341112397317224563529210008701295919104))) ∧ ((Valid f 3151365693087909233704588112509269342178292793344 ∧ (Valid f 229076042272456377237747590061428050434619080704 ∧ Valid f 3369993333393829974562450140556760395114497950914215529527382114304)) ∧ ((Valid f 784637717151697513905577075198176749089497733424432021504 ∧ Valid f 3369993333393829974561739304303557231501861499894274863004378988544) ∧ (Valid f 3106407390767671497451252104471610245382236274688 ∧ Valid f 3369993333393829977439781489051975515328002465324397724474999308288)))) ∧ (((Valid f 3369993333393829977439070652798772351715366014304457057951996182528 ∧ (Valid f 3369993333393829974516781001983319495248525491856615766208322469888 ∧ Valid f 3369993334178467691440113309869643356821591101904626115721138536448)) ∧ ((Valid f 3369993334178467691439402473616440193208954650884685449198135410688 ∧ Valid f 392318860129051058540049378160768080798161948880740024320) ∧ (Valid f 1684996666696914988834071953739039456312610456200550513670713507840 ∧ Valid f 1684996667089233847295738107682201387099143261224555688427121541120))) ∧ ((Valid f 1684996667089233847295382689555599805292825035714585355165619978240 ∧ (Valid f 1684996667089233845834237864147873377059404774490664709293783121920 ∧ Valid f 730750818665451459101842416358141509830113755136)) ∧ ((Valid f 10880024576 ∧ Valid f 10871668736) ∧ (Valid f 10745839616 ∧ Valid f 2290122752))))
def RootsLLRLR (f : Nat → Bool) : Prop := RootsLLRLRL f ∧ RootsLLRLRR f
def RootsLLRL (f : Nat → Bool) : Prop := RootsLLRLL f ∧ RootsLLRLR f
def RootsLLRRLL (f : Nat → Bool) : Prop := (((Valid f 39614081257132168799062065152 ∧ (Valid f 39614081257132168799053709312 ∧ Valid f 39614081257132168798927880192)) ∧ (Valid f 124330809102446660538845562036705210025114037699336929360115994223294485939158285041664 ∧ (Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556671012864 ∧ Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556603920384))) ∧ ((Valid f 3699437169866447277014648000672227717684832239616 ∧ (Valid f 3656619739085268480582899421588742863593349840896 ∧ Valid f 13479973333575319900987272787209671897639355060920130113872389472256)) ∧ ((Valid f 779288390590053360369394907178560668645732646912 ∧ Valid f 13479973333575319898112784783727269431876396350589710585016784781312) ∧ (Valid f 3138550868469774277122536152211111543290839400604984410112 ∧ Valid f 13479973333575319898109941438714456777425850546509947918924772278272)))) ∧ (((Valid f 13479973336713870765803270670259752223718112986701989316976036544512 ∧ (Valid f 13479973333575319898067124007933277980994101967426463064833289879552 ∧ Valid f 1569275436063191432917602683741220098510222970008790630400)) ∧ (Valid f 6739986668356935384729939629486210719494720820215797928194316697600 ∧ (Valid f 6739986668356935384728517956979804392269447918175916595148310446080 ∧ Valid f 6739986668356935384707109241589214994053573628634174168102569246720))) ∧ ((Valid f 6739986668356935383268443567341607433946821371429083070628760649728 ∧ (Valid f 2923003274661805836407369665432566039320455020544 ∧ Valid f 36893488158693392384)) ∧ ((Valid f 36893488158190075904 ∧ Valid f 36893488156579463168) ∧ (Valid f 12554203474609803325665199006700005518084953815524891951104 ∧ Valid f 12554203474438533602540483820973011201751014399158962356224))))
def RootsLLRRLR (f : Nat → Bool) : Prop := (((Valid f 12554203473890470488541395226646629389482408266787987652608 ∧ (Valid f 12554203473879097108490144608844446173163357602419937640448 ∧ Valid f 53919893346855483063213082681039008894872451946807957267904146178048)) ∧ (Valid f 53919893346855483063041812957914293709145457630474017851538216583168 ∧ (Valid f 11692013098647223345629478661730264157281820082176 ∧ Valid f 721554505736))) ∧ ((Valid f 8967891714056 ∧ (Valid f 9380208574472 ∧ Valid f 245532275074313949193586559604042544161650812911616)) ∧ ((Valid f 3051615418749647552144661438419305941901041295425536 ∧ Valid f 766306230498440387554837028476170950127015252539211776) ∧ (Valid f 215679573337205118415796186192115421052612056396682897494520329404416 ∧ Valid f 3191919575933414232292215182360069111788010819551232)))) ∧ (((Valid f 766446534655624154234984582220111713296902222063337472 ∧ (Valid f 215679573337205118556100343375882101200165800337446067381489853530112 ∧ Valid f 769252617799299487837935657098926976694641612545851392)) ∧ (Valid f 215679573337205121362183487051215704151240679152709465120880336044032 ∧ (Valid f 46768052394588893382517914646921056629127280328704 ∧ Valid f 9042555425521664))) ∧ ((Valid f 2535301200456458838349577191424 ∧ (Valid f 9044720089038848 ∧ Valid f 2535301200456458840514240708608)) ∧ ((Valid f 2535301200456467812529123360768 ∧ Valid f 2535301200456467845514472194048) ∧ (Valid f 7957171782556586274486115970349133441607298412757563479047423630290551956722979952394256 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780181620877028229136))))
def RootsLLRRL (f : Nat → Bool) : Prop := RootsLLRRLL f ∧ RootsLLRRLR f
def RootsLLRRRL (f : Nat → Bool) : Prop := (((Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186106884469555216 ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124459475730448 ∧ Valid f 12779370316821415116773020177271178723871474155782144)) ∧ (Valid f 3065797830635584375127542488328277755464328319130927104 ∧ (Valid f 862718293348820474236093386591286592404822649180686546245390291697664 ∧ Valid f 3077022163210285709539346787843538809055285881060982784))) ∧ ((Valid f 862718293348823538478886280055581014978590315448316877659797196898304 ∧ (Valid f 3077758760035500484610121444999227815697192471062642688 ∧ Valid f 862718293348820486197022786507396074983779320130746779109542223413248)) ∧ ((Valid f 3065786138622496616939938328880446853187608888253349888 ∧ Valid f 862718293348823539215483105270356085753247471137323519566387198558208) ∧ (Valid f 862718293348820474224401373503528404800663201349784269525959414120448 ∧ Valid f 3077010471197197951351742628395707906778566450183405568)))) ∧ (((Valid f 862718293348823550439815679971690497557546986398377110523949128613888 ∧ (Valid f 862718293348820485448733948204862816604962716610837860483521344176128 ∧ Valid f 862718293348823538467194266967822827374430867617414600940366319321088)) ∧ (Valid f 1538908610050502304881295531211683647502708262473564160 ∧ (Valid f 431359146674411775623282291889174454202990507028882668687011946168320 ∧ Valid f 431359146674410243127741426005760613726698372135113043666798053949440))) ∧ ((Valid f 431359146674411769636971585387240619111432447638401413895220541521920 ∧ (Valid f 431359146674411775249137872737907825013582205268928209374001506549760 ∧ Valid f 431359146674411775617436285345295360400910783113431530327296507379712)) ∧ ((Valid f 187072209578355573530071658587684226516509121314816 ∧ Valid f 36172283286388736) ∧ (Valid f 10141204801825835355459893067776 ∧ Valid f 10141204801825871243519423676416))))
def RootsLLRRRR (f : Nat → Bool) : Prop := (((Valid f 10141204801825871382057888776192 ∧ (Valid f 31828687130226345097944463881396533766429193651030253916189694521162207826888569735086144 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120726480158038425664)) ∧ (Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744424187803729984 ∧ (Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744494539368038464 ∧ Valid f 48837538713049451914694332370047313384822641856086016))) ∧ ((Valid f 12260911379988101291957772204974073620346650021756665856 ∧ (Valid f 3450873173395281894664430992128937817221542257685344674318306399748096 ∧ Valid f 12308790173627061671558124920093859052070578371864559616)) ∧ ((Valid f 48825846699994360834314583014708895070416660726808576 ∧ Valid f 3450873173395281942543224631089317417574257377470776398246656507641856) ∧ (Valid f 3450873173395281894652738979073846736841792902346926359912325270470656 ∧ Valid f 12308053576801846896487350262938170045428671781862899712)))) ∧ (((Valid f 3450873173395281941806627805874542346799600221781769756340066505981952 ∧ (Valid f 3450873173395294153880469080926382389877472825808076718167446406561792 ∧ Valid f 12308041884788791805406970513582831627114265800733622272)) ∧ ((Valid f 3450873173395294201759262719886761990230187945593508442095796514455552 ∧ Valid f 3450873173395281941794935792819451266419850866443351441934085376704512) ∧ (Valid f 3450873173395294153868777067871291309497723470469658403761465277284352 ∧ Valid f 6154494468924891115248983250677215889255501422510735360))) ∧ ((Valid f 1725436586697647101353157890438593540613087858596829919416420401152000 ∧ (Valid f 1725436586697640971370994426904938178707919319021751419335564832276480 ∧ Valid f 1725436586697647077407915064430858200246855621034904900249254782566400)) ∧ ((Valid f 1725436586697647101347311883911048000423213180927620762213429836513280 ∧ Valid f 1725436586697647100979013471303660465035884603083117441260134835683328) ∧ (Valid f 748288838313422294120286634350736906066036485259264 ∧ Valid f 565836171444224))))
def RootsLLRRR (f : Nat → Bool) : Prop := RootsLLRRRL f ∧ RootsLLRRRR f
def RootsLLRR (f : Nat → Bool) : Prop := RootsLLRRL f ∧ RootsLLRRR f
def RootsLLR (f : Nat → Bool) : Prop := RootsLLRL f ∧ RootsLLRR f
def RootsLL (f : Nat → Bool) : Prop := RootsLLL f ∧ RootsLLR f
def RootsLRLLLL (f : Nat → Bool) : Prop := (((Valid f 2886218023424 ∧ (Valid f 40564819207303340850780720594944 ∧ Valid f 565698732491264)) ∧ (Valid f 40564819207303341413593235062784 ∧ (Valid f 40564819207303340850643281641984 ∧ Valid f 40564819207303341413180918202368))) ∧ ((Valid f 40564819207303340850230964781568 ∧ (Valid f 127314748520905380391777855525586135065716774604121015664758778084648831307550155771740416 ∧ Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977974103023026176)) ∧ ((Valid f 127314748520905380391777855525586135065716774604121015664779060494252482905916508985098496 ∧ Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977974034303549696) ∧ (Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977973828145119488 ∧ Valid f 49040839436808729834228137745017479217988860696544149504)))) ∧ (((Valid f 982129100460591332896396700878589988213851993145344 ∧ (Valid f 13803492693581127575851640824840417665935094151926115299533835116478464 ∧ Valid f 192497303656302109734307257180020316883927252424720384)) ∧ (Valid f 13803492693581127767366815380681936067345954631067842195247235548053504 ∧ (Valid f 49040792668756509469906618747596125544731236772027039744 ∧ Valid f 13803492693581176615662180480889296239657445047173070042556755150372864))) ∧ ((Valid f 13803492693581127575804872772620053344416096730572442041909910599368704 ∧ (Valid f 192356999499118343054159703436079553714040282900594688 ∧ Valid f 13803492693581127767226511223498169387198400887127079025360266023927808)) ∧ ((Valid f 49040652364599325703226471193852184781561349802502914048 ∧ Valid f 13803492693581176615521876323705529559509891303232306872669785626247168) ∧ (Valid f 13803492693581127575664568615436286664268542986631678872022941075243008 ∧ Valid f 13803492693581127767179743171277805065679403465773405767736341506818048))))
def RootsLRLLLR (f : Nat → Bool) : Prop := (((Valid f 13803492693581176615475108271485165237990893881878633615045861109137408 ∧ (Valid f 24616574834127726794194457465269455925323135994801684480 ∧ Valid f 6901746346790588404009589989916707360976813994979687978795986363351040)) ∧ (Valid f 6901746346790563884080936135782085913356139836679373978472564087848960 ∧ (Valid f 6901746346790588308228618685885765999511885044731987902127323889008640 ∧ Valid f 6901746346790588403986205963806525200217315284302851349984024104796160))) ∧ ((Valid f 6901746346790588403916053885214641860143538412332469765040539342733312 ∧ (Valid f 2993155353253689176481146537402947624264145941037056 ∧ Valid f 576645470256889856)) ∧ ((Valid f 162259276829213363576295963754496 ∧ Valid f 576504732768536576) ∧ (Valid f 162259276829213939896310778822656 ∧ Valid f 576610285884803072)))) ∧ (((Valid f 162259276829213940001863895089152 ∧ (Valid f 162259276829213939861126406735872 ∧ Valid f 509258994083621521567111422102344540262867098416484062659035112338595325229161326900675584)) ∧ (Valid f 509258994083621521567111422102344540262867098416484062659116241977009931622626739754107904 ∧ (Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910786747161641984 ∧ Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910839523719775232))) ∧ ((Valid f 62867954431426119929449706764123630373519594268655616 ∧ (Valid f 196222285493252101342574523552525037403307969986309390336 ∧ Valid f 62856262419024370993558159258634891305382608105373696)) ∧ ((Valid f 55213970774324510362334309316543676325712949062824992550662540598706176 ∧ Valid f 55213970774324510314455515677583296725360233943039560826734190490812416) ∧ (Valid f 196174395007600739214038279289899763232515904650038214656 ∧ Valid f 55213970774324706473873054498258519370434079703953333761184582531547136))))
def RootsLRLLL (f : Nat → Bool) : Prop := RootsLRLLLL f ∧ RootsLRLLLR f
def RootsLRLLRL (f : Nat → Bool) : Prop := (((Valid f 55213970774324510314443823665181547789468686437550821758597204327530496 ∧ (Valid f 196210324563852185233091944595854087343075105834377674752 ∧ Valid f 196210312871839783484156053048348598604006968848214392832)) ∧ (Valid f 55213970774324706509790918737302789488207838152788705252248780707725312 ∧ (Valid f 55213970774324510350361687904225817907242444886386193249661402503708672 ∧ Valid f 55213970774324706461912125098342409887855123033003273528320430599831552))) ∧ ((Valid f 55213970774324706461900433085940660951963575527514534460183444436549632 ∧ (Valid f 98112645170309575288630902205257137536196201422457405440 ∧ Valid f 27606985387162353262384193758334941296979600159232586818841388704071680)) ∧ ((Valid f 27606985387162255182669578341796455506496903526031330817547699602063360 ∧ Valid f 27606985387162353262378347752134066829033826406488217284772895622430720) ∧ (Valid f 27606985387162353238438950932653877028857468846595501422808720568483840 ∧ Valid f 27606985387162353256397883052176012087744348071013187168340819656572928)))) ∧ (((Valid f 11972621413014756705924586149611790497056583764148224 ∧ (Valid f 607067857485824 ∧ Valid f 649037107316853454173242459684864)) ∧ (Valid f 2305887127117758464 ∧ (Valid f 44117904072704 ∧ Valid f 649037107316853453610429945217024))) ∧ ((Valid f 649037107316853453610292506271744 ∧ (Valid f 649037107316853454164446366670848 ∧ Valid f 649037107316855759444643065888768)) ∧ ((Valid f 649037107316853453601633852203008 ∧ Valid f 2037035976334486086268445688409378161051468393665936250636140449354381300916579336905035776) ∧ (Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643362492925607936 ∧ Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643362424206135296))))
def RootsLRLLRR (f : Nat → Bool) : Prop := (((Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643081017948901376 ∧ (Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643358094879100928 ∧ Valid f 206574487426899142070581628995450307130248129354399744)) ∧ (Valid f 784652729468153758514249466151559963671972336297085763584 ∧ (Valid f 15012544821450627925604578494353623961986784269697024 ∧ Valid f 220855883097298041212924732411527849254223737711114028943106514243026944))) ∧ ((Valid f 784652682700104151518505899961538008715699788352432635904 ∧ (Valid f 220855883097298825850594887694228739834519120754769120680908082405965824 ∧ Valid f 220855883097298041212877964361920853510657547689159072670558569589899264)) ∧ ((Valid f 220855883097298041401493519666510267372535969567499729271193554667962368 ∧ Valid f 784649736312803292418222801332915252689132161992425996288) ∧ (Valid f 220855883097298825847648500393369639551420492132013094113281722399326208 ∧ Valid f 220855883097298041209931577061061753227558919066403046102932209583259648)))) ∧ (((Valid f 220855883097298825847601732343762643807854302110058137840733777746198528 ∧ (Valid f 392428132016088898485700000221998028037602890565969510400 ∧ Valid f 110427941548649413027088109883937096364309801606408240093450430956175360)) ∧ ((Valid f 110427941548649020708229648217783153202379015073603216088275674548142080 ∧ Valid f 110427941548649413027064725859133598492526706595430761957176458629611520) ∧ (Valid f 110427941548649412931307138581212839291821276355859898509319758413824000 ∧ Valid f 110427941548649413025591532208704048350977392284052748673363278626291712))) ∧ ((Valid f 47890485652059026823698344598447161988226335056592896 ∧ (Valid f 150083337224192 ∧ Valid f 2596148429267413814415331501801472)) ∧ ((Valid f 9223521570436186112 ∧ Valid f 2596148429267413814414781746020352) ∧ (Valid f 2596148429267413814406535408812032 ∧ Valid f 8148143905337944345073782753637512644205873574663745002544561797417525203665459728550477824))))
def RootsLRLLR (f : Nat → Bool) : Prop := RootsLRLLRL f ∧ RootsLRLLRR f
def RootsLRLL (f : Nat → Bool) : Prop := RootsLRLLL f ∧ RootsLRLLR f
def RootsLRLRLL (f : Nat → Bool) : Prop := (((Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572592352632766464 ∧ (Valid f 8148143905337944345073782753637512644205873574663745002545859871632158905960906334205394944 ∧ Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572587954586271744)) ∧ (Valid f 242445583624699195894238181100406616701007518442192896 ∧ (Valid f 239639500481023862291287106221591353303268127959678976 ∧ Valid f 883423532389192165031101178642904764631498983000813148137555269240487936))) ∧ ((Valid f 3138601938406555272989468421166627645845016579138799009792 ∧ (Valid f 51070713226041444172974874365205652975181087534743552 ∧ Valid f 883423532389192164842719463586350329487451511232247272899660007428063232)) ∧ ((Valid f 3138601751334356845006494156406539826019926387360186499072 ∧ Valid f 883423532389195303393400084717153891808633043406867639850866280079818752) ∧ (Valid f 883423532389192164842532391387922346513186751144427447809468228815552512 ∧ Valid f 3138598945251213169672891205331661010756528647969703985152)))) ∧ (((Valid f 883423532389195303390594001573478558205681968528052376453126889597304832 ∧ (Valid f 883423532389192164839726308244247012910235676265612184411728838333038592 ∧ Valid f 883423532389195303390406929375050575231417208440232551362935110984794112)) ∧ (Valid f 1569420695417413359248093089100595324757046665653696593920 ∧ (Valid f 441711766194597651816519792593513690750327419028845567008905113643253760 ∧ Valid f 441711766194596082541085945928897918102604272897625470988206088011120640))) ∧ ((Valid f 441711766194597651816426256494299699263195038984935654463809224336998400 ∧ (Valid f 441711766194597651815023214922462032461719501545528022764939529095741440 ∧ Valid f 441711766194597651720738821294970823402563385617335172600896008883273728)) ∧ ((Valid f 191561942608236107294793378393788647952905340226371584 ∧ Valid f 36894227019232968704) ∧ (Valid f 36894194033884135424 ∧ Valid f 36894088480767868928))))
def RootsLRLRLR (f : Nat → Bool) : Prop := (((Valid f 32592575621351777380295131014550050576823494298654980010183439486528635623842569805658914816 ∧ (Valid f 12554454895823034837562403262724474679805148338315302273024 ∧ Valid f 12554443671490460136227991458424959418751557380753372217344)) ∧ (Valid f 12554442923201666424296094399384608139451196613638922174464 ∧ (Valid f 3533694129556781213609518203107659837352305932076305930894529318495453184 ∧ Valid f 12554407753626221091957873684666510583380066316555196039168))) ∧ ((Valid f 12554407005337427380025976625626159304079705549440745996288 ∧ (Valid f 3533694129556781213573600338868615567234532173627470559403465120319275008 ∧ Valid f 12554395781004852678691564821326644043026114591878815940608)) ∧ ((Valid f 766247770432944429179173513575154591811621360905486336 ∧ Valid f 41538374868278621075531766721150976) ∧ (Valid f 41538374868278621615963722005610496 ∧ Valid f 41538374868278621642985319769833472)))) ∧ (((Valid f 41538374868278621066524567466934272 ∧ (Valid f 14134776518227074652757583185035181139382514960083198092969610393268781056 ∧ Valid f 14134776518227074836657048088941844142384158218120300127218305055301042176)) ∧ (Valid f 14134776518227074640497618858286476234103983728013010370200884307847806976 ∧ (Valid f 14134776518227074845852021334137177292534240381022155228930739788402655232 ∧ Valid f 14134776518227074649692603795316502069889166535261241455996289396361920512))) ∧ ((Valid f 14134776518227074649692592103481809384254065890914865471913319040949420032 ∧ (Valid f 14134776518227074833592068699223165072890809793298343490244984058394181632 ∧ Valid f 14134776518227074833592057007388472387255709148951967506162013702981681152)) ∧ ((Valid f 3064991081731777716716694054300618367246485443621945344 ∧ Valid f 11259136509476864) ∧ (Valid f 153122524771647488 ∧ Valid f 2314850345909485568))))
def RootsLRLRL (f : Nat → Bool) : Prop := RootsLRLRLL f ∧ RootsLRLRLR f
def RootsLRLRRL (f : Nat → Bool) : Prop := (((Valid f 166153499473114484121983219230834688 ∧ (Valid f 521481209941628438084722096232800809229175908778479680162851955034721612740649309049476612096 ∧ Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982705796990743085056)) ∧ (Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982705796922024656896 ∧ (Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982633739396706205696 ∧ Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982704671090837291008))) ∧ ((Valid f 788468955776213441471722525409363217956566025931654692864 ∧ (Valid f 3831285620930740581142230026319562864828224363491753984 ∧ Valid f 52104895158206239619430161381554302148818506712275222528)) ∧ ((Valid f 787702754773832891631436734413702710285813285360404267008 ∧ Valid f 56539106072908298549730557874271188658442541212764214932910253243763785728) ∧ (Valid f 420286925466853028622399853425194188560329892537869271040 ∧ Valid f 28269553036454149693619685478382912952463105804939520397913217974455500800)))) ∧ (((Valid f 28269553036454149693619662094713527581192904516246768429747277263630499840 ∧ (Valid f 28269553036454149301300827017072177135902756824724940883878376479549030400 ∧ Valid f 28269553036454149669099756824885503141906043340799144952375765803613552640)) ∧ (Valid f 28269553036454149693236561593523252661050009018416514594370906978005286912 ∧ (Valid f 12259964326927110866866776217202473468985941774487781376 ∧ Valid f 180144534859022336))) ∧ ((Valid f 38281146596851712 ∧ (Valid f 9259401383637942272 ∧ Valid f 664613997892457936487932876923338752)) ∧ ((Valid f 2085924839766513752338888384931203236916703635113918720651407820138886450962377685716072136704 ∧ Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930603637481138028544) ∧ (Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930603637206264315904 ∧ Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930602511581235380224))))
def RootsLRLRRR (f : Nat → Bool) : Prop := (((Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930531579887104294912 ∧ (Valid f 61300008709699628075319330919787526967875071119475081216 ∧ Valid f 3151577079793554932599352581096727408050835995043343368192)) ∧ (Valid f 13026399172424129037031399564552787683884788770691612672 ∧ (Valid f 3150811019095331566525746937654810841143253141441617068032 ∧ Valid f 226156424291633194198922231497084754633770164851056859731641012975055142912))) ∧ ((Valid f 1606438544250200032644629996127199181539906037945026478080 ∧ (Valid f 113078212145816598699769584296319569964883005646180508890239339691371397120 ∧ Valid f 113078212145816598699769490761642028479802200491409501017575576848071393280)) ∧ ((Valid f 113078212145816597130494150451076626698641609725322190834099973711745515520 ∧ Valid f 113078212145816598699386460412530345442999378770451217563784150047208243200) ∧ (Valid f 113078212145816598675249655643892595923855413092833847921789008872816508928 ∧ Valid f 49039857307708443467467104868809893875943767097951125504)))) ∧ (((Valid f 37082639331768664064 ∧ (Valid f 37073634331537178624 ∧ Valid f 2658455991569831782881246253074612224)) ∧ ((Valid f 37046612733772955648 ∧ Valid f 37046610534783254528) ∧ (Valid f 2658455991569831782854224655310389248 ∧ Valid f 37037605534551769088))) ∧ ((Valid f 2658455991569831782845219655078903808 ∧ (Valid f 2658455991569831782845217456089202688 ∧ Valid f 12618568283489728859722629421555645817916697932059780317184)) ∧ ((Valid f 12615504040696835395428206847787979550286366517652875116544 ∧ Valid f 12615503292419415063547560406549811487305056414906475085824) ∧ (Valid f 904625697166532789362151612788371362109584482701662106107722828877234438144 ∧ Valid f 12606309067451640062278056765625077695184654082919773503488))))
def RootsLRLRR (f : Nat → Bool) : Prop := RootsLRLRRL f ∧ RootsLRLRRR f
def RootsLRLR (f : Nat → Bool) : Prop := RootsLRLRL f ∧ RootsLRLRR f
def RootsLRL (f : Nat → Bool) : Prop := RootsLRLL f ∧ RootsLRLR f
def RootsLRRLLL (f : Nat → Bool) : Prop := (((Valid f 12606308319174219730397410324386909632203343980173373472768 ∧ (Valid f 904625697166532789352956639543176028959434400538760251006010394144132825088 ∧ Valid f 12603244076381326266102987750619243364573012565766468272128)) ∧ (Valid f 904625697166532789349892396750282564665011826771093983375678979737227624448 ∧ (Valid f 904625697166532789349891648472862232784365385532925920394368876990827593728 ∧ Valid f 452312848583266388430026869352353175293065617272270212319275547515965931520))) ∧ ((Valid f 196159429230833773869868419475239575503775068391804502016 ∧ (Valid f 2884564357423824896 ∧ Valid f 2884555561465020416)) ∧ ((Valid f 2882312557744357376 ∧ Valid f 9799841585385439232) ∧ (Valid f 578721348344348672 ∧ Valid f 10633823966279326983806926030773420032)))) ∧ (((Valid f 33374797436264220037422214158899251790667258161822699530422525122222183215328850792682140729344 ∧ (Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878820466020923194998784 ∧ Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878820466016525215596544)) ∧ (Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878820464895023355265024 ∧ (Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878815854334904834719744 ∧ Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878819313099418655260672))) ∧ ((Valid f 981566387079955067467697752036310435055426663108445208576 ∧ (Valid f 981563393970273739945111987083638183130186252122845085696 ∧ Valid f 980800139355194049205109294716600431486001137911601299456)) ∧ ((Valid f 3335479537849960353906118785739185341093809954782458150912 ∧ Valid f 3334713290125199335643530328419475337524384429585614241792) ∧ (Valid f 196928670202291898154814790329217284065016076914688786432 ∧ Valid f 3618502788666131107182755703953356074140322637616909755706256207600882286592))))
def RootsLRRLLR (f : Nat → Bool) : Prop := (((Valid f 2158138342024900574711025799654624184816093418672105717760 ∧ (Valid f 1809251394333065555651434982762813171835073951958325422421426246613624422400 ∧ Valid f 1809251394333065555651433486207972508073781069481989296458806041120824360960)) ∧ (Valid f 1809251394333065555651051858900432662703779723298470420636713484015202467840 ∧ (Valid f 1809251394333065554082159548938978943959421954253341393907029307679739740160 ∧ Valid f 1809251394333065555259116124323981587178632471104778846926220953516746211328))) ∧ ((Valid f 784637716923335095479473677900958302015100273567218008064 ∧ (Valid f 39784799108190961664 ∧ Valid f 39775827093308309504)) ∧ ((Valid f 39775791909473091584 ∧ Valid f 42535295865117307972697617837907247104) ∧ (Valid f 39208373540259627008 ∧ Valid f 39208338356424409088)))) ∧ (((Valid f 42535295865117307972130164284858564608 ∧ (Valid f 39199366341541756928 ∧ Valid f 42535295865117307972121192269975912448)) ∧ (Valid f 42535295865117307972121157086140694528 ∧ (Valid f 13538065608009262174737637637845831328087941405369941622784 ∧ Valid f 13535012589548943411777626868377680321511200948524966477824))) ∧ ((Valid f 13535000617110218101687283808566991313810239304582565986304 ∧ (Valid f 14474011154664524441481373743013518878679669026996601214652901928114715623424 ∧ Valid f 13341918151399841415624475142956741364375239819129832603648)) ∧ ((Valid f 13341906178961116105534132083146052356674278175187432112128 ∧ Valid f 14474011154664524441288279304864416882526517301575662257516940798719581749248) ∧ (Valid f 13338853160500797342574121313677901350097537718342456967168 ∧ Valid f 14474011154664524441285226286404098119566506532107511250940200341874606604288))))
def RootsLRRLL (f : Nat → Bool) : Prop := RootsLRRLLL f ∧ RootsLRRLLR f
def RootsLRRLRL (f : Nat → Bool) : Prop := (((Valid f 14474011154664524441285214313965372809476163472296822243239238697932206112768 ∧ (Valid f 3138550867693340381917894711603833208060401094268872032256 ∧ Valid f 46729349733596266496)) ∧ (Valid f 46693461674065657856 ∧ (Valid f 46693320938724786176 ∧ Valid f 170141183460469231778380624652461408256))) ∧ ((Valid f 46153029718781198336 ∧ (Valid f 46152888983440326656 ∧ Valid f 170141183460469231777840192697176948736)) ∧ ((Valid f 46117000923909718016 ∧ Valid f 170141183460469231777804304637646340096) ∧ (Valid f 170141183460469231777804163902305468416 ∧ Valid f 15901173732024462794326208753711608089228037131777056178176)))) ∧ (((Valid f 15888961658183187742486165675839004062921075304397155598336 ∧ (Valid f 15888913768428286502124793436596248032117228728627553632256 ∧ Valid f 57896044618658097727674406272041489610094334310314687635487879222756152180736)) ∧ (Valid f 15705062193279281079483164032580966960886826609735123337216 ∧ (Valid f 15705014303524379839121791793338210930082980033965521371136 ∧ Valid f 57896044618658097727490506807137582947091332667056650533453630528094119919616))) ∧ ((Valid f 15692802229683104787281748715465606903776018206585620791296 ∧ (Valid f 57896044618658097727478294733296307895251289589184046507146668700714219339776 ∧ Valid f 57896044618658097727478246843541406654889917349941290476342822124944617373696)) ∧ ((Valid f 18446744073709551616 ∧ Valid f 6277101735386680763835789423207666416102355444464034512896) ∧ (Valid f 48422703193487572992 ∧ Valid f 46260975372349734912))))
def RootsLRRLRR (f : Nat → Bool) : Prop := (((Valid f 46117423134227300352 ∧ (Valid f 46116860192863813632 ∧ Valid f 680564733841876926972866075047810301952)) ∧ (Valid f 39199894106586218496 ∧ (Valid f 39199331165222731776 ∧ Valid f 680564733841876926965948546020169220096))) ∧ ((Valid f 37037603344084893696 ∧ (Valid f 680564733841876926963786818199031382016 ∧ Valid f 680564733841876926963643265960908947456)) ∧ ((Valid f 680564733841876926963642703019545460736 ∧ Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244146655065137618092032) ∧ (Valid f 16477392055390037005068947235920124342268683041718090596352 ∧ Valid f 15741794195774410353056940662887975934131688263069961551872)))) ∧ (((Valid f 15692945900409310145696768351397559828903840953550359232512 ∧ (Valid f 15692754341389705184251279394426535705688454650471951368192 ∧ Valid f 231584178474632390862834724355842517616129442889300294119171056626986345562112)) ∧ ((Valid f 13387881045004405066618519629185101028093304971395948609536 ∧ Valid f 13339032749639304859258347317694684922865457661876346290176) ∧ (Valid f 13338841190619699897812858360723660799650071358797938425856 ∧ Valid f 231584178474632390860480811205072512329691021855597419213132673335312332619776))) ∧ ((Valid f 12603434890023678207246340744662536514728462883228217245696 ∧ (Valid f 12603243331004073245800851787691512391513076580149809381376 ∧ Valid f 231584178474632390859745213345456885677679015282565270804995678556664203575296)) ∧ ((Valid f 12554395035638973038440679476201096286285229270630207062016 ∧ Valid f 231584178474632390859696365050091785470318842971074854699767831247144601255936) ∧ (Valid f 231584178474632390859696173491072180508873354014103830576552444944066193391616 ∧ Valid f 115792089237316195438111398482856267096758531574135579300672439990042216103936))))
def RootsLRRLR (f : Nat → Bool) : Prop := RootsLRRLRL f ∧ RootsLRRLRR f
def RootsLRRL (f : Nat → Bool) : Prop := RootsLRRLL f ∧ RootsLRRLR f
def RootsLRRRLL (f : Nat → Bool) : Prop := (((Valid f 50216813883093446110686315385661331328966417508301952516096 ∧ (Valid f 3099053004383204671496 ∧ Valid f 38516801625905543774216)) ∧ (Valid f 40287689056981660729352 ∧ (Valid f 1054553091544962368327134882034255465612902711529411943858176 ∧ Valid f 13106588423487389434891850574592974984529425164900358208618496))) ∧ ((Valid f 3291260198711827551540494518950564684129823532481797742223425536 ∧ (Valid f 215679573588289187772803351252310881252771319732125794486844408201216 ∧ Valid f 13709190190084510788220086359220910960475251287568905521856512)) ∧ ((Valid f 3291862800478424672893822754735192620105769358604466289536663552 ∧ Valid f 215679574190890954369924704580546665880707295677951917155391721439232) ∧ (Valid f 3303914835810367099960387470427751339624685881057837235801423872 ∧ Valid f 215679586242926286312351771145262358439426814594474370526337986199552)))) ∧ (((Valid f 107841439153297010134699224702658918651978615131847177748284167946240 ∧ (Valid f 200867255532373784442745261542645325315865670033207810064384 ∧ Valid f 2535339886820556234075379073024)) ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282514234456598394401980416 ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725155515631914006227196897698775056 ∧ Valid f 34175792574734561318320347298712833833643272357706444319152665725156783263171421342764327606681616))) ∧ ((Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282509512090115524756766736 ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282514160669622099563773968 ∧ Valid f 862731457636363112493148953091520217288735140052317605812783697362944)) ∧ ((Valid f 862731509008163714897744324323620856820277089433994563306442150903808 ∧ Valid f 862731457586146298610055506991722937644543839554326749694888004026368) ∧ (Valid f 431365756236561936415596052980488309215454475561247384325294601011200 ∧ Valid f 6609562151699700923811593618736307995180216012218346545128407040))))
def RootsLRRRLR (f : Nat → Bool) : Prop := (((Valid f 431359174218332651591427433109202597684169560033198843724749497958400 ∧ (Valid f 431365730525553228271751644314539349627587850621413477519517527572480 ∧ Valid f 431365754629623892156605777443970734745026888454458384261410057093120)) ∧ (Valid f 431365756211453529474049329930589669393358825312251956266346754342912 ∧ (Valid f 803469022129495137770981046170581301263462680132831240257536 ∧ Valid f 10141205408797502213312712015872))) ∧ ((Valid f 10141360151154838933257397993472 ∧ (Valid f 10141359546691929125942810640512 ∧ Valid f 136703170298938245273281389194851335334573089430825777276610662900622062527641636448410097344839744)) ∧ ((Valid f 136703170298938245273281389194851335334573089430825777276610662900627133052671296910679816976465984 ∧ Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130042475579039789319454784) ∧ (Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130037826999533214512447552 ∧ Valid f 3450925830394802008323315474034021922997956566222813892583997961142272)))) ∧ (((Valid f 3450926036032654859590977297294483427281108357735978253225768603615232 ∧ (Valid f 3450925830344585194440222027966891750578175358217306998779552016105472 ∧ Valid f 1725463020050108392060773216130037486759838097685152290619231483985920)) ∧ (Valid f 26433352467445202084250582559195130000916304211626704233593569280 ∧ (Valid f 1725436691977191252764098736644894640634698435572958128217051071774720 ∧ Valid f 1725462917206073559485395581466241648408371597925816663396123190231040))) ∧ ((Valid f 1725463020024999985119226493096472400549947493682398843717008511467520 ∧ (Valid f 1725463018443170347801782940609853465901615556824605271712071814217728 ∧ Valid f 3213876088517980551083924184682325205053850720531324961030144)) ∧ ((Valid f 2430247851246791168098304 ∧ Valid f 621399677198126569912008704) ∧ (Valid f 40564821636960896284326965018624 ∧ Valid f 2429657555436432462447104))))
def RootsLRRRL (f : Nat → Bool) : Prop := RootsLRRRLL f ∧ RootsLRRRLR f
def RootsLRRRRL (f : Nat → Bool) : Prop := (((Valid f 621397906310695493795053568 ∧ (Valid f 40564821635190008853250848063488 ∧ Valid f 2427886668005356345491968)) ∧ (Valid f 40565440604619355733029591973888 ∧ (Valid f 621397316014885135089402368 ∧ Valid f 40564821634599713042892142412288))) ∧ ((Valid f 826970491026782870550782241771070804322988715675469762866970624 ∧ (Valid f 211451352960885623892602394863850392796787864241399469422384513024 ∧ Valid f 13803493520350751346120008490893547414430376942014213411571962210156544)) ∧ ((Valid f 826769623771250496766513721081391679490966688100251979086823424 ∧ Valid f 211450750359119026771249066628065764860811918415276800875071275008) ∧ (Valid f 13803493519748149579522887137565311629802440966068387288903414896918528 ∧ Valid f 826167022004653375413185485296763743515020861977583431773585408)))) ∧ (((Valid f 13803704144130619438363909189177933709124433430943913012903074414460928 ∧ (Valid f 211450549491863494397464798107376085735979896387701583091291127808 ∧ Valid f 13803493519547282323990513353296790940123316134046359713685631116771328)) ∧ (Valid f 12855504354071922204335696738729300820215402882125299844120576 ∧ (Valid f 162261752898186593466913617084416 ∧ Valid f 162261753351533775822399557599232))) ∧ ((Valid f 162261752747218439967674646659072 ∧ (Valid f 162261752747070866015084970248192 ∧ Valid f 2187250724783011924372502227117621365353169430893212436425770606410034130076146211228058064544333824)) ∧ ((Valid f 2187250724783011924372502227117621365353169430893212436425770606409953000437731604546362275539190784 ∧ Valid f 2187250724783011924372502227117621365353169430893212436425770606410034128838206171942677789645210624) ∧ (Valid f 2187250724783011924372502227117621365353169430893212436425770606410034130076146137441081769706128384 ∧ Valid f 2187250724783011924372502227117621365353169430893212436425770606410034130075843979773154407250658304))))
def RootsLRRRRR (f : Nat → Bool) : Prop := (((Valid f 2187250724783011924372502227117621365353169430893212436425770606410034130076070653364332150220915712 ∧ (Valid f 55214813336935380527331241264116156676713927039014416585501941690269696 ∧ Valid f 55213970992918301132583817818033734493392647051711518439315731667484672)) ∧ (Valid f 55214813491201432776194307716144517541465536881145903988650053879201792 ∧ (Valid f 55214813285563579924926645892884056037182385089632739628008283236728832 ∧ Valid f 27607406777764585680218506091966843775248851156681421291758739783680000))) ∧ ((Valid f 421390602330530479482643207191109171456254586370669118773537013760 ∧ (Valid f 27606985528597911451471714420204558237246616562886314693323853188300800 ∧ Valid f 27607406777739477273276959369259949761283061477603507467991014294159360)) ∧ ((Valid f 27607406674920550847643128457629719009141485581846925287670128972922880 ∧ Valid f 27607406752053576972074661683643899441517290502912668989244185067388928) ∧ (Valid f 51422017416287688817342786954917203280861611528501199376482304 ∧ Valid f 2607336594354402863611904)))) ∧ (((Valid f 9906127060581586243350953984 ∧ (Valid f 649037109923599752110356199112704 ∧ Valid f 2606746298544044157968384)) ∧ ((Valid f 9906089871945533644894896128 ∧ Valid f 649037109886411116057757743054848) ∧ (Valid f 2569557662491445701910528 ∧ Valid f 649047013406135103289598230396928))) ∧ ((Valid f 9906089281649723286189252608 ∧ (Valid f 649037109885820820247399037411328 ∧ Valid f 887230667686495005883605820233864401917571327942324494190772224)) ∧ ((Valid f 3370880363194260936965476048952426155961235308870139661783037640704 ∧ Valid f 220855883984327841628874819692027889450757243701708422333302420247937024) ∧ (Valid f 887029800430962632101950668122138084484948017352182690274607104 ∧ Valid f 3370867708557162397417056156000948969305740446521563622289459642368))))
def RootsLRRRR (f : Nat → Bool) : Prop := RootsLRRRRL f ∧ RootsLRRRRR f
def RootsLRRR (f : Nat → Bool) : Prop := RootsLRRRL f ∧ RootsLRRRR f
def RootsLRR (f : Nat → Bool) : Prop := RootsLRRL f ∧ RootsLRRR f
def RootsLR (f : Nat → Bool) : Prop := RootsLRL f ∧ RootsLRR f
def RootsL (f : Nat → Bool) : Prop := RootsLL f ∧ RootsLR f
def RootsRLLLLL (f : Nat → Bool) : Prop := (((Valid f 220855883971673204530335271272134937973570588206846073757262926669938688 ∧ (Valid f 874375163332423083682057716644951428990085668776143196696608768 ∧ Valid f 220859253964805731104777230864578070165862147524583615954600215516807168)) ∧ (Valid f 3370867507689906865043274500848837242988307823210973480485543477248 ∧ (Valid f 220855883971472337274802897490479785861844270774222763167121122753773568 ∧ Valid f 205688069665150755269371147819668813123446446114004797505929216))) ∧ ((Valid f 3062454664140964921081856 ∧ (Valid f 39617141350613068326870450176 ∧ Valid f 2596148432327507295164778263085056)) ∧ ((Valid f 3060093480899530098507776 ∧ Valid f 39617105932864446804531347456) ∧ (Valid f 2596148432292089546543255923982336 ∧ Valid f 3024675732278007759405056)))) ∧ (((Valid f 2596188046370985495470617873350656 ∧ (Valid f 39617103571681205369708773376 ∧ Valid f 2596148432289728363301821101408256)) ∧ (Valid f 1042099321701955193688962416883243947735648641468141153692942336 ∧ (Valid f 13481014629427999723032058734945652410185006598810257490309080416256 ∧ Valid f 883423533430488017471474448922650693750815314872197019032052857921601536))) ∧ ((Valid f 1041295852679825698562341808436338678005155399107573938028281856 ∧ (Valid f 13481002577392667780604992170229959851465487682287804119362815655936 ∧ Valid f 883423533418435982139532021856085978058256595353280496578681911656841216)) ∧ ((Valid f 1029243817347883271495777092743779958486238876654202991763521536 ∧ Valid f 883437013390966088437299860225858506827422832624230665368031067044315136) ∧ (Valid f 13481001773923645651109865549621512946195757189045443552147150995456 ∧ Valid f 883423533417632513117402526729465369611351325622787254218114695992180736))))
def RootsRLLLLR (f : Nat → Bool) : Prop := (((Valid f 1208925819614629174706176 ∧ (Valid f 411376139330301510538742295639337626245683966408394965837152256 ∧ Valid f 3173430276488401583603712)) ∧ (Valid f 3031759282002312227192832 ∧ (Valid f 158459347343077711760024666112 ∧ Valid f 10384593720091969806097565595205632))) ∧ ((Valid f 3022314549036572936896512 ∧ (Valid f 2578412099646826286678016 ∧ Valid f 10384593719638622623742079654690816)) ∧ ((Valid f 2568967366681086996381696 ∧ Valid f 158458752324900870184727740416) ∧ (Valid f 10384593719496951629255990298279936 ∧ Valid f 2427296372194997639970816)))) ∧ (((Valid f 158458742880167904445437444096 ∧ (Valid f 10384593719487506896290251007983616 ∧ Valid f 139984046386112763159840142535527767382602843577165595931249318810242184324849556791522053118960402432)) ∧ (Valid f 1079862365742041465164198526053261268894920411822036785322524672 ∧ (Valid f 1031654224414271756897939663283026390819254322008553000263483392 ∧ Valid f 53920921774649605343110377029778359691339903054997165949621813379072))) ∧ ((Valid f 3533694130585209007492348777832692770753311859365447832264199817178120192 ∧ (Valid f 1028440348325753776391457229495405311897281352566284137604841472 ∧ Valid f 877388172165408690445911302418274780977122834605404888074551296)) ∧ ((Valid f 53920767508597356480043925001417494939730060923509762801509624446976 ∧ Valid f 3533694130430942955243485711380664409888560249523316344861051704989188096) ∧ (Valid f 874174296076890709939428868630653702055149865163136025415909376 ∧ Valid f 53920719300456028710335658742554724704851985257419949317724565405696))))
def RootsRLLLL (f : Nat → Bool) : Prop := RootsRLLLLL f ∧ RootsRLLLLR f
def RootsRLLLRL (f : Nat → Bool) : Prop := (((Valid f 3533694130382734813915716003114405547118325371447650255047567919930146816 ∧ (Valid f 825966154749121001673170005860418823979483775349652240356868096 ∧ Valid f 3533748050272855239106787356593495662194990320531450930204964541480042496)) ∧ (Valid f 53920716086579940192355152260120937083773063284450507048861906763776 ∧ (Valid f 3533694130379520937827198022607923113330704292525677285605299057271504896 ∧ Valid f 1766874025677965740468673401176689801414997580457243592279931817742565376))) ∧ ((Valid f 3291009114642412084309938365114701009975143137824076760094867456 ∧ (Valid f 41538375071378158723501671984398336 ∧ Valid f 41538377392515732383589687420256256)) ∧ ((Valid f 41538374916635653812829137622532096 ∧ Valid f 41538377508572611066594088192049152) ∧ (Valid f 41538375032692680069786128070213632 ∧ Valid f 14134776587338266044157033776452053794028592384279858021583203870982537216)))) ∧ (((Valid f 14134777377180453558335934010837261421556834775993073525701538278314868736 ∧ (Valid f 14134776534682170426692323520939150638508761886163639140152203956103151616 ∧ Valid f 14134777416672562934044879022556521802933246895578734300907454998681485312)) ∧ (Valid f 14134776574174229585587385439390706295158033329550256842695751856241508352 ∧ (Valid f 14134777364016467316580168767043618647413416397462515419476455083802099712 ∧ Valid f 14134777364016417099766285673775913922686275721263472346814086263573839872))) ∧ ((Valid f 13164036458569648337239753460458804039900572551296307040379469824 ∧ (Valid f 9951877347067627366183337984 ∧ Valid f 10561176550449210828938805248)) ∧ ((Valid f 10561175960153400470235250688 ∧ Valid f 657656236166168629747908608) ∧ (Valid f 9942206530806520691491340288 ∧ Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935202269119402974031486386176))))
def RootsRLLLRR (f : Nat → Bool) : Prop := (((Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947930250509257409358111242715136 ∧ (Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947934892784404729534142114430976 ∧ Valid f 3597072962304156408150762633070368203892260602275005581280059326464)) ∧ (Valid f 227079829777581966191170189938175912332942864732808243991212457984 ∧ (Valid f 227079628910326433818099371039267349628146692442158768710299418624 ∧ Valid f 3386448378967042034755640201549380319194999554458632106339628744704))) ∧ ((Valid f 3593782154056769528440237137450515045527620445819112644402466521088 ∧ (Valid f 3593781953189513996067166318551606482822824273528463169121553481728 ∧ Valid f 223788820662939554107573875419414191263506535986265831832706613248)) ∧ ((Valid f 3383157570719655155045114705929527160830359398002739169462035939328 ∧ Valid f 56539109456065668399065142695103655690745102885053889387256345054295359488) ∧ (Valid f 28269554841572749088323554442780110891284017638733805567669920738658222080 ∧ Valid f 28269554841572648654695788256244701441829736286335719422345183098201702400)))) ∧ (((Valid f 28269553156576082391408567276448479875733590506676850651246514453778268160 ∧ (Valid f 28269554736260457419766367745218895130790075290103281659483183268442931200 ∧ Valid f 52656145834278593348959013841835216159602290205185228161517879296)) ∧ ((Valid f 40397465188242448501981577216 ∧ Valid f 40387796142868772903406534656) ∧ (Valid f 40387793781685531468592316416 ∧ Valid f 773714885736604106642948096))) ∧ ((Valid f 164416272650831002591035392 ∧ (Valid f 39768826123226082765965361152 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866115518904106087081836544)) ∧ ((Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866114338312485369674727424 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791720059074890338021688700043264) ∧ (Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739556630509082761018361249792 ∧ Valid f 13746545071861355276162612551084106118625775421502926178414279786496))))
def RootsRLLLR (f : Nat → Bool) : Prop := RootsRLLLRL f ∧ RootsRLLLRR f
def RootsRLLL (f : Nat → Bool) : Prop := RootsRLLLL f ∧ RootsRLLLR f
def RootsRLLRLL (f : Nat → Bool) : Prop := (((Valid f 266572541755057508324242778555336952388504471334136829258892312576 ∧ (Valid f 266571738286035378831959502959702701569319782171538928135240155136 ∧ Valid f 13743254866215734993573440383700037588197111210873155910084000219136)) ∧ (Valid f 13743254062746712864081157108104403337377926521710558008960348061696 ∧ (Valid f 263281532640415096242787335575634171140655571541768659804960587776 ∧ Valid f 13535921291993263032261914266697811424569286491803324847302075482112))) ∧ ((Valid f 13535920488524240902769630991102177173750101802640726946178423324672 ∧ (Valid f 55947958417943134931261218573408007512830852471937597023035850752 ∧ Valid f 13532630282878620620180458823718108643321437592010956677848143757312)) ∧ ((Valid f 226156424344290143489962802942044850234211245302944607380236031061793964032 ∧ Valid f 113078219045417607675659039550901452966452722083301728472131609601654128640) ∧ (Valid f 6899601010582327999504781915646199712564320401121798307855309209600 ∧ Valid f 113078219045417205941147974804759815168635596673709383890832659039828049920)))) ∧ (((Valid f 113078212305430940887999090885574928904251013555073908806437984462134312960 ∧ (Valid f 113078219043772103118337833510173731476601331459377278575947524874688266240 ∧ Valid f 113078218940105316007101852854410672975488249645464919041031993483725897728)) ∧ (Valid f 210624583337114373395836055367340864638409160820740912646071517184 ∧ (Valid f 2658455992382229896588644925963239424 ∧ Valid f 812398150781030805436104704))) ∧ ((Valid f 2658456150799869298889651979460542464 ∧ (Valid f 159230037553082037858933407744 ∧ Valid f 2658455992343544270360976792406196224)) ∧ ((Valid f 2658456150683812420206647578688749568 ∧ Valid f 2658455992227487391677972391634403328) ∧ (Valid f 2658456150645126793978979445131706368 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615420669938962518977415882573280345849856))))
def RootsRLLRLR (f : Nat → Bool) : Prop := (((Valid f 276447979506051133062585906593819567162304669832428982628236918784 ∧ (Valid f 904625697442977542376610935462409102773306640037416531984703792104387641344 ∧ Valid f 276444765629962615093452804211282563885565913182037378133628289024)) ∧ (Valid f 904625751349706840219320876459199523352109183271843490140780115404819267584 ∧ (Valid f 54183174063472672556090243224790085107119992871338113701434059915264 ∧ Valid f 904625697429816719794129805105720433237032518322759689465622718783269371904))) ∧ ((Valid f 904625697429813505918041287136587330854495515046020932815231114288660742144 ∧ (Valid f 54143681954096963611078523964408708695000407210562907784713693298688 ∧ Valid f 904625697390321396542332342124868070473119102926435272040025197568294125568)) ∧ ((Valid f 904625697377160573959851211768179400936844981211778429520944124247175856128 ∧ Valid f 452312875786749336945546708086413208052046767137350306136467271202950348800) ∧ (Valid f 27203482948572222547901935058771034729061424996735134064217570672640 ∧ Valid f 452312848826802669794906913425107111803239933024439027473692770644871086080)))) ∧ (((Valid f 452312875780167318716261883923502322092641204641652506551730932295086899200 ∧ (Valid f 452312875760421264028407411417642691901952998581859676164127973934903590912 ∧ Valid f 842498333348457493583344221469363458553636643282963650584286068736)) ∧ (Valid f 52003153056542888579160866816 ∧ (Valid f 51993519428917834502924926976 ∧ Valid f 51993481649985971545897435136))) ∧ ((Valid f 12379438171785665706287169536 ∧ (Valid f 42099670521191709337129582592 ∧ Valid f 42089999114634792303866150912)) ∧ ((Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540679684435331622188523454464 ∧ Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667520872662696231469268718321664) ∧ (Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667535727943167656032567507812352 ∧ Valid f 17692477855821961437172432986553371358875196204916200953066926637056))))
def RootsRLLRL (f : Nat → Bool) : Prop := RootsRLLRLL f ∧ RootsRLLRLR f
def RootsRLLRRL (f : Nat → Bool) : Prop := (((Valid f 3618502806358596107304200646771725771271319650375643653525300190971529527296 ∧ (Valid f 17692465000317607365295900577023223345768241178314634535088492118016 ∧ Valid f 4215795531361283951923235381408670723066589465377181872241818730496)) ∧ (Valid f 4215782675856929880046702971878522709959634438775615454263384211456 ∧ (Valid f 3618502792878635629233234821360422563458243042857891619878964212762406813696 ∧ Valid f 4212504522246641539884597369210146738250489144668298556879369404416))) ∧ ((Valid f 14325762676038419803046833629510884212573563597228330134677238054912 ∧ (Valid f 14322484522428131462884728026842508240864418303121013237293223247872 ∧ Valid f 845802197967453977635530421697807605055811563581994156468115341312)) ∧ ((Valid f 3618502789508642295839404847072717603747379924847113718083776496988703424512 ∧ Valid f 1809251403602199152635827312180792133401268269618795033042455251537698488320) ∧ (Valid f 9269133599142530671442879536277220117315093795437122423596179783680 ∧ Valid f 1809251403602192724883650276242525928636194263065317519741672042548481228800)))) ∧ (((Valid f 1809251403600553648078506106161473127302006277210744872688013593856473825280 ∧ (Valid f 1809251396862212485848167363536874324729655959306441502918504053443919872000 ∧ Valid f 1809251401917202485938912325036939653545836710613406082144861393650846793728)) ∧ (Valid f 3369993333393829974333376885877453834214546573131854602337144274944 ∧ (Valid f 170835725421382477936616013824 ∧ Valid f 42535295877535393952003296811552866304))) ∧ ((Valid f 12418086019081470883118710784 ∧ (Valid f 42535295877496708325775628678499139584 ∧ Valid f 42535296033515838901961211448842518528)) ∧ ((Valid f 42535295875059513873432536262291488768 ∧ Valid f 573374653997517877902705223825521735199141247292070280934397209846730719022211591058743448597580444860416) ∧ (Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670144130369896795676478135074816 ∧ Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670064921550195645172951386423296))))
def RootsRLLRRR (f : Nat → Bool) : Prop := (((Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670142911772670624130270031249408 ∧ (Valid f 58145549037502136705587991034846537444069954548028178051286448472064 ∧ Valid f 58132385001043567057433438986052441504805553265192644789836651167744)) ∧ (Valid f 14474011158890180131147230242339949342466024180000736207879231090068369178624 ∧ (Valid f 4225655703200857116436648565473638961571126307036568466536219541504 ∧ Valid f 14474011158877016094688660594185397293671928240736334925043697828618571874304))) ∧ ((Valid f 57303050704153679212187334518043536850294254388913320538708952219648 ∧ (Valid f 14474011158047681797798772748939292825663023586225036048764373577490872926208 ∧ Valid f 14474011158034569183357619388290870414989519699388454872335105987954813698048)) ∧ ((Valid f 7237005608090059110429878046848086872584847139341474408136874330892135301120 ∧ Valid f 30757796896456691483896436484088654530126669457715543019126060482560) ∧ (Valid f 7237005608090033399421169903095022053524551113127564354933741494935266263040 ∧ Valid f 7237005608083477092200593222770810848187799169709273766719107700167236648960)))) ∧ (((Valid f 7237005581130112443279238252272415637898397898092060287641069538517020835840 ∧ (Valid f 7237005607668809943755649300147758614183346842453624328579445574603387174912 ∧ Valid f 13479973333575319897333507543509815336858186292527418409348577099776)) ∧ ((Valid f 200701028869142277068020514816 ∧ Valid f 170141183661015518095918908249542230016) ∧ (Valid f 200546286364231604535805607936 ∧ Valid f 198225148790571516520369750016))) ∧ ((Valid f 170141183502713935572300905596816719872 ∧ (Valid f 42244703840613601883080097792 ∧ Valid f 170141183502559193067390233064601812992)) ∧ ((Valid f 170141183500238055493730145049165955072 ∧ Valid f 2293498615990071511610820895302086940796564989168281123737588839387007946680335200543178988888573318529024) ∧ (Valid f 2293498615990071511610820895302086940796564989168281123737588839386922876088604965927313145236716450217984 ∧ Valid f 2293498615990071511610820895302086940796564989168281123737588839387007946680333962603139703508299493146624))))
def RootsRLLRR (f : Nat → Bool) : Prop := RootsRLLRRL f ∧ RootsRLLRRR f
def RootsRLLR (f : Nat → Bool) : Prop := RootsRLLRL f ∧ RootsRLLRR f
def RootsRLL (f : Nat → Bool) : Prop := RootsRLLL f ∧ RootsRLLR f
def RootsRLRLLL (f : Nat → Bool) : Prop := (((Valid f 2293498615990071511610820895302086940796564989168281123737588839387007946680255972380664724550980848320512 ∧ (Valid f 57896044686900462713010549484594835865653432475464303839284616096750078263296 ∧ Valid f 68242365001225056980981632757683891601745864235913965602621479714816)) ∧ (Valid f 57896044686110620525496370584360450658025904233072590623780497762342745931776 ∧ (Valid f 67452522813710878080747247550056363359354151020409847268214147383296 ∧ Valid f 57896044686057964379662091991742242462849520476014985492438364716543556714496))) ∧ ((Valid f 57896044633033225524543548488609764705456006344349462541903745690170013253632 ∧ (Valid f 14375127812758055984996561597486465470631022938533095196041414705152 ∧ Valid f 14322677354993442542402871954792449923284698232816024837897177792512)) ∧ ((Valid f 57896044632980569378709269895991556510279622587291857410561612644370824036352 ∧ Valid f 57896044632190932879264756145781689855134462554611424620682556997618444009472) ∧ (Valid f 57896044632190727191195090995757171302652094344900144195057494309963491704832 ∧ Valid f 28948022350216648940244906563016285897076451348627723220119190545205978726400)))) ∧ (((Valid f 40887600084352160311209684343091680911768503418433865298141679452160 ∧ (Valid f 28948022350216546096210073988004026620835267243772083007306659201378502574080 ∧ Valid f 28948022350190320867327767266707181799488259470098920654448124022306384117760)) ∧ (Valid f 28948022349795399773570677816589989195674495348903064046696064855102717952000 ∧ (Valid f 28948022323256702273094266768714646219389546404541500005757688819016351612928 ∧ Valid f 53919893334301279589334030174039261347432745170109673637394308399104))) ∧ ((Valid f 207976344451583115441402281984 ∧ (Valid f 198691794156942763379658850304 ∧ Valid f 168981233214093636782079868928)) ∧ ((Valid f 168362263194450946653220241408 ∧ Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043695354361644673692604563456) ∧ (Valid f 70770682753549090064021992088017809193549995477101819552828651208704 ∧ Valid f 67611314003492374463084451257507696223983142615085346215199321882624))))
def RootsRLRLLR (f : Nat → Bool) : Prop := (((Valid f 231584178542033080267297230107064430908680324690626480503199416008516959207424 ∧ (Valid f 57501334003310884540084320599875334721369213456632631534785468039168 ∧ Valid f 231584178531923100267115740184064300251047963188012551344746701328103105363968)) ∧ (Valid f 57290709419973770169611487819169799693138792931264099351588711170048 ∧ (Valid f 231584178528763731517059024583126759420537850218445698482730227990473776037888 ∧ Valid f 54131340669917054568673946988659686723571940069247626013959381843968))) ∧ ((Valid f 115792089299766384383025396722014799907017453948949040444699490001375471861760 ∧ (Valid f 215679573337205118357336120696157045389730980680438694549577233596416 ∧ Valid f 41551685199581017436959686017417216)) ∧ ((Valid f 41703803271608404965139290402062336 ∧ Valid f 41541543994779339175700302068187136) ∧ (Valid f 41711409175209774341548270621294592 ∧ Valid f 14139305789267155944151884064477967424573042215267938481149675016862826496)))) ∧ (((Valid f 14191068886868085172557644733445045115466425532559216380313393948541321216 ∧ (Valid f 14135854916093810879072049779992939598162202322113182106715649467027030016 ∧ Valid f 14135854916093760662258178378559927559070162290260515018136251002211270656)) ∧ (Valid f 14193657041748131633977932766893399000011094698423780275271579895125245952 ∧ (Valid f 14138443070973857340492337813441293482706871487977746001673835413610954752 ∧ Valid f 14138443070973807123678466412008281443614831456125078913094436948795195392))) ∧ ((Valid f 14190206168574786568898098482408371173600254805269023900837554345289449472 ∧ (Valid f 862718293348820473429344482784628181558923922721754778198308934385664 ∧ Valid f 692137227725203549027558655787008)) ∧ ((Valid f 692137227724613253217337389088768 ∧ Valid f 43100120408350095461384053587968) ∧ (Valid f 166805071881632384321155546688258048 ∧ Valid f 651572408517900208179801592168448))))
def RootsRLRLL (f : Nat → Bool) : Prop := RootsRLRLLL f ∧ RootsRLRLLR f
def RootsRLRLRL (f : Nat → Bool) : Prop := (((Valid f 166156034774315530867589372086059008 ∧ (Valid f 146783911423364576743092537299333564210980159306769991919205685720763064153087430630151316516801635413917696 ∧ Valid f 146783911423364576743092537299333564210980159306769991919205685720763064153087430630151021368896524780568576)) ∧ (Valid f 146783911423364576743092537299333564210980159306769991919205685720763064152762912076492889790018548112818176 ∧ (Valid f 235737773657565194364568379920899650610283190830694765774769968019144704 ∧ Valid f 221934280963984066789745636248740188598763490801000913721073909412921344))) ∧ ((Valid f 1078397866886892847365822440318119381870649016863819330095983355756544 ∧ (Valid f 56774628166992526535911731067573596000044378793695121101086319580500983808 ∧ Valid f 235522094084428856501743417584646238826436739000629716569143988241563648)) ∧ ((Valid f 235522094084227989246257811852598082458276611589961362251550128978526208 ∧ Valid f 56553772283895429361969351253765173930827485951910984006695341654443819008) ∧ (Valid f 56553772283895228494713865648033125774459325824500315652377747795180781568 ∧ Valid f 14666210987130815303877998044176013241383769805824267860572202921361408)))) ∧ (((Valid f 56760824674299146275592393929633484694401019221076095603350217381157797888 ∧ (Valid f 56760824674298945408336908323901436538032859093665427249032623521894760448 ∧ Valid f 221718601390847728926920673912486776814917038970935864515447929635340288)) ∧ (Valid f 56539968791201848234394528510093014468815966251881290154641645595837595648 ∧ (Valid f 28387853282429706714379525060980759765266433462398668999679893287007682560 ∧ Valid f 28387853282429606280751782258114735687082353398693334822521096357376163840))) ∧ ((Valid f 118300245975557441046788433120260806473382371346089130262508561246453760 ∧ (Valid f 28277425340881057693780592351210524652473906977801266275325607394347581440 ∧ Valid f 28380951536082916150592113689144680034260673612383822073653045257704570880)) ∧ ((Valid f 28387745442643038111820369776946608981190430172778302297918283367487373312 ∧ Valid f 3450873173395281893717377931138512726235695690887019112793235737542656) ∧ (Valid f 2647488278576657105025864644427776 ∧ Valid f 2646854453278904173566551115431936))))
def RootsRLRLRR (f : Nat → Bool) : Prop := (((Valid f 2646854453276542990325666048638976 ∧ (Valid f 50706024011490359301852706635776 ∧ Valid f 2606923459371714947419404964462592)) ∧ (Valid f 2606289634071600832719206368673792 ∧ (Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287924553842959292263134841012224 ∧ Valid f 587135645693458306972370149197334256843920637227079967676822742883052256610989850339210432976751228170010624))) ∧ ((Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287607641194082826533478076514304 ∧ (Valid f 900893577829505779378592976147847978590258818023615770028558240087801856 ∧ Valid f 17470045440313614587131297985967076250046941244393975194271098806992896)) ∧ ((Valid f 227057102189889362760922315735120721847462808520947462085014303176661139456 ∧ Valid f 900677898256972043282365135164922802591040302169496546945600807623458816) ∧ (Valid f 900677898256168574260422712236730177118399792526823129675225370571309056 ∧ Valid f 17254365867779878490903457003041900250828425390274752111313666342649856)))) ∧ (((Valid f 887090085136728120825852959561064908731527181380536098415124588057853952 ∧ (Valid f 887090085135924651803910536632872283258886671737862681144749151005704192 ∧ Valid f 3666552747535956034391281399184006391315304601314303580837446777044992)) ∧ ((Valid f 227043298697196585102369575718533938777604076884304382413400869524631191552 ∧ Valid f 227043298697195781633347633295605746152131436374661708996130494087579041792) ∧ (Valid f 886874405563390915707682695649947107259668155883743458061791718541361152 ∧ Valid f 226159875164807392937578114040372057875263865007525160618566582383350382592))) ∧ ((Valid f 113530384371318449358478259972155163749140296876945094352184312332036341760 ∧ (Valid f 113530384371318047623967288760691067436403976622123757643549124613510266880 ∧ Valid f 452172225501852265147313460713167913968092512734774874514773428991426560)) ∧ ((Valid f 113088672605123853276082529133074223297970190938555483454767168761395937280 ∧ Valid f 113523482624971658794690918752397675901474610803802217807742407787495292928) ∧ (Valid f 13803492693581127574869511724554050904942782763548076451172942950170624 ∧ Valid f 10437835042279240891923854193065984))))
def RootsRLRLR (f : Nat → Bool) : Prop := RootsRLRLRL f ∧ RootsRLRLRR f
def RootsRLRL (f : Nat → Bool) : Prop := RootsRLRLL f ∧ RootsRLRLR f
def RootsRLRRLL (f : Nat → Bool) : Prop := (((Valid f 2658509232895041331442476982095314944 ∧ (Valid f 53241325209585634865060557881344 ∧ Valid f 2658506697593840874983676187712159744)) ∧ (Valid f 2658499091690239505607267207492927488 ∧ (Valid f 2668881150106108704405525206744956928 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209025119847643394446992867638546536595456))) ∧ ((Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449074371528762637542044110113734656 ∧ (Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449070568576961952853839620004118528 ∧ Valid f 3551811213717093889108611235624314223467651954803185180950514028672712704)) ∧ ((Valid f 904643814250693101976590336614512757295484439361368853822969676687908798464 ∧ Valid f 18117084163539106030534214689561115997366486256991670694867211758075904) ∧ (Valid f 18117084160325229942764522976790614106804447686298001613365463549476864 ∧ Valid f 908176645661956521815283502271515809698957850766498570440893493774966063104)))) ∧ (((Valid f 3550948495423745068635930179979843017580215852816014619537182550606741504 ∧ (Valid f 904642951532402967032205425250581056591487565297952376930637846958051426304 ∧ Valid f 17254365870190285557853159045089910109930384269821109281535733692104704)) ∧ (Valid f 908174057507076475353863214238067455814413181600634006545935307828382138368 ∧ (Valid f 3548360340543698607215642146531489133035546686951450724578996604022816768 ∧ Valid f 904640363377522920570785137217132702706942896132087813035679661011467501568))) ∧ ((Valid f 904640363377519706694697367525419932205052334093517119366598159263258902528 ∧ (Valid f 14666210990143824137565125596736025565261218405257214323349787108179968 ∧ Valid f 904639500659229571750312456161488231501055460030100642474266329533401530368)) ∧ ((Valid f 454095655936473332819710159554137116151114495849134738459155389862306119680 ∧ Valid f 454095655936471725881666274708280730900169214829849391624614638988201820160) ∧ (Valid f 1782807353206944446386373508369132810425678392293460548477234250126458880 ∧ Valid f 452328808871694948490127236197813354346434072095576294869486815579744501760))))
def RootsRLRRLR (f : Nat → Bool) : Prop := (((Valid f 454095224577326658409473819026314880548170777798141153178448724123273134080 ∧ (Valid f 454093930499886635178763675009590703605898443215208871230969631149981171712 ∧ Valid f 55213970774324510299478046898216203619771131054192305804691771800682496)) ∧ (Valid f 3407444813451259563086095377760256 ∧ (Valid f 3407444813413480631231934309072896 ∧ Valid f 10634635262663510828979277329455906816))) ∧ ((Valid f 811296384183845748829643306172416 ∧ (Valid f 2759041531434520224220531688210432 ∧ Valid f 2759041531396741292366370619523072)) ∧ ((Valid f 10636582373985461389339976265579364352 ∧ Valid f 2758407706134406109528579429629952) ∧ (Valid f 162893102167106409964079616622592 ∧ Valid f 10633986225556193975525719813507776512)))) ∧ (((Valid f 9394170331095332911557922387157348109502730195633279482829163886128836105777130925952249778674892264118943744 ∧ (Valid f 9394170331095332911557922387157348109502730195633279482829163886128836105777130925952230889208965183584600064 ∧ Valid f 9394170331095332911557922387157348109502730195633279482829163886128836105776806407398591351948113506144878592)) ∧ (Valid f 3619662282052391921702882320506359660690698807108592251174316804316883582976 ∧ (Valid f 1159493386273670220643110907066875972750515608144802565217566412280692736 ∧ Valid f 1159493386260814716292032140215793965188267453862027888891559419446296576))) ∧ ((Valid f 276285533444959756618740725965030864319914602579598734410605147681980416 ∧ (Valid f 3618778858520015585042444743678192537129523794460974619319206263558919684096 ∧ Valid f 3618778858520002729538093664911341455121961546306691844642880256566085287936)) ∧ ((Valid f 276069853884478055854455312048670404013254806244396033781018661482397696 ∧ Valid f 938853182736853880212477288743625307755221063907955843706207473166712832) ∧ (Valid f 3619441426169294623661687401474120049565396852768020201752175858891570020352 ∧ Valid f 938637503176372179448191874827264847448561267572753143076620986967130112))))
def RootsRLRRL (f : Nat → Bool) : Prop := RootsRLRRLL f ∧ RootsRLRRLR f
def RootsRLRRRL (f : Nat → Bool) : Prop := (((Valid f 55429650360517219774900460576501746580208416290323988595666715202813952 ∧ (Valid f 3618558002636918287001249824645952926004221840120402569897065318133606121472 ∧ Valid f 1809858855851376219461327113905791454374051267189172586107644107841119191040)) ∧ (Valid f 1809858855851369791709151574522365913370270143112031198769481104344701992960 ∧ (Valid f 607461518310665968031969722719521011295997361807474464931485392400547840 ∧ Valid f 1809858748011589550858769431815407733140116813213863597419166311101602201600))) ∧ ((Valid f 1809417144085181623378932786108282351589682636788222382841925833965720043520 ∧ (Valid f 1809748427909827570440729654389671648811400290018886561396573635128462409728 ∧ Valid f 220855883097298041197912187592864814479084524216769223218767087202729984)) ∧ ((Valid f 11198425402416178532821876116291584 ∧ Valid f 11195890101215722074054067081969664) ∧ (Valid f 42536109696802654456197586812428877824 ∧ Valid f 813831685346523275796067829940224)))) ∧ (((Valid f 42536107161501453999738819003394555904 ∧ (Valid f 11036166125586965169465482478092288 ∧ Valid f 42535947437525976358561647063065427968)) ∧ (Valid f 42535947437525825242834230418790678528 ∧ (Valid f 42535944902224775902102879254031106048 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107306759232780014474132221398614016))) ∧ ((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344401839658826674126048013236849099145216 ∧ (Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107225629594365407792454024579514368 ∧ Valid f 3810626701721740031137414580459702677934568541259574676769108687065186304)) ∧ ((Valid f 14477820918647952819157037111321965399708501095357708558310647714360678416384 ∧ Valid f 3809763983428391210675957857389932806458936738787665168946734770929270784) ∧ (Valid f 14474288087236689399318343945664962347305027683952578841692723897273621151744 ∧ Valid f 276932572216393389387107267791208433234517950789047256326945655209590784))))
def RootsRLRRRR (f : Nat → Bool) : Prop := (((Valid f 276932572164971371982792200386880402985525333657948551022917683872006144 ∧ (Valid f 14474287224518447472515286804009296905463801044767238030890205551328822820864 ∧ Valid f 14474287224518396050497882488941892577433552052150106932184901523357485236224)) ∧ (Valid f 276069853923044568925650544721438561758886148317137748504571739073675264 ∧ (Valid f 3755412730947415520849909154974501231020884255631823374824829892666851328 ∧ Valid f 14474232873265915074808056440239477145858113999666951090390779618479222816768))) ∧ ((Valid f 221718601442068879099601842306006986320833665161295954382666860811255808 ∧ (Valid f 14474232010547673148004999298583811704016887360481610279588261272534424485888 ∧ Valid f 7239021318624697444018062370271429195969058002218360121237266679911048806400)) ∧ ((Valid f 7239021318624671733009360212737727031953933505909794571884614665925380014080 ∧ Valid f 2015741292435230044881793539141462518036922908899674666416190116174233600) ∧ (Valid f 7239020887265550769607831641909894311033320186317124166483355492952980848640 ∧ Valid f 7237254471559919059688485059081392784831583480614559308174393584409452216320)))) ∧ (((Valid f 7238993711639310281762918617558686595245601160075546245586294540513849638912 ∧ (Valid f 883423532389192164791648750371459257916338096867076892875068348810919936 ∧ Valid f 13143001423166282434858556321693696)) ∧ ((Valid f 170154164202615568800758770694195511296 ∧ Valid f 170143952009380130184700172515684646912) ∧ (Valid f 2768548910898453013009537288896512 ∧ Valid f 170143941868175328358865101279547359232))) ∧ ((Valid f 170143789750103300971336921675162714112 ∧ (Valid f 170143779608899103608411517016124424192 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413406757440271754965850029591363584)) ∧ ((Valid f 150306725297525326584926758194517569752043683130132471725266622178061377607342815027205655889122268540393488384 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413401686837870842048314411522719744) ∧ (Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413325627801857148284224609330397184 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692408214460581736927337389902006321152))))
def RootsRLRRR (f : Nat → Bool) : Prop := RootsRLRRRL f ∧ RootsRLRRRR f
def RootsRLRR (f : Nat → Bool) : Prop := RootsRLRRL f ∧ RootsRLRRR f
def RootsRLR (f : Nat → Bool) : Prop := RootsRLRL f ∧ RootsRLRR f
def RootsRL (f : Nat → Bool) : Prop := RootsRLL f ∧ RootsRLR f
def RootsRRLLLL (f : Nat → Bool) : Prop := (((Valid f 57900516950290817997119750226142709439128180651434248430216537319653586763776 ∧ (Valid f 4472331632720285334305612284407571520012016958564857649733401294590181376 ∧ Valid f 4420568535119356105899851615440493829118633641273579750569682362911686656)) ∧ (Valid f 57900461736320043672609498638581463281951384740907069514286084105057364606976 ∧ (Valid f 57896986707034434623742477348519154740609251909194983277493571688513113423872 ∧ Valid f 942088376336911957032734660852873001083274719299704926767770154116841472))) ∧ ((Valid f 57896983256161466916530248781896492973244345352453620034283498304733920100352 ∧ (Valid f 57896983256161261228460631521626875661123349381985095639462282192848569761792 ∧ Valid f 938637503369204744804168038191105636176717977936461716694386374923517952)) ∧ ((Valid f 57896931493063865987301843021227525895553451969136328756384334585802241605632 ∧ Valid f 57896931493063660299232225760957908583432455998667804361563118473916891267072) ∧ (Valid f 886874405768275516398407369224027945283334660645183817530667443245023232 ∧ Valid f 57896928042190692592019997194335246816067549441926441118353045090137697943552)))) ∧ (((Valid f 28950701912348293136318050371513140704023320143875147583436039950749631774720 ∧ (Valid f 28950701912348190292283241741378332047962822158640885386025431894806956605440 ∧ Valid f 2679603019244280425328064583989770219235826637305797152637991570133483520)) ∧ (Valid f 28950700186911706438677127458067001164280368880270203764420395202917359943680 ∧ (Valid f 28950674305362905974062924577732517625434922188611558125470813343451520696320 ∧ Valid f 28948935065283514751988491019255223815020904509150571188058912387347123273728))) ∧ ((Valid f 3533694129556768659166595001485837031665352387468307571500273395243679744 ∧ (Valid f 13629779256071774164121811213615104 ∧ Valid f 13021306967962224051403393675034624)) ∧ ((Valid f 680577714584025681847459770362708885504 ∧ Valid f 12980742148754920711118449125883904) ∧ (Valid f 11074195646011663690704457551577088 ∧ Valid f 680575159000415621736986353009046847488))))
def RootsRRLLLR (f : Nat → Bool) : Prop := (((Valid f 4637973545866011143816758960527645695325820481789867697886006210067431424 ∧ (Valid f 231588609395787030389093503130639397556880442943241261467083582356377938427904 ∧ Valid f 4430921155462294230193716284659334931752287212624756101231130483353452544)) ∧ (Valid f 231588595592295159560244588864148750487420816716275808494243288821261165133824 ∧ (Valid f 3768353506170400106599979721880740488316980751296398991935528157868720128 ∧ Valid f 231587933024645867666120995127585971892977381409814480137133993218935680401408))) ∧ ((Valid f 3754550013476818979216672152764422544706871911745846866777545499694071808 ∧ (Valid f 231587725972255463949207372084910103582213807876545315025537338343208966422528 ∧ Valid f 3547497623073102065593629476896111781133338642580735270122669772980092928)) ∧ ((Valid f 20769187434139310514121985316880384 ∧ Valid f 7067388259113537318333190002971674063309935587502475832486424805170479104) ∧ (Valid f 872305872233851041593123383308976128 ∧ Valid f 10841515840620720088371676335411560448)))) ∧ (((Valid f 207692508166693219255920601520406528 ∧ (Valid f 207691874351064511698136886566453248 ∧ Valid f 207691874341393105143471652982489088)) ∧ (Valid f 11339976339040063540710603983016689664 ∧ (Valid f 706153006586036671594848249125535744 ∧ Valid f 706152372770407964037064534171582464))) ∧ ((Valid f 706152372760736557482399300587618304 ∧ (Valid f 10675362974972905718373401201228120064 ∧ Valid f 10675362341157277010815617486274166784)) ∧ ((Valid f 10675362341147605604260952252690202624 ∧ Valid f 41539008703250141699861752383012864) ∧ (Valid f 41539008693578735145196518799048704 ∧ Valid f 41538374877950027587412803845095424))))
def RootsRRLLL (f : Nat → Bool) : Prop := RootsRRLLLL f ∧ RootsRRLLLR f
def RootsRRLLRL (f : Nat → Bool) : Prop := (((Valid f 2404907604760405225358828131112281116032698930082119547604265954848982041723132880530435988429265998613575630848 ∧ (Valid f 296830306882768567369993980124810310659017294675103984964429841817160122368 ∧ Valid f 3689176671257266480169925181551213861047786376676292384557913748298990092288)) ∧ (Valid f 70674098270708710388450257365837436790144744972180138649444096880586784768 ∧ (Valid f 70673882594426382297974312114026678998214056884990230056131407778402009088 ∧ Valid f 70673882591135373184098147800149685062278529388599912916673617612796592128))) ∧ ((Valid f 3858793989475991375809921741622534038567224830776351804537587943623081590784 ∧ (Valid f 240291416489433606028446817437157614309583199072239558629118292204678283264 ∧ Valid f 240291200813151277937970872185346856517652510985049650035805603102493507584)) ∧ ((Valid f 240291200809860268824094707871469862581716983488659332896347812936888090624 ∧ Valid f 3632637780863931518828378018863561164698352281073427958222602198686508253184) ∧ (Valid f 3632637565187649190737902073611750406906421592986238049629289509584323477504 ∧ Valid f 3632637565184358181624025909297873412970486065489847732489831719418718060544)))) ∧ (((Valid f 14134992201091420956427149426373982648779961282125803720819858165920169984 ∧ (Valid f 14134992197800411842550985112496988712844433785735486581362068000314753024 ∧ Valid f 14134776521518083752075039860686230920913745698545577988049378898129977344)) ∧ (Valid f 1964734043874995547656890329421557179075831725136036284755054284895728697344 ∧ (Valid f 56539106072908298546665520023773392506645638199492921144004374323898875904 ∧ Valid f 45401443731028532783870659902700519424))) ∧ ((Valid f 2866150401212425307407636967135903744 ∧ (Valid f 2866147865949910477176502107320090624 ∧ Valid f 2866147865911224850957841172984233984)) ∧ ((Valid f 42742990274759901494521848775546241024 ∧ Valid f 42742987739497386664290713915730427904) ∧ (Valid f 42742987739458701038072052981394571264 ∧ Valid f 207694409681279187827690980165812224))))
def RootsRRLLRR (f : Nat → Bool) : Prop := (((Valid f 207694409642593561609030045829955584 ∧ (Valid f 207691874380078731377895186014142464 ∧ Valid f 15449310734422192577876353346496079502395519194280412169815324624102667321344)) ∧ (Valid f 975300442475961498750453649754573805364952667463963186181446018429054091264 ∧ (Valid f 975299579770832186388549868747330774197229915115203551808195262020314988544 ∧ Valid f 975299579757668149933045211491822798453487805129642283250364101357893320704))) ∧ ((Valid f 14544685899973953149950178455460188006920028995468716784555381644356373970944 ∧ (Valid f 14544685037268823837588274674452944975752306243119957150182130887947634868224 ∧ Valid f 14544685037255659801132770017197437000008564133134395881624299727285213200384)) ∧ ((Valid f 70674745322592758462374977711439278721739716303508166548252282274021638144 ∧ Valid f 70674745309428722006870320455931302977997606317946897990421121611599970304) ∧ (Valid f 70673882604299409644966539448688271810274853969187263617170365202860867584 ∧ Valid f 226156424291633194186662080095093570026582552797971684576017497295595503616)))) ∧ (((Valid f 173505791824799800034975065337218727936 ∧ (Valid f 3364618505535370129122973594960265216 ∧ Valid f 3364608364485310808198434155697012736)) ∧ ((Valid f 3364608364330568303323790418353586176 ∧ Valid f 170847345974434770115002663190283681792) ∧ (Valid f 170847335833384710794078123751020429312 ∧ Valid f 170847335833229968289203480013677002752))) ∧ ((Valid f 706162514120280888226032008761966592 ∧ (Valid f 706162513965538383351388271418540032 ∧ Valid f 706152372915479062426848832155287552)) ∧ ((Valid f 59040961516634490757355469284825365124891201897995683104591592822394182434816 ∧ Valid f 1144920348849566440851870497859342336768935790729887170056078399699729514496) ∧ (Valid f 1144916898029049191404255373830370212098044781334848632563075374064773103616 ∧ Valid f 1144916897976393045582236744808338309123076341392603558331750731415086432256))))
def RootsRRLLR (f : Nat → Bool) : Prop := RootsRRLLRL f ∧ RootsRRLLRR f
def RootsRRLL (f : Nat → Bool) : Prop := RootsRRLLL f ∧ RootsRRLLR f
def RootsRRLRLL (f : Nat → Bool) : Prop := (((Valid f 58136339270341131375890714681822921983300256368349852283226608028594473009152 ∧ (Valid f 58136335819520614126443099557793949858629365358954813745733605002959516598272 ∧ Valid f 58136335819467957980621080928771917955654396919012568671502280360309829926912)) ∧ (Valid f 240294651735689809939500770827927070507099251689017811198090580265063677952 ∧ (Valid f 240294651683033664117482141805895167532130811746772736966765937615377006592 ∧ Valid f 240291200862516414669867017776923042861239802351734199473762911980420595712))) ∧ ((Valid f 904625697166532776746648320380374280106330211191886738304069989182382014464 ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335177780578243215408864700846309376 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335157498478124573559785822319804416)) ∧ ((Valid f 153914086704665934422965000391185991426092731525255651046673021110334850669914052810859949264761855602337802878976 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254252101031151170983173721828303568896) ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254002870781941499257004258004501004288 ∧ Valid f 232714974399583250399202855287363008110720463927499468552886106309701983535104)))) ∧ (((Valid f 232714960596301181401412394791247119612036899889919314402914094207162157891584 ∧ (Valid f 1130795925161484135397999643383028459547835460856130664772036516384346210304 ∧ Valid f 232488817975502241788353307580663750596061886853337179517047638938445150158848)) ∧ (Valid f 904639500869850941260377420595643332989384626924861332008270574528766148608 ∧ (Valid f 116838069601516658028916641750581495919348978016018797728452679152856895324160 ∧ Valid f 116838069601411345737272604492537432113399041136134307579990029867557521981440))) ∧ ((Valid f 116838062699770311238377374244479487864057259117344230505004023816287609159680 ∧ (Valid f 1045980364200462605370176670547442287812726902812638635932994970898703319040 ∧ Valid f 116809800048480203879667828919223463444829471826103192772060633279591151042560)) ∧ ((Valid f 116724991389370841431847830639187803356069752599053163062070796181929105293312 ∧ Valid f 3618502788666131106986593281521497120425320844767546953216279956729528057856) ∧ (Valid f 223351841666734145268867830097731649536 ∧ Valid f 53210820465541742750543917959857831936))))
def RootsRRLRLR (f : Nat → Bool) : Prop := (((Valid f 53210658208740793615751286931645792256 ∧ (Valid f 53210658206264913537756987134150967296 ∧ Valid f 180816708060893666549309395746770911232)) ∧ (Valid f 180816545804092717414516764718558871552 ∧ (Valid f 180816545801616837336522464921064046592 ∧ Valid f 10675524602900314896192852580685053952))) ∧ ((Valid f 10675524600424434818198552783190228992 ∧ (Valid f 76002693338506980321355125291957382876835047308001625102559012354803332284416 ∧ Valid f 18106703933819656934079932265660327166403674584053120445922661651040557858816)) ∧ ((Valid f 18106648720691380942918090281196773171669418433732503846034613240881255284736 ∧ Valid f 18106648719848882609765792216844262724069923394656582658333418958486268542976) ∧ (Valid f 61528737397813230217919051643918292611379918833668331960719255654007981473792 ∧ Valid f 61528682184684954226757209659454738616645662683347715360831207243848678899712)))) ∧ (((Valid f 61528682183842455893604911595102228169046167644271794173130012961453692157952 ∧ (Valid f 3632692779997630839482016633157682906214289959399210704194856540085904474112 ∧ Valid f 3632692779155132506329718568805172458614794920323289516493662257690917732352)) ∧ (Valid f 3632637566026856515167876584341618463880538770002672916605613847531615158272 ∧ (Valid f 14474011154664524427946373126085988481701283379070187812865119826918112231424 ∧ Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718963881189429126580865075404618004955136))) ∧ ((Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718963880864915524682595490142561580875776 ∧ (Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718963798112684341783780160437776333930496 ∧ Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718623598822513139877558842318285833240576)) ∧ ((Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718958564277450938677530601697476480073728 ∧ Valid f 18092734802583746166367994294128455352765367373698090636352584262149539364864) ∧ (Valid f 246058410488550005906523371029982773938890649684177951089034702777728513343488 ∧ Valid f 14530771119990523357928066532630731624857159837596842816779426160343617896448))))
def RootsRRLRL (f : Nat → Bool) : Prop := RootsRRLRLL f ∧ RootsRRLRLR f
def RootsRRLRRL (f : Nat → Bool) : Prop := (((Valid f 14474232013917615060166038729530293327830154030797781312132329192460258377728 ∧ (Valid f 132103731768976784870001501478807016466735282136442154513429920838703151841280 ∧ Valid f 132103731767291788203696905350101995571536292058290312138027532273913178357760)) ∧ (Valid f 132103621341035236221373221381174887582067779757649078938251435453594573209600 ∧ (Valid f 132075462215940330721120487577256797318221779233042623761106372354761472081920 ∧ Valid f 16311642531660589446822835328580776161205034309752069624978734046069024358400))) ∧ ((Valid f 130294480374643719316900523696507935454267675464991999851319793303858511347712 ∧ (Valid f 57896044618658097711785492504343953926805133516280751251460479307672448925696 ∧ Valid f 851373127448667884008702687357725310976)) ∧ ((Valid f 850708513490389507329382952624357113856 ∧ Valid f 180777603614791907385864194243063447552) ∧ (Valid f 170808393646405038339085641290960863232 ∧ Valid f 170143779648512580411857109797675466752)))) ∧ (((Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874818726921024078983219286509833309650944 ∧ (Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874818726921004271942595332111453351051264 ∧ Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874818725622949864349516991063227654733824)) ∧ (Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874818394614025132754255672244086666952704 ∧ (Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874813410009040939319732282967610615660544 ∧ Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874478444554103140519760523588419968827392))) ∧ ((Valid f 293099609305489008858078847451991638212847562426851115534356070323130755710976 ∧ (Valid f 289481106530302851084667574067803648635942690742868420119393307063435275534336 ∧ Valid f 61515430844336591344512197331949330049817408432388559666711188547856301555712)) ∧ ((Valid f 58123084479962093431712266130522926499428639350387371267117704641374471585792 ∧ Valid f 57896928055670460240664154918121173311320616123191125248529316769841033510912) ∧ (Valid f 175610905174219369883594776452062013045713183705037654994387802821542396559360 ∧ Valid f 175610463469193161954300040576353581087839134502472722195283415540267975966720))))
def RootsRRLRRR (f : Nat → Bool) : Prop := (((Valid f 175497826968813539953289105360681220032455132404046901486703163144935571456000 ∧ (Valid f 173801653786626290996889139759968018257260747863046307286906421191694656471040 ∧ Valid f 59818815943643161126811451392040858964198106707806377060565361933905169481728)) ∧ (Valid f 231584178474632390847141970017375815707220534065123005005841917230689795702784 ∧ (Valid f 893241213167463466628251832655810658304 ∧ Valid f 853364373293915990441137620847400321024))) ∧ ((Valid f 725758485698564066642372143060487241728 ∧ (Valid f 723100029865450559925093204127014453248 ∧ Valid f 303954234247955012999428039118579119642505288593721813435780868909700034330624)) ∧ ((Valid f 290384848790457021348228314312873505440950212265717059837406933283772714450944 ∧ Valid f 289483756787420045340140832587494616997878195478310494168764914121113478365184) ∧ (Valid f 289480223147210381905782945581827161334885801857791031775929815870918113624064 ∧ Valid f 246962815326463448064389194934615539995973968016101848322610339280805290835968)))) ∧ (((Valid f 246058189683216808621943826203569195889909557608175820261133221867950690009088 ∧ (Valid f 232492337865928480405101988403531037351346874900690529055594384492218734870528 ∧ Valid f 232488804225718816970744101397863581688354481280171066662759286242023370129408)) ∧ ((Valid f 268223286083901693356861450084948732056274133574427982836023488293134925824000 ∧ Valid f 157608024785577916849116160400574455221245293795760316235181741497052390348815002322982189531855323235289816998346752) ∧ (Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640 ∧ Valid f 2521728396569246669585858566409191283526029650023687116312079345751795696638647639007838164824950261683687496416755712))) ∧ ((Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ (Valid f 40347654345107946713373737062547060536402579349670515917542441013827688597275969825965533769514469276858050367111299072 ∧ Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840)) ∧ ((Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440 ∧ Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040) ∧ (Valid f 165263992197562149737978827008192759957101171667407018719691762207169327878581099282457179935053333527558475069560876695552 ∧ Valid f 1652639921975621497379788270081927599571011707410703048211621988186014478090778364562973026099288212118978030062558395760640))))
def RootsRRLRR (f : Nat → Bool) : Prop := RootsRRLRRL f ∧ RootsRRLRRR f
def RootsRRLR (f : Nat → Bool) : Prop := RootsRRLRL f ∧ RootsRRLRR f
def RootsRRL (f : Nat → Bool) : Prop := RootsRRLL f ∧ RootsRRLR f
def RootsRRRLLL (f : Nat → Bool) : Prop := (((Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ (Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ Valid f 108307409926594330452281804068089207165485823256867834967596858617758644836157250899999000238442952269429344178179827024569303040)) ∧ (Valid f 1732918558825509287236508865089427314647773172109885359481549737884138317378516014399984003815087236310869506850877232393108848640 ∧ (Valid f 27726696941208148595784141841430837034364370753758165751704795806146213078056256230399744061041395780973912109614035718289741578240 ∧ Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240))) ∧ ((Valid f 630432099142311667396464641602297820940561378016953038744041038792379757164829601931436228866360933264957570220556288 ∧ (Valid f 10086913586276986678343434265636765134159698802928660239051631455811352982324160148670860130038740687058548287894192128 ∧ Valid f 40347654345107946713373737062547060536460938562646123280035920790272067302834017898237016613790355899198038584449826816)) ∧ ((Valid f 10328999512347634358623676688012047497318882456866583557214694294506914936276185652750730221089339528026624739413365620736 ∧ Valid f 165263992197562149737978827008192759957101230026619994327054255686945772257286657330529451417897609414180815057778215223296) ∧ (Valid f 630432099142311667396464641602297821829844623359541419597066203659102889477943084163555760689395178445730405855264768 ∧ Valid f 2521728396569246669585858566409191284473672108341882859658584287062897534509809193511440540923871129204448549389991936)))) ∧ (((Valid f 161390617380431786853494948250188242146555180846858563824826103292981647717186562378733762080619850992936772606307074048 ∧ (Valid f 645562469521727147413979793000752968583375017002337972480574732644353076845344286371792265820645694387168617351197229056 ∧ Valid f 165263992197562149737978827008192759957102119309865336915435108712110638980418970444011683537429432448425995830613849931776)) ∧ (Valid f 157608024785577916849116160400574459014594137210238878311367210381668251621939699969367067464485775334523944002650112 ∧ (Valid f 10086913586276986678343434265636765137894688433367531438634337148251590138039236774045762163695484516817794197559967744 ∧ Valid f 161390617380431786853494948250188242149400887231954846643555783820555161740588525521876544582453560577515245680338141184))) ∧ ((Valid f 645562469521727147413979793000752968586220723387434255299304413171926590868746249514935048322479403971747090425228296192 ∧ (Valid f 10328999512347634358623676688012047497322617446497022428414277000199355173431900729376105123122996271856383985323031396352 ∧ Valid f 165263992197562149737978827008192759957104965016250433198253838392638212494442372407154826319931266158010574303687880998912)) ∧ ((Valid f 676921312041214565326761275425557544784286456063826850601513832594176118460948650700207471869628490803071205454382831566323712 ∧ Valid f 630432099142311667396464641602298063714887356543581011619911047407794878644810251300068416554709867615941698495971328) ∧ (Valid f 2521728396569246669585858566409191526358714841525922451681429130811589523676676360647953196789185818374659842030698496 ∧ Valid f 40347654345107946713373737062547060779235264541172751252911790798887482424313998547605648801478704833549022712725241856))))
def RootsRRRLLR (f : Nat → Bool) : Prop := (((Valid f 2582249878086908589655919172003011874572539404357439646695592094893587485347142049511162793436614382653266207623398555648 ∧ (Valid f 157608024785577916849116160400575426554765069946397246402746585376436208289408368515417690925744532015369114565476352 ∧ Valid f 10086913586276986678343434265636766105434859366103689806725716523246358094706705442591812787156743273498639368122793984)) ∧ (Valid f 10576895500643977583230644928524336637258360265212950966696219648204139697594266346881131646077948182380937200970784149864448 ∧ (Valid f 676921312041214565326761275425557544784290280693208420005622205284805177263796102938671855769310955308752878922194329320554496 ∧ Valid f 2772669694120814859578414184143083703436437079261154359621937722453545121452663436324788084208418620601016030439212142239391154176))) ∧ ((Valid f 157608024785577916849116160400589996571456762914429142367047761768236026340701259561827079518817573797508153629212672 ∧ (Valid f 161390617380431786853494948250188257686957749857659036907611464371941729515307287081469004594507892375978229889964703744 ∧ Valid f 2582249878086908589655919172003011889871056930635056080186354611128798875156095907046761523294637109347137453614415478784)) ∧ ((Valid f 10576895500643977583230644928524336637316640331979722838823803505408845264793538552052695831715502554673104329526940404809728 ∧ Valid f 173291855882550928723650886508942731464777379376393087171485243211194850090456613997017250049973403689084062330024849805982826496) ∧ (Valid f 2772669694120814859578414184143083703436437137541221126393809850037402326158230635596993255772604258155388322606340698395646099456 ∧ Valid f 169230328010303641331690318856389386196320260457060885457947782714321292976545932606647111731287344909429930026912246413656064)))) ∧ (((Valid f 2707685248164858261307045101702230179137394243039900767510999156568039531323981500575373679819794038724180184203001942301999104 ∧ (Valid f 43322963970637732180912721627235682866194577964365338880359821138227531344882950588074998769235901139760184251020437076515487744 ∧ Valid f 2772669694120814859578414184143083703436437324037434780063800658305745381216045673268049804777998298329379657541152078095661924352)) ∧ (Valid f 630432099142311667396464641618212164446389000876419378627870961351146145169470496740723107338739754157307115861966848 ∧ (Valid f 2521728396569246669585858566425105627090216485858760818689389044754940790201336606088607887573215704916025259396694016 ∧ Valid f 40347654345107946713373737062562974879966766185505589619919750712830833690838658793046303492262734720090388130091237376))) ∧ ((Valid f 645562469521727147413979793000768882925991561379854850439605537402045120101035813784369433167295038962880194061203931136 ∧ (Valid f 41315998049390537434494706752048205903618857798440125177522490402917245166866284629201283747329465884078355152631976951808 ∧ Valid f 165263992197562149737978827008192775871444735854242853793394139516868331023674661971424260704776081793001707407323856633856)) ∧ ((Valid f 157608024785577916849116160464231829480771647277750714434586241149841274388049350278036454061864078180830784029458432 ∧ Valid f 10086913586276986678343434265700422508360865943435043274757556179019763160805346424354431550292862819664101037586776064) ∧ (Valid f 40347654345107946713373737062610717910662105703152506315741845513480477481315204173920588034044478031803591334142410752 ∧ Valid f 41315998049390537434494706752048253646649553137957772094218312497717894810656761174582158031871247627390068355836028125184))))
def RootsRRRLL (f : Nat → Bool) : Prop := RootsRRRLLL f ∧ RootsRRRLLR f
def RootsRRRLRL (f : Nat → Bool) : Prop := (((Valid f 10576895500643977583230644928524336891883971969239260292110091775562762791214530741445058696553000726859121862817462005792768 ∧ (Valid f 169230328010303641331690318856389386450701095880666752920425802641420152687929253739490469202084669090281012748823067998814208 ∧ Valid f 10830740992659433045228180406808920716803211822728594257543241572827036753747158639208142055173812783112232080288399790729854976)) ∧ (Valid f 2772669694120814859578414184143083703436691704872858385931263136325672480075757056589182648135469095653560508623873988917247082496 ∧ (Valid f 157608024785577916849116161419092443387562000216084630876482254142717083918956967763727289696730312444894865052925952 ∧ Valid f 2521728396569246669585858567427709271692346356444011430953379858397460390208789604448583264989825250893292544471334912))) ∧ ((Valid f 161390617380431786853494948251206760133773855094960692396120898864316210572885542789670904804685805114625616601388417024 ∧ (Valid f 41315998049390537434494706752049208507263459928310710428134754393730887686466292082199643722706882493624332419917051592704 ∧ Valid f 10576895500643977583230644928524340711326427596400672045445757543146814762717768865075528639316343266324058919073786099662848)) ∧ ((Valid f 2707685248164858261307045101702230183211217534090668046726812842262722443006868059831847507233354705444496203981169087981027328 ∧ Valid f 2772669694120814859578414184143083703440511147328485547343016471991440064127728559827306278605411858996099973560930245241340952576) ∧ (Valid f 2644223875160994395807661232131100455601429407745815024704102456122911576692394710790761930882455974440762954793742900396032 ∧ Valid f 169230328010303641331690318856389402492359409514744682284435598865273170968242853858738442961690707756033748385099629193068544)))) ∧ (((Valid f 2707685248164858261307045101702230195433433392097584564337486972718991409315678421827465011050197401570784002561189325081411584 ∧ (Valid f 10830740992659433045228180406808920732844870136362672186907251369050889772027472239327390028933418821777984815924676351924109312 ∧ Valid f 2772669694120814859578414184143083703452733363186492463860627146121896333094037370189301896109228701692226261359510265478441336832)) ∧ (Valid f 630432099142311667396464706787449063584830588917709175787273848114920145653915390139122639418360242679680645713625088 ∧ (Valid f 10576895500643977583230644928525379599674358184304668952746846326008951011598538492563353070945514000786938220793939632324608 ∧ Valid f 42307582002575910332922579714098389511437782966590167478409988499180428990941483092172435172051847673471316397995060830928896))) ∧ ((Valid f 676921312041214565326761275425558587746706278612300137991672831962609988577800375084354077194178521127158879942017484803014656 ∧ (Valid f 2772669694120814859578414184143083704479399495259073451339923773080222926263977440596933766429843488166834436440231965394873614336 ∧ Valid f 2644223875160994395807661232135256008993151759361802653908457587571456572215473220742059657399138912292280161674357031043072)) ∧ ((Valid f 169230328010303641331690318856393558045751131866360669913639953996721715963765932368689740688207390693885265591980243323715584 ∧ Valid f 676921312041214565326761275425561716633965928382928646324250228767465363633253045962435054305908729456835316427198182501384192) ∧ (Valid f 2772669694120814859578414184143083707608286754908844079848256350477027781639032893267811847406955218375164112876717146092571983872 ∧ Valid f 2644223875160994395807661232197833754186147171931969305456393684678957681268890782361601892003305505821009865288310998433792))))
def RootsRRRLRR (f : Nat → Bool) : Prop := (((Valid f 42307582002575910332922579714164096143890428149788842462535321401143305155447571531872954518386222596676482586789712496689152 ∧ (Valid f 2707685248164858261307045101702296928732018109861770718618239263947547455420254917899035851011318251102164249471683893179449344 ∧ Valid f 43322963970637732180912721627235749615789201831187208831467061245607039268979224005398660940427425352138168316289119027392937984)) ∧ (Valid f 2772669694120814859578414184143083770186031947904256650014907898413124889140141946685373466949189822541757641606420760046539374592 ∧ (Valid f 10576895500643977583230644932796310709096295092218542920893484953595901704494287073097110582679884009122740492446297906741248 ∧ Valid f 169230328010303641331690318860661360267913419003646035549209195819453291601209010071142521088211552372544631378451903899762688))) ∧ ((Valid f 2707685248164858261307045101706502153208987401586485917602260569673171529948644578039869089176718246187294885554541599788105728 ∧ (Valid f 2772669694120814859578414184143087975410508917195981365213891919718850513214670336345514300187355222536842772242503617753148030976 ∧ Valid f 630432099142311667464816226751766943517916522924872814354459239183344436982260701232939291303139147853640834626879488)) ∧ ((Valid f 2521728396569246669654210151558660406161744007907214254415977322587139082014126810580824071537615098612358978161606656 ∧ Valid f 40347654345107946713442088647696529659038293707554043055646338990663031982651448997538519676227134113786721848856150016) ∧ (Valid f 10328999512347634358623745039597196966441459812011491476990304712707305900956003083850031724151776306241213422677771943936 ∧ Valid f 661055968790248598951915376384356189297527319604975816710316462560950506649199984130520660750746509828088812759810140274688)))) ∧ (((Valid f 157608024785577917122522500998450945766881735471564457340939352478634441639210168246901189919461652966165659089108992 ∧ (Valid f 10086913586276986678616840606234641624646976031628857017663909290348556328056507242323296286150460394449435912646426624 ∧ Valid f 40347654345107946713647143403144937026948215791346320058648198624809270648566364991889452769902075606588926209202061312)) ∧ ((Valid f 10328999512347634358623950094352645373809369734095283753993306572341452139621917999844382657245451247734015627038117855232 ∧ Valid f 661055968790248598951915581439111637704895229527059608987319464420584652887865899046515011683840184769581614964170486185984) ∧ (Valid f 157608024785577921223617609966598303965323411317104517378132035403407759937530055265563063418291509010252866007334912 ∧ Valid f 2521728396569246673960360015975215132270107767545031317455029639658151066227362691950419038711386447458650545425743872))) ∧ ((Valid f 161390617380431786857869449699754265994351616506061712282622548645576901248904115877172740578407366311190974602342825984 ∧ (Valid f 645562469521727147418354294450318992431171452661541120938371177996948330377061839870231244318433209705422819347232980992 ∧ Valid f 10328999512347634358628051189461613521167568175771129294053343765024376912940216319731401319118950077590059714245036081152)) ∧ ((Valid f 661055968790248598951919682534220605852253427968735454527379501613267577661184197366402030345713683599437659051377404411904 ∧ Valid f 630432099142311947364557413827824140561560899382981911892859848799123410842592990256612157598276822862592706795798528) ∧ (Valid f 10086913586276986958311527037862291453780698324294689112200450265818096636001923536996036058770656576656183424469434368 ∧ Valid f 161390617380431787133463041022413768465286897122882004317121896938121668238551212284826818477528732637353634907247607808))))
def RootsRRRLR (f : Nat → Bool) : Prop := RootsRRRLRL f ∧ RootsRRRLRR f
def RootsRRRL (f : Nat → Bool) : Prop := RootsRRRLL f ∧ RootsRRRLR f
def RootsRRRRLL (f : Nat → Bool) : Prop := (((Valid f 10576895500643977583235124418008692245675589811989636397110624015384961958850781511404954950777804879452221147386916947099648 ∧ (Valid f 42307582002575910332927059203581702157439014594275134922773766188556439938193726111014037051884138552136599324588038145703936 ∧ Valid f 676921312041214565326765754915041900392707510239985105436036609651985999525052618103195679074010812005824162868610462117789696)) ∧ (Valid f 11090678776483259438313656741051824298101356722618150861818806878701776225691801561959875826344142054749886734607369273859110862848 ∧ (Valid f 2644223875160994395825579190068506592998078270101672431363568345075500361224445296108467176728302426953411868046266290143232 ∧ Valid f 676921312041214565326779193383494967217970854893668516101705339524969407422262018037801461825237892971496448133570091760484352))) ∧ ((Valid f 11090678776483259438313656754490292751168181985962804545229472547431649209099698771359810432126893281830852406892634233488753557504 ∧ (Valid f 630432099142383339228214331337035659034254018544347039343084203253048347995186211122506025228410838332690739272613888 ∧ Valid f 2644223875160994396094348559129843098264971343769885744738165804743658305412443988224122201269921740399117167238859144036352)) ∧ ((Valid f 11090678776483259438313657023259661812504687252855878213442785922029108877257642959358502547781917823450165852597933426081607450624 ∧ Valid f 630432099143458416704459677358103231328926871797845429181756835029800342763648831220672502482193659529461110688186368) ∧ (Valid f 2521728396570393418893853602164996693972754356780186869243274918433594987795514940568557282716669610288179254222913536 ∧ Valid f 161390617380432933602802943285944047556054263095296867834410793924352345170472268125790878822412649474020503311139995648)))) ∧ (((Valid f 2582249878086909736405227167038767679740153443872693911113153940681209490811260888091083397522541866445179727035590770688 ∧ (Valid f 157608024790164914081096303423796097010923130963454916650129735864458064764762688197834034635679699669446763334336512 ∧ Valid f 10086913586281573675575414408659986775891017427120747476973099673734379951182059762274229130866678441152717016891654144)) ∧ (Valid f 161390617380436373850726928393211463787397216225708062681894546346037951553731348510105011549624754501850168499669827584 ∧ (Valid f 2582249878086913176653151152146035095971496397003105105960637693102895097194519968475397530249753971473009392224120602624 ∧ Valid f 10328999512347638945620908668155070718960613775490775644452615762724837963245043552364333590090167465780718908142363082752))) ∧ ((Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040 ∧ (Valid f 2707685248164858261325393090630150751230032148584112569716293985357312369893831983215070388969781685200293752879376681106669568 ∧ Valid f 10576895500643977876798467775253490123439549526095627930514699337930476498192352974729155506361499990523834190496461611859968)) ∧ ((Valid f 42307582002575910626490402560826500035202974308381126456177841511101954477535297574338237607467833663208212367697582810464256 ∧ Valid f 676921312041214565620329098272286698270471469954091096969440684974531514064394189566519879629594507116895775911720006782550016) ∧ (Valid f 11090678776483259438313950304395181542899234486577864967810340282777098771206340903531339150544697638444997806220412383403775623168 ∧ Valid f 2644223875160995570078952619047698104053917126525638564979869635257558518590731149405269399063082871239864040484444949184512))))
def RootsRRRRLR (f : Nat → Bool) : Prop := (((Valid f 676921312041214566501032566812474158729026693750092482235321640815151465579628303891098264047572673415782900306008270419525632 ∧ (Valid f 10830740992659433046402451698195837330493322624081452010447527136230024418969370575766004536401599448674783917010367053972897792 ∧ Valid f 11090678776483259438314831007863721730359693041801660969195606163732939391157856137645663728929115616611296693344806671667412598784)) ∧ (Valid f 630432103839396832944131097381259014459949883078812244503812435882513491408373420011845147005556647022443453908779008 ∧ (Valid f 10086913590974071843891100721415726327679087307990519444811402852901486716567703966751269048177936400816034171582414848 ∧ Valid f 40347654349805031878921403518326021729980327067707982485795692187362201037077561716317425531929551612955524468138049536))) ∧ ((Valid f 41315998049395234519660254418503968950468871359322327570388366344391776534212523532124554869369132700971220288970023763968 ∧ (Valid f 661055968790253296037080855699226818789598261638335970649746611914147205818254410243239439656602212245587981562429422174208 ∧ Valid f 2644223875161013184148323422796907275158393046553343882598986447656588823273017640972957758626408848982351926249717688696832)) ∧ ((Valid f 10830740992659433064016521068999586539664427100001479715765146253042423449274052862257572224761162774652526404896132326712410112 ∧ Valid f 11090678776483259438332445077234525479568864146277580996900923782849751790188160819932155296617475179937274435832692436940152111104) ∧ (Valid f 630432174295674316159127934065676918140060704349288711753408557101242637374644173450098450916526598565504544866828288 ∧ Valid f 2521728471722609318348521858872570380783888189331630151814926640505037282406510282797983231151002549324222688401555456)))) ∧ (((Valid f 157608325399028511899769330254090844255458461169228046936736624150227243208744057115537828373011455813620500048904192 ∧ (Valid f 10086913886890437273394087435490281523135552757326520607259706562020149129626041131191932924604010197296890753606221824 ∧ Valid f 161390617681045237448545601420041758534641751555913835812181153234323720732175329879022715343362086257994342236384395264)) ∧ (Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440 ∧ (Valid f 41315998049691150885089757405218043505664327824771663571550814648100895196625581869288995533245558774767701145552047570944 ∧ Valid f 2644223875165804211017182042581801815575843294089190274998759420192831696854943347384191559851074794939056854403902836047872))) ∧ ((Valid f 42307582002580720148132100524548064205280124271946063432077687136657179171033624096895544186233991885794529575905304334303232 ∧ (Valid f 676921312041219375141970796236008262440548619917656033945340530600086738757892516089077186208360665339482093119927728306388992 ∧ Valid f 11090678776483259443123471946093145264463404563727828532747316182622724326431034401857861707851276404603220392537620591125299462144)) ∧ ((Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840 ∧ Valid f 10576895500951805756639976797370266638036846910280684971604892026483838702001651234542849324937118512677747795844175514042368) ∧ (Valid f 169230328010611469505099650725235316196853970821708177599920602892341228598716374232588259830468786876099638681849781507063808 ∧ Valid f 676921312041522393500170607294403474785068767338276154010530877663084876268203487826333573448170125639049689517067720684732416))))
def RootsRRRRL (f : Nat → Bool) : Prop := RootsRRRRLL f ∧ RootsRRRRLR f
def RootsRRRRRL (f : Nat → Bool) : Prop := (((Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ (Valid f 11090678776483259746141830145904203659675749083875249152867381372969787324568544712829598964238516214063519960134017731117677805568 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640)) ∧ (Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ (Valid f 10576895505569228357779954830059216649772426653063466917362561557884029335311696754640178693462227839422073847501202231656448 ∧ Valid f 42307582007501161107471889615632226561535851435348965443025703731055507314654641354249260794568561512106452024702323430260736))) ∧ ((Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ (Valid f 2707685248169783512081594411603765059149663533147330841598729646277459657579461987721412157287500590017594218909596504113020928 ∧ Valid f 43322963970642657431687270937137217746206847254472768954447551627936951471138431075221037246703607691053598285727031638326509568)) ∧ ((Valid f 693167423530208640145378095345672460739121786795679778760028703334488820488081936475215038677361321307629663354805993785742327808 ∧ Valid f 11090678776483264363564431285882236348625760819454991935649327130639318724759178022875119061567884739172846704460069388144395419648) ∧ (Valid f 2644223894861997494004900838270604209385425634396994512371318515071769867068106269049362147465994266832822668503407428370432 ∧ Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240)))) ∧ (((Valid f 169230328030004644429887558462528906246143405741395861772102814924222029258618565416997043178274246048425808098809293721042944 ∧ (Valid f 2707685248184559264405242341308369699187217388324235743825154188777940267606054133385723611266780939863176062274898989609385984 ∧ Valid f 43322963970657433184010918866841822386244401109649673856673976170437432081165023220885348700682888040899180129092334123822874624)) ∧ (Valid f 11090678776483279139316754933811940953265798373310168840551553555181819205369204615020783373021864019522692286303434690629891784704 ∧ (Valid f 5708990770823839524233143877797980545547763712 ∧ Valid f 91343852333181432387730302044767688728764219392))) ∧ ((Valid f 365375409332725729550921208179070754915056877568 ∧ (Valid f 374144419156711147060143317175368453033018242629632 ∧ Valid f 5986310706507378352962293074805895248528291882074112)) ∧ ((Valid f 23945242826029513411849172299223580994113167528296448 ∧ Valid f 1532495540865888858358347027150309183623242721810972672) ∧ (Valid f 6129982163463555433433388108601236734492970887243890688 ∧ Valid f 98079714615416886934934209737619787751887534195902251008))))
def RootsRRRRRR (f : Nat → Bool) : Prop := (((Valid f 6582018229284824168619876730229402019950286275648153520189734912 ∧ (Valid f 26328072917139296674479506920917608079801145102592614080758939648 ∧ Valid f 421249166674228746791672110734681729276818321641481825292143034368)) ∧ (Valid f 431359146674410236714672241392314090779461961360877389099154467192832 ∧ (Valid f 1725436586697640946858688965569256363117847845443509556396617868771328 ∧ Valid f 27606985387162255149739023449108101809885565527096152902345885900341248))) ∧ ((Valid f 452312848583266388373324160190187140053165105595943369152034994591191007232 ∧ (Valid f 7237005577332262213973186563042994240850641689535093906432559913459056115712 ∧ Valid f 28948022309329048855892746252171976963402566758140375625730239653836224462848)) ∧ ((Valid f 87112285931760246646623899502532662132992 ∧ Valid f 1393796574908163946345982392040522594127872) ∧ (Valid f 5575186299632655785383929568162090376511488 ∧ Valid f 356811923176489970264571492362373784096735232)))) ∧ (((Valid f 1427247692705959881058285969449495136386940928 ∧ (Valid f 22835963083295358096932575511191922182191054848 ∧ Valid f 23384026197294446691258957323460528314563640164352)) ∧ ((Valid f 93536104789177786765035829293842113258254560657408 ∧ Valid f 1496577676626844588240573268701473812132072970518528) ∧ (Valid f 100433627766186892221372630771322662657932835016603905032192 ∧ Valid f 401734511064747568885490523085290650631731340066415620128768))) ∧ ((Valid f 6427752177035961102167848369364650410107701441062649922060288 ∧ (Valid f 105312291668557186697918027683670432319204580410370456323035758592 ∧ Valid f 1684996666696914987166688442938726917107273286565927301168572137472)) ∧ ((Valid f 6739986666787659948666753771754907668429093146263709204674288549888 ∧ Valid f 6901746346790563787434755862277025452471391381774038225586471475085312) ∧ (Valid f 110427941548649020598956093796432407239542262108384611609383543601364992 ∧ Valid f 441711766194596082395824375185729628958169048433538446437534174405459968))))
def RootsRRRRR (f : Nat → Bool) : Prop := RootsRRRRRL f ∧ RootsRRRRRR f
def RootsRRRR (f : Nat → Bool) : Prop := RootsRRRRL f ∧ RootsRRRRR f
def RootsRRR (f : Nat → Bool) : Prop := RootsRRRL f ∧ RootsRRRR f
def RootsRR (f : Nat → Bool) : Prop := RootsRRL f ∧ RootsRRR f
def RootsR (f : Nat → Bool) : Prop := RootsRL f ∧ RootsRR f
def Roots (f : Nat → Bool) : Prop := RootsL f ∧ RootsR f
end Cert333556
namespace Cert333556
open Q7.Orbit333556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,39,56]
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
  if b then [11,13,14,19,21,22,25,26,28,41,42,44,49,50,52,59,61,62]
  else [3,5,6,9,10,12,17,18,20,33,34,36,43,45,46,51,53,54]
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
end Cert333556
namespace Q7.Orbit333556
open Cert333556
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
end Q7.Orbit333556
namespace Q7.Orbit333556
open Cert333556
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
end Q7.Orbit333556
namespace Q7.Orbit333556
open Cert333556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 39 56 = [3,3,3,5,5,6] := by decide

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
end Q7.Orbit333556
namespace Cert333556
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [3, 10, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 6, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [5, 0, 36] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 20] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 36] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 0 [0, 20, 36] (by decide)), (m.upC 4 1 [5, 6, 0] (by decide))⟩⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.upC 4 1 [5, 0, 20] (by decide)), (m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.upC 4 1 [6, 0, 20] (by decide)), (m.upC 4 1 [6, 0, 36] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.upC 4 1 [0, 12, 36] (by decide))⟩, ⟨(m.upC 4 1 [0, 20, 36] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 21] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [4, 13, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 0 [7, 14, 22] (by decide)), (m.upC 6 0 [4, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [4, 14, 22] (by decide)), ⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 2, 14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩⟩, ⟨(m.upC 7 0 [6, 5, 39] (by decide)), ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [6, 23, 39] (by decide)), ⟨(m.upC 7 0 [5, 3, 39] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [5, 15, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩, ⟨(m.upC 8 0 [9, 10, 0] (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [9, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)), (m.upC 8 1 [9, 10, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)), ⟨(m.upC 8 1 [10, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [8, 14, 26] (by decide)), (m.upC 10 0 [8, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [8, 26, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [2, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩, ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 15] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)), (m.upC 11 1 [9, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)), ⟨(m.upC 12 0 [13, 14, 28] (by decide)), (m.upC 12 0 [13, 14, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)), (m.upC 12 0 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 8, 28] (by decide)), (m.upC 12 0 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)), ⟨(m.upC 12 0 [8, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)), ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 4, 28] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8, 44] (by decide)), (m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [4, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 15, 9] (by decide)), (m.upC 13 0 [12, 15, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)), ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩, ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), ⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 15, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 5] (by decide)), (m.upC 13 1 [15, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)), ⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 6] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [10, 6, 46] (by decide))⟩⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [15, 12, 6] (by decide)), ⟨(m.upC 14 1 [15, 10, 6] (by decide)), (m.upC 14 1 [15, 6, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩, ⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 13, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 31] (by decide)), (m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)), ⟨(m.upC 16 0 [18, 20, 0] (by decide)), (m.upC 16 1 [17, 18, 0] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)), (m.upC 16 1 [17, 24, 0] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 24, 0] (by decide))⟩⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [19, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [16, 19, 21] (by decide))⟩⟩, ⟨(m.upC 17 1 [16, 19, 25] (by decide)), ⟨(m.upC 17 1 [16, 19, 49] (by decide)), (m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), ⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.upC 17 1 [25, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)), ⟨(m.upC 18 1 [19, 16, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)), ⟨(m.upC 18 1 [16, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.upC 18 1 [22, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [26, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 3] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 23, 51] (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩, ⟨(m.upC 19 1 [18, 23, 51] (by decide)), ⟨(m.upC 19 1 [18, 27, 3] (by decide)), (m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)), ⟨(m.upC 19 1 [17, 23, 3] (by decide)), (m.upC 19 1 [17, 23, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)), (m.upC 19 1 [17, 27, 51] (by decide))⟩, ⟨(m.upC 19 1 [17, 3, 51] (by decide)), (m.upC 19 1 [23, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 28, 4] (by decide))⟩, ⟨(m.upC 20 0 [21, 28, 52] (by decide)), (m.upC 20 0 [22, 28, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)), ⟨(m.upC 20 0 [28, 4, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)), ⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 4] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)), (m.upC 20 1 [21, 16, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 4] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 4, 52] (by decide)), ⟨(m.upC 20 1 [22, 16, 28] (by decide)), (m.upC 20 1 [22, 28, 4] (by decide))⟩⟩, ⟨(m.upC 20 1 [22, 28, 52] (by decide)), ⟨(m.upC 20 1 [22, 4, 52] (by decide)), (m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 1 [28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 23, 17] (by decide)), (m.upC 21 0 [20, 23, 53] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 17, 29] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)), ⟨(m.upC 21 0 [23, 5, 53] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 17, 29] (by decide)), ⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 22 (by decide)), ⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 30, 6] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [23, 20, 6] (by decide)), ⟨(m.upC 22 1 [23, 18, 6] (by decide)), (m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.upC 23 1 [22, 21, 31] (by decide)), (m.upC 23 1 [22, 19, 31] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.sepC 24 (by decide)), (m.upC 24 0 [25, 26, 56] (by decide))⟩, ⟨(m.upC 24 0 [25, 28, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)), ⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩⟩, ⟨(m.upC 24 1 [25, 8, 56] (by decide)), ⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)), ⟨(m.upC 24 1 [28, 16, 56] (by decide)), (m.upC 24 1 [28, 8, 56] (by decide))⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 24, 20] (by decide)), (m.upC 28 0 [29, 24, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 0 [30, 20, 12] (by decide))⟩, ⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)), ⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩, ⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)), ⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 24, 20] (by decide)), ⟨(m.upC 28 1 [29, 24, 12] (by decide)), (m.upC 28 1 [29, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), ⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩, ⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [28, 31, 25] (by decide)), (m.upC 29 0 [28, 31, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 13, 61] (by decide)), ⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)), ⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 26] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 28, 22] (by decide)), ⟨(m.upC 30 0 [31, 28, 14] (by decide)), (m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)), ⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.pinC 31 0 (by decide)), (m.pinC 31 1 (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [27, 63] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 34, 0] (by decide)), (m.upC 32 0 [33, 36, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [34, 36, 0] (by decide)), ⟨(m.upC 32 1 [33, 34, 0] (by decide)), (m.upC 32 1 [33, 36, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [33, 40, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 36, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [34, 40, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 40, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 32 1 [33, 34, 36, 40, 48] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [32, 41, 49] (by decide))⟩⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)), ⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), ⟨(m.lowC 33 0 [35, 37, 41, 49, 1] (by decide)), (m.upC 33 1 [32, 41, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [35, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [32, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 50] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [32, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [35, 38, 42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 43] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [39, 43, 51] (by decide)), ⟨(m.upC 35 0 [39, 43, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)), ⟨(m.upC 35 1 [34, 39, 43] (by decide)), (m.upC 35 1 [34, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [33, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 51] (by decide)), (m.upC 35 1 [33, 39, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), ⟨(m.upC 35 1 [39, 43, 3] (by decide)), (m.upC 35 1 [39, 51, 3] (by decide))⟩⟩, ⟨(m.sepC 36 (by decide)), ⟨(m.upC 36 0 [37, 44, 52] (by decide)), (m.upC 36 0 [38, 44, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 0 [32, 44, 52] (by decide)), ⟨(m.upC 36 0 [44, 52, 4] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 4] (by decide)), (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))⟩, ⟨(m.lowC 36 0 [37, 38, 44, 52, 4] (by decide)), (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.upC 36 1 [37, 44, 52] (by decide)), (m.upC 36 1 [38, 32, 52] (by decide))⟩⟩, ⟨(m.upC 36 1 [38, 44, 52] (by decide)), ⟨(m.upC 36 1 [32, 44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 4] (by decide)), ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)), ⟨(m.upC 37 0 [36, 39, 53] (by decide)), (m.upC 37 0 [36, 39, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [39, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [39, 33, 45] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 37 1 [39, 33, 53] (by decide)), ⟨(m.upC 37 1 [39, 33, 5] (by decide)), (m.upC 37 1 [39, 45, 53] (by decide))⟩⟩, ⟨(m.upC 37 1 [39, 45, 5] (by decide)), ⟨(m.upC 37 1 [39, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)), ⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [39, 34, 46] (by decide))⟩, ⟨(m.upC 38 0 [39, 34, 54] (by decide)), (m.upC 38 0 [39, 34, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 46, 54] (by decide)), ⟨(m.upC 38 0 [39, 46, 6] (by decide)), (m.upC 38 0 [39, 54, 6] (by decide))⟩⟩, ⟨(m.upC 38 1 [39, 36, 34] (by decide)), ⟨(m.upC 38 1 [39, 36, 46] (by decide)), (m.upC 38 1 [39, 36, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 6] (by decide)), ⟨(m.upC 38 1 [39, 34, 46] (by decide)), (m.upC 38 1 [39, 34, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 34, 6] (by decide)), (m.upC 38 1 [39, 46, 54] (by decide))⟩, ⟨(m.upC 38 1 [39, 46, 6] (by decide)), (m.upC 38 1 [39, 54, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.pinC 39 0 (by decide)), ⟨(m.pinC 39 1 (by decide)), (m.upC 39 0 [38, 37] (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 35] (by decide)), ⟨(m.upC 39 0 [38, 47] (by decide)), (m.upC 39 0 [38, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 7] (by decide)), ⟨(m.upC 39 0 [37, 35] (by decide)), (m.upC 39 0 [37, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 7] (by decide)), (m.upC 39 0 [35, 47] (by decide))⟩, ⟨(m.upC 39 0 [35, 55] (by decide)), (m.upC 39 0 [35, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [47, 7] (by decide)), ⟨(m.upC 39 0 [55, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 37] (by decide)), ⟨(m.upC 39 1 [38, 35] (by decide)), (m.upC 39 1 [38, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 55] (by decide)), ⟨(m.upC 39 1 [38, 7] (by decide)), (m.upC 39 1 [37, 35] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 47] (by decide)), (m.upC 39 1 [37, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 7] (by decide)), (m.upC 39 1 [35, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 55] (by decide)), ⟨(m.upC 39 1 [35, 7] (by decide)), (m.upC 39 1 [47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [47, 7] (by decide)), ⟨(m.upC 39 1 [55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 40 (by decide)), ⟨(m.upC 40 0 [41, 42, 56] (by decide)), (m.upC 40 0 [41, 44, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)), (m.upC 40 0 [42, 44, 56] (by decide))⟩, ⟨(m.upC 40 0 [42, 32, 56] (by decide)), (m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)), ⟨(m.upC 40 1 [41, 32, 56] (by decide)), (m.upC 40 1 [42, 44, 56] (by decide))⟩⟩, ⟨(m.upC 40 1 [42, 56, 8] (by decide)), ⟨(m.upC 40 1 [44, 32, 56] (by decide)), (m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [43, 45, 33] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 43, 33] (by decide)), ⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 40, 46] (by decide)), (m.upC 42 0 [43, 46, 34] (by decide))⟩, ⟨(m.upC 42 0 [43, 46, 10] (by decide)), (m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [40, 34, 10] (by decide)), ⟨(m.upC 42 0 [46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)), ⟨(m.upC 42 1 [43, 40, 10] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), ⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), ⟨(m.upC 42 1 [40, 34, 10] (by decide)), (m.upC 42 1 [46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)), ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 46, 40] (by decide)), ⟨(m.upC 44 0 [45, 46, 36] (by decide)), (m.upC 44 0 [45, 46, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)), ⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [46, 36, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)), (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))⟩, ⟨(m.lowC 44 0 [46, 40, 36, 60, 12] (by decide)), (m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 60] (by decide)), ⟨(m.upC 44 1 [45, 46, 12] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 40, 12] (by decide)), ⟨(m.upC 44 1 [45, 36, 60] (by decide)), (m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 40, 12] (by decide)), ⟨(m.upC 44 1 [46, 36, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))⟩, ⟨(m.lowC 44 1 [45, 46, 40, 36, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 44 1 [45, 46, 36, 60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 40, 36, 60, 12] (by decide)), (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))⟩⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), ⟨(m.upC 45 0 [44, 61, 13] (by decide)), (m.upC 45 0 [47, 41, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)), ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [44, 41, 61] (by decide)), ⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.upC 45 1 [37, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)), (m.upC 46 0 [47, 44, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)), ⟨(m.upC 46 0 [44, 42, 14] (by decide)), (m.upC 46 0 [44, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)), ⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 38, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩, ⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.sepC 47 (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)), ⟨(m.upC 47 0 [46, 43, 39] (by decide)), (m.upC 47 0 [45, 43, 39] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩⟩, ⟨(m.upC 47 1 [45, 39, 15] (by decide)), ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.sepC 48 (by decide)), (m.upC 48 0 [49, 50, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)), (m.upC 48 0 [49, 56, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 52, 56] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)), ⟨(m.upC 48 1 [49, 56, 32] (by decide)), (m.upC 48 1 [49, 56, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 52, 56] (by decide)), ⟨(m.upC 48 1 [50, 56, 32] (by decide)), (m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 56, 32] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [51, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)), (m.upC 49 0 [51, 33, 17] (by decide))⟩, ⟨(m.upC 49 0 [53, 57, 33] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 49 0 [57, 33, 17] (by decide)), ⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩, ⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.upC 49 1 [51, 53, 57] (by decide)), (m.upC 49 1 [51, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)), (m.upC 49 1 [51, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [51, 57, 17] (by decide)), (m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [53, 57, 33] (by decide)), ⟨(m.upC 49 1 [53, 57, 17] (by decide)), (m.upC 49 1 [53, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [57, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)), (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 50 0 [51, 54, 18] (by decide)), ⟨(m.upC 50 0 [51, 34, 18] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [54, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)), (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 54, 58] (by decide)), (m.upC 50 1 [51, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 54, 18] (by decide)), (m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)), (m.upC 50 1 [54, 58, 18] (by decide))⟩, ⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 34] (by decide)), ⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)), (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 1 [51, 48, 58, 34, 18] (by decide)), (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))⟩, ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)), ⟨(m.upC 51 0 [50, 49, 19] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 49, 55] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 49, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩, ⟨(m.upC 52 0 [53, 54, 36] (by decide)), ⟨(m.upC 52 0 [53, 54, 20] (by decide)), (m.upC 52 0 [53, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)), ⟨(m.upC 52 0 [54, 48, 36] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [54, 60, 36] (by decide)), (m.upC 52 0 [54, 36, 20] (by decide))⟩, ⟨(m.upC 52 0 [48, 36, 20] (by decide)), (m.upC 52 0 [60, 36, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 36] (by decide)), ⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [53, 54, 60] (by decide)), ⟨(m.upC 52 1 [53, 54, 36] (by decide)), (m.upC 52 1 [53, 54, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [53, 48, 20] (by decide)), ⟨(m.upC 52 1 [53, 60, 36] (by decide)), (m.upC 52 1 [53, 60, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩, ⟨(m.upC 52 1 [54, 60, 20] (by decide)), (m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)), ⟨(m.upC 52 1 [60, 36, 20] (by decide)), (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))⟩⟩, ⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), ⟨(m.lowC 52 1 [53, 54, 48, 36, 20] (by decide)), (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 52 1 [53, 48, 60, 36, 20] (by decide)), ⟨(m.lowC 52 1 [54, 48, 60, 36, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 61] (by decide)), (m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)), ⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 61, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 55, 49] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)), (m.upC 53 1 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 49, 61] (by decide)), (m.upC 53 1 [52, 49, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)), ⟨(m.upC 53 1 [52, 61, 37] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [52, 37, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)), ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [55, 52, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)), (m.upC 54 0 [52, 50, 62] (by decide))⟩, ⟨(m.upC 54 0 [52, 50, 22] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), ⟨(m.upC 54 1 [55, 52, 22] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [52, 50, 62] (by decide)), (m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [52, 62, 38] (by decide)), ⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [52, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 55 (by decide)), ⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 63, 39] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [51, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.pinC 56 0 (by decide)), (m.pinC 56 1 (by decide))⟩, ⟨(m.upC 56 0 [57, 58] (by decide)), (m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)), ⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [57, 24] (by decide))⟩⟩, ⟨(m.upC 56 0 [58, 60] (by decide)), ⟨(m.upC 56 0 [58, 48] (by decide)), (m.upC 56 0 [58, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [58, 24] (by decide)), ⟨(m.upC 56 0 [60, 48] (by decide)), (m.upC 56 0 [60, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩, ⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), ⟨(m.upC 56 1 [57, 58] (by decide)), (m.upC 56 1 [57, 60] (by decide))⟩⟩, ⟨(m.upC 56 1 [57, 48] (by decide)), ⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60] (by decide)), ⟨(m.upC 56 1 [58, 48] (by decide)), (m.upC 56 1 [58, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [58, 24] (by decide)), (m.upC 56 1 [60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 40] (by decide)), (m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)), ⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩⟩, ⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)), ⟨(m.upC 57 0 [56, 59, 41] (by decide)), (m.upC 57 0 [56, 59, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)), (m.upC 57 0 [56, 61, 41] (by decide))⟩, ⟨(m.upC 57 0 [56, 61, 25] (by decide)), (m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)), ⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩⟩, ⟨(m.upC 57 1 [56, 59, 49] (by decide)), ⟨(m.upC 57 1 [56, 59, 41] (by decide)), (m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)), ⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)), ⟨(m.upC 58 0 [59, 56, 50] (by decide)), (m.upC 58 0 [59, 56, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)), (m.upC 58 0 [56, 62, 50] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 42] (by decide)), (m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [56, 50, 42] (by decide)), ⟨(m.upC 58 0 [56, 50, 26] (by decide)), (m.upC 58 0 [56, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)), (m.upC 58 1 [59, 56, 50] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 42] (by decide)), (m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)), ⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [56, 50, 42] (by decide)), ⟨(m.upC 58 1 [56, 50, 26] (by decide)), (m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 59 (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 63, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 43] (by decide))⟩⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩, ⟨(m.upC 60 0 [61, 62, 56] (by decide)), (m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)), ⟨(m.upC 60 0 [61, 56, 28] (by decide)), (m.upC 60 0 [62, 56, 52] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 56, 44] (by decide)), ⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)), ⟨(m.upC 60 1 [61, 62, 56] (by decide)), (m.upC 60 1 [61, 56, 52] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)), (m.upC 60 1 [61, 56, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 56, 52] (by decide)), (m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)), ⟨(m.upC 60 1 [56, 52, 44] (by decide)), (m.upC 60 1 [56, 52, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [56, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 58, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 54, 46] (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 0 [58, 54, 46] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), ⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)), ⟨(m.upC 62 1 [63, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [58, 54, 46] (by decide)), (m.upC 62 1 [54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 61, 31] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩, ⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.bitC 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 7 (by decide)), ⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨(m.conC 10 (by decide)), ⟨(m.conC 11 (by decide)), (m.conC 6 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 0 (by decide)), ⟨(m.bitC 3 1 (by decide)), (m.bitC 3 2 (by decide))⟩⟩, ⟨⟨(m.bitC 3 4 (by decide)), (m.bitC 3 5 (by decide))⟩, ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 2 (by decide)), ⟨(m.bitC 5 3 (by decide)), (m.bitC 5 5 (by decide))⟩⟩, ⟨(m.bitC 6 0 (by decide)), ⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 3 (by decide)), ⟨(m.bitC 6 4 (by decide)), (m.bitC 6 5 (by decide))⟩⟩, ⟨⟨(m.bitC 8 2 (by decide)), (m.bitC 9 0 (by decide))⟩, ⟨(m.bitC 9 1 (by decide)), (m.bitC 9 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.bitC 9 3 (by decide)), ⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩⟩, ⟨(m.bitC 11 0 (by decide)), ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 (by decide)), ⟨(m.bitC 12 2 (by decide)), (m.bitC 12 3 (by decide))⟩⟩, ⟨⟨(m.bitC 13 0 (by decide)), (m.bitC 13 4 (by decide))⟩, ⟨(m.bitC 13 5 (by decide)), (m.bitC 14 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 2 (by decide)), ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 5 (by decide))⟩⟩, ⟨(m.bitC 17 0 (by decide)), ⟨(m.bitC 17 1 (by decide)), (m.bitC 17 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 3 (by decide)), ⟨(m.bitC 17 4 (by decide)), (m.bitC 17 5 (by decide))⟩⟩, ⟨⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩, ⟨(m.bitC 18 2 (by decide)), (m.bitC 18 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.bitC 19 0 (by decide)), ⟨(m.bitC 19 1 (by decide)), (m.bitC 19 3 (by decide))⟩⟩, ⟨(m.bitC 19 5 (by decide)), ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 2 (by decide)), ⟨(m.bitC 20 4 (by decide)), (m.bitC 21 0 (by decide))⟩⟩, ⟨⟨(m.bitC 21 2 (by decide)), (m.bitC 21 5 (by decide))⟩, ⟨(m.bitC 22 0 (by decide)), (m.bitC 22 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 2 (by decide)), ⟨(m.bitC 22 3 (by decide)), (m.bitC 22 5 (by decide))⟩⟩, ⟨(m.bitC 23 0 (by decide)), ⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 2 (by decide)), ⟨(m.bitC 25 5 (by decide)), (m.bitC 26 0 (by decide))⟩⟩, ⟨⟨(m.bitC 26 1 (by decide)), (m.bitC 26 2 (by decide))⟩, ⟨(m.bitC 26 5 (by decide)), (m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 28 1 (by decide)), ⟨(m.bitC 28 2 (by decide)), (m.bitC 28 3 (by decide))⟩⟩, ⟨(m.bitC 28 5 (by decide)), ⟨(m.bitC 31 0 (by decide)), (m.bitC 31 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 2 (by decide)), ⟨(m.bitC 31 5 (by decide)), (m.bitC 33 0 (by decide))⟩⟩, ⟨⟨(m.bitC 33 1 (by decide)), (m.bitC 33 2 (by decide))⟩, ⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 0 (by decide)), ⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩⟩, ⟨⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩, ⟨(m.bitC 36 0 (by decide)), (m.bitC 36 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 2 (by decide)), ⟨(m.bitC 36 3 (by decide)), (m.bitC 36 4 (by decide))⟩⟩, ⟨⟨(m.bitC 36 5 (by decide)), (m.bitC 39 0 (by decide))⟩, ⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 41 0 (by decide)), ⟨(m.bitC 41 1 (by decide)), (m.bitC 41 2 (by decide))⟩⟩, ⟨(m.bitC 41 5 (by decide)), ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 5 (by decide)), ⟨(m.bitC 43 0 (by decide)), (m.bitC 44 0 (by decide))⟩⟩, ⟨⟨(m.bitC 44 5 (by decide)), (m.bitC 45 0 (by decide))⟩, ⟨(m.bitC 45 1 (by decide)), (m.bitC 45 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 3 (by decide)), ⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩⟩, ⟨(m.bitC 46 2 (by decide)), ⟨(m.bitC 46 3 (by decide)), (m.bitC 46 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 47 2 (by decide)), (m.bitC 49 0 (by decide))⟩⟩, ⟨⟨(m.bitC 49 1 (by decide)), (m.bitC 49 2 (by decide))⟩, ⟨(m.bitC 49 5 (by decide)), (m.bitC 50 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 50 2 (by decide)), ⟨(m.bitC 50 3 (by decide)), (m.bitC 50 5 (by decide))⟩⟩, ⟨(m.bitC 51 0 (by decide)), ⟨(m.bitC 51 1 (by decide)), (m.bitC 51 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 4 (by decide)), ⟨(m.bitC 51 5 (by decide)), (m.bitC 52 0 (by decide))⟩⟩, ⟨⟨(m.bitC 52 3 (by decide)), (m.bitC 52 5 (by decide))⟩, ⟨(m.bitC 53 0 (by decide)), (m.bitC 53 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 (by decide)), ⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩⟩, ⟨(m.conC 3 (by decide)), ⟨(m.bitC 54 4 (by decide)), (m.bitC 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 56 1 (by decide)), ⟨(m.bitC 56 2 (by decide)), (m.bitC 56 5 (by decide))⟩⟩, ⟨⟨(m.conC 2 (by decide)), (m.bitC 59 0 (by decide))⟩, ⟨(m.bitC 59 1 (by decide)), (m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 59 5 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 61 0 (by decide)), (m.bitC 61 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), ⟨(m.bitC 61 2 (by decide)), (m.bitC 61 3 (by decide))⟩⟩, ⟨⟨(m.bitC 61 4 (by decide)), (m.bitC 61 5 (by decide))⟩, ⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 (by decide)), ⟨(m.bitC 62 2 (by decide)), (m.bitC 62 3 (by decide))⟩⟩, ⟨(m.bitC 62 5 (by decide)), ⟨(m.poolC true [11] [] 0 0 (by decide)), (m.poolC true [13] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14] [] 0 0 (by decide)), ⟨(m.poolC true [19] [] 0 0 (by decide)), (m.poolC true [21] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22] [] 0 0 (by decide)), (m.poolC true [25] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26] [] 0 0 (by decide)), (m.poolC true [28] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [41] [] 0 0 (by decide)), ⟨(m.poolC true [42] [] 0 0 (by decide)), (m.poolC true [44] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [49] [] 0 0 (by decide)), ⟨(m.poolC true [50] [] 0 0 (by decide)), (m.poolC true [52] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [59] [] 0 0 (by decide)), ⟨(m.poolC true [61] [] 0 0 (by decide)), (m.poolC true [62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [3] [] 0 0 (by decide)), (m.poolC false [5] [] 0 0 (by decide))⟩, ⟨(m.poolC false [6] [] 0 0 (by decide)), (m.poolC false [9] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [10] [] 0 0 (by decide)), ⟨(m.poolC false [12] [] 0 0 (by decide)), (m.poolC false [17] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [18] [] 0 0 (by decide)), (m.poolC false [20] [] 0 0 (by decide))⟩, ⟨(m.poolC false [33] [] 0 0 (by decide)), (m.poolC false [34] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [36] [] 0 0 (by decide)), ⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [45] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [46] [] 0 0 (by decide)), (m.poolC false [51] [] 0 0 (by decide))⟩, ⟨(m.poolC false [53] [] 0 0 (by decide)), (m.poolC false [54] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
end Cert333556
namespace Q7.Orbit333556
open Cert333556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 31, 39, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit333556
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
namespace Packed333556
open Replay
def leaf (v : Nat) : Store := .tip (readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21442020319239))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110512261111943))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 6198790635083801870468))))) (.fork (.fork (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (leaf 7379454317793767399558) (.fork (leaf 1138699) (leaf 8247209713667)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 23640372502531) (leaf 41232558546947))) (.fork (.fork (leaf 14844413698051) (leaf 23640506720259)) (.fork (leaf 41232692764675) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 78624544874627))) (.fork (leaf 85221614641283) (.fork (leaf 94017707663491) (leaf 111609893707907)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94017841881219) (leaf 111610027925635))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 95118293049483))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 95118293049477) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 6346382602072256233604) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964))) (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 7527046286980976582788)))) (.fork (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 25840603750411))) (.fork (.fork (leaf 25840603750407) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044590043142))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96217938927759)))) (.fork (.fork (leaf 96217938911371) (.fork (leaf 96217938911367) (leaf 113811198828687))) (.fork (.fork (leaf 6420178585566483398790) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574581174410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7600842271574581174406) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44532435656719)))) (.fork (.fork (leaf 44533509398543) (.fork (leaf 44531361882121) (leaf 114908697059469))) (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 114910844559503) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 114909770817677) (.fork (leaf 114909770817673) (leaf 1204243))) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 45631141994499)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416425328771) (.fork (leaf 116008611373187) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 46731190509587)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (.fork (leaf 46732801187861) (leaf 83418980732527781374738436)) (.fork (leaf 117108257235091) (leaf 117108525670547))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117110136316053))) (.fork (.fork (leaf 117110136348821) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)))) (.fork (.fork (leaf 7822230218758660702340) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47830836387863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47830836371475))) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 118208171532435)) (.fork (leaf 118209782145171) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622))) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (.fork (leaf 48929945346069) (leaf 18143619768329)) (.fork (leaf 48930482233367) (leaf 48929945346057)))))) (.fork (.fork (.fork (.fork (leaf 18143619751945) (.fork (leaf 48930482233365) (leaf 48929945329673))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 119307280507029))) (.fork (.fork (leaf 119307280507017) (leaf 88520954912905)) (.fork (leaf 101715094446217) (leaf 119307280490633))))) (.fork (.fork (.fork (leaf 119309428007049) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (leaf 17044376608787) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50029859659795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 50031738740763) (.fork (leaf 50031738707987) (leaf 85231410240267290920763402))) (.fork (leaf 85232590831888008332066826) (.fork (leaf 85232590957989897477251082) (leaf 85232590957988797898440714)))) (.fork (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 120407060603027))) (.fork (.fork (leaf 102814874558603) (leaf 120409073885339)) (.fork (leaf 120407194820755) (leaf 120409073901723))))) (.fork (.fork (.fork (leaf 120409073868939) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (leaf 8043618172539944263818) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)))) (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236565) (leaf 18143888236557))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 18143888187405) (.fork (leaf 51129237020685) (leaf 85835946946058649289785356))) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 88521223348365) (leaf 121506840682645))))) (.fork (.fork (.fork (leaf 121506840682637) (.fork (leaf 121506572181645) (leaf 121508719730837))) (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 18144022421519) (leaf 17044242358287)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52228882882575))) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 88521357582479) (leaf 122606352326799))) (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 122606218043535) (leaf 7010483411371519295630))) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910173) (leaf 106113677910169)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (leaf 94019452690563))))) (.fork (.fork (.fork (leaf 98417499201667) (.fork (leaf 124805778268291) (leaf 98417767637123))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078338083)))) (.fork (.fork (leaf 55528357404707) (.fork (leaf 29140078370853) (leaf 55528357437477))) (.fork (.fork (leaf 55528894308389) (leaf 55528894341157)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044227608580) (leaf 95119098552483))) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)))) (.fork (.fork (leaf 8412526037914533249156) (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 56628003282983) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952419553286) (leaf 96218610196643)))) (.fork (.fork (leaf 100616656707747) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (leaf 100617059360931))))) (.fork (.fork (.fork (leaf 127005338427555) (.fork (leaf 127005875298467) (leaf 100617059360903))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (leaf 6715398561535624495238)))) (.fork (.fork (leaf 8486322024707362447522) (.fork (leaf 8486285992611741450374) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707362447494) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (leaf 26940786663461)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 26940786663433))) (.fork (leaf 57727649128487) (.fork (leaf 57727112241161) (leaf 57727649128485)))) (.fork (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 97318121824393))) (.fork (leaf 128104984289447) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 97318121808009) (leaf 128104984289445))) (.fork (.fork (leaf 101716168319113) (leaf 128105521160357)) (.fork (leaf 128104447385737) (leaf 128104984289417)))))) (.fork (.fork (.fork (.fork (leaf 128105521160329) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 32438613270539)) (.fork (leaf 58827831877675) (leaf 32438747488267))))) (.fork (.fork (.fork (leaf 58827831894059) (.fork (leaf 58827831861259) (leaf 90067113590792198824411146))) (.fork (leaf 90068884478223274941366282) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 96218878664843))) (.fork (.fork (leaf 129204361732267) (leaf 129204227498147)) (.fork (leaf 102815948431499) (leaf 129205167038635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129204227498123) (.fork (leaf 102816082649251) (leaf 102816082649227))) (.fork (leaf 129205167055019) (.fork (leaf 129204361715851) (leaf 129205167022243)))) (.fork (.fork (leaf 129205167022219) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810658))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 59926672416811))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 59926403964941) (.fork (leaf 59926672416781) (leaf 59927477723173))) (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 97318390292645))) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130303739125901))) (.fork (.fork (leaf 130304007577765) (leaf 103915460010125)) (.fork (leaf 130304812884133) (leaf 130303739076749))))) (.fork (.fork (.fork (leaf 130304812884109) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 34637770743823) (leaf 61026049810447)) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122137102))) (.fork (leaf 97318524510351) (.fork (leaf 97318524477583) (leaf 131403519221903)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384971407) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))) (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225878470707))))) (.fork (.fork (.fork (leaf 63225610002451) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 31339638464533) (leaf 33538661720085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 31339772698647)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 101717107859607) (leaf 105015642841239))) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135801968320663)))) (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 106115288703145))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 9150418326558640242840)))) (.fork (.fork (leaf 1531963) (.fork (leaf 33539064487979) (leaf 33539064487963))) (.fork (.fork (leaf 33539064422427) (leaf 34638576050203)) (.fork (leaf 32439015923739) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))) (.fork (.fork (leaf 103916399648939) (.fork (leaf 103916399648923) (leaf 103916399583387))) (.fork (.fork (leaf 105015911276715) (leaf 105015911211163)) (.fork (leaf 102816351084699) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026797))) (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557187765) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557187741) (.fork (leaf 139101174472891) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 106115691405495))))) (.fork (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 77378373754336014710997152)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 39037293846531) (leaf 41236317102083))) (.fork (leaf 41236451319811) (.fork (leaf 109414629007491) (leaf 111613652263043)))) (.fork (.fork (leaf 116011698774147) (.fork (leaf 124807791796355) (leaf 111613786480771))) (.fork (.fork (leaf 116011832991875) (leaf 124807926014083)) (.fork (leaf 116012101427331) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 8338874188302428700867) (.fork (leaf 1613893) (leaf 55531042021443))) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 97926681115943860034904068) (leaf 125908377182403))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)))))) (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788))) (.fork (leaf 8412670172896167501956) (.fork (leaf 1630279) (leaf 56630151012419)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 56630687883271) (leaf 98530627489893313900199942))) (.fork (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768226848774)) (.fork (leaf 98531217821735768159698950) (leaf 127008023044291))))) (.fork (.fork (.fork (leaf 127008023109831) (.fork (leaf 127008023044231) (leaf 8486466157489772093634))) (.fork (leaf 7896134315035445444742) (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422)))) (.fork (.fork (leaf 8486466157489772093574) (.fork (leaf 8486466157489704943750) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 44535120453641))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933703852101) (.fork (leaf 57729796874309) (leaf 44535120437257))) (.fork (leaf 57730333810761) (.fork (leaf 48933703852041) (leaf 57729796874249)))) (.fork (.fork (leaf 114912455614661) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 119311039013061)) (.fork (leaf 128107132035269) (leaf 114912455598217))))) (.fork (.fork (.fork (leaf 128107668971721) (.fork (leaf 119311039013001) (leaf 128107132035209))) (.fork (leaf 1663051) (.fork (leaf 58829979623499) (leaf 58829979639883)))) (.fork (.fork (leaf 58829979607107) (.fork (leaf 58829979607051) (leaf 99740291233317385855918146))) (.fork (.fork (leaf 99739700883462732043010058) (leaf 99740291179273090748661770)) (.fork (leaf 99740291233317385855918090) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 129207314784459) (leaf 129206509461699))) (.fork (leaf 129207314800843) (.fork (leaf 129207314768067) (leaf 8634058124478226456770)))) (.fork (.fork (leaf 8043708269824413548682) (.fork (leaf 8634004080183119200394) (leaf 8634058124478226456714))) (.fork (.fork (leaf 8634058123378647646346) (leaf 8634058124478159274122)) (.fork (leaf 1679437) (leaf 44535388921925))))) (.fork (.fork (.fork (leaf 51132727140427) (.fork (leaf 59928820162635) (leaf 44535388921869))) (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 44535388872717) (leaf 59929625501773)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 59928820162573) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121510062301381))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306960662733))) (.fork (leaf 121510062301325) (.fork (leaf 130306155323533) (leaf 1695823)))) (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232238784587) (leaf 61028331806795))) (.fork (.fork (leaf 44535523139599) (leaf 52232238784583)) (.fork (leaf 61028331806791) (leaf 44535523106831))))) (.fork (.fork (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 61028331806735))) (.fork (leaf 114912858300615) (.fork (leaf 122609573945547) (leaf 131405666967755)))) (.fork (.fork (leaf 114912858300559) (.fork (leaf 122609573945543) (leaf 131405666967751))) (.fork (.fork (leaf 114912858267791) (leaf 131406606508239)) (.fork (leaf 122609573945487) (leaf 131405666967695)))))) (.fork (.fork (.fork (.fork (leaf 80) (.fork (leaf 208) (leaf 5436465229))) (.fork (leaf 5436465225) (.fork (leaf 6510223439) (leaf 7583965263)))) (.fork (.fork (leaf 5436465169) (.fork (leaf 5436448841) (leaf 7583965261))) (.fork (.fork (leaf 5436448785) (leaf 6510223433)) (.fork (leaf 7583965257) (leaf 5436416017))))) (.fork (.fork (.fork (leaf 6510223377) (.fork (leaf 7583965201) (leaf 831929559864864450957208518672))) (.fork (leaf 14027448525) (.fork (leaf 14027448521) (leaf 15101206735)))) (.fork (.fork (leaf 16174948559) (.fork (leaf 14027448465) (leaf 14027432137))) (.fork (.fork (leaf 15101206733) (leaf 16174948557)) (.fork (leaf 14027432081) (leaf 15101206729))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16174948553) (.fork (leaf 14027399313) (leaf 16175079633))) (.fork (leaf 15101206673) (.fork (leaf 16174948497) (leaf 72543814259588357871435920)))) (.fork (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 63228026216531)) (.fork (leaf 63227757748291) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691523) (leaf 133605361377491))) (.fork (leaf 133605092909203) (.fork (leaf 133605361344707) (leaf 133605361344659)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 51133264076869))) (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 121510599237843))) (.fork (leaf 119311307530437) (.fork (leaf 119311307530389) (leaf 121510330785941)))) (.fork (.fork (leaf 121510599237829) (.fork (leaf 121510599237781) (leaf 119311307415701))) (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 1761367))) (.fork (.fork (leaf 52232775721043) (leaf 52232775721031)) (.fork (leaf 52232775720983) (leaf 48934106488855)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 52232641372183) (leaf 103367511432038939215151174))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038389123694614) (leaf 122610110882003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441748167) (.fork (leaf 119311441748119) (leaf 122610110881991))) (.fork (leaf 122610110881943) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571270)) (.fork (leaf 8191327264458147414166) (leaf 9076798002144061571222))))) (.fork (.fork (.fork (leaf 9076770979996205891734) (.fork (leaf 9076798002144061472918) (leaf 9076798001593970114710))) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 103971162662587912732344344)))))) (.fork (.fork (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493337) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150562459341049888920))))) (.fork (.fork (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139))) (.fork (leaf 52233044189267) (.fork (leaf 52233044189259) (leaf 52233044189211)))) (.fork (.fork (leaf 51133398212635) (.fork (leaf 52232909905995) (leaf 52232909840411))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 104576584816600607743361050)) (.fork (leaf 104576584825607806998102042) (leaf 122610379350219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003676373211) (.fork (leaf 122610379350171) (leaf 121510733439179))) (.fork (leaf 121510733439131) (.fork (leaf 138003542139083) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245066907) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675210)) (.fork (leaf 8191345281055680184474) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 9224371956933029609626) (.fork (leaf 9224362949183415074970) (leaf 9224371956382669815962))) (.fork (leaf 1810525) (.fork (leaf 53332555816989) (leaf 68725718605909)))) (.fork (.fork (leaf 51133398294557) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726917660) (leaf 105181121517887267174711324)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715324264476) (.fork (leaf 123709890978005) (leaf 123709890977949))) (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 9298154428528259072156) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 53332690001951)))) (.fork (.fork (leaf 69825364451415) (.fork (leaf 52232909938719) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424395685918))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 122610245034143))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579599)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))) (.fork (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918371161194654) (leaf 9371954918371161129118))) (.fork (leaf 9371954918370892693662) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (leaf 53332690051153) (.fork (leaf 53332690018385) (leaf 53332555800657))) (.fork (.fork (leaf 53332555735073) (leaf 106390194929471084095537184)) (.fork (leaf 123710025212113) (leaf 123710025179345)))))) (.fork (.fork (.fork (.fork (leaf 141302345490641) (.fork (leaf 123709890961617) (leaf 141302345474257))) (.fork (leaf 123709890896033) (.fork (leaf 141302345441489) (leaf 123709622460577)))) (.fork (.fork (leaf 9445746397716005191840) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403459)) (.fork (leaf 63229100089443) (leaf 133606166798563))))) (.fork (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564419) (leaf 133606032564387))) (.fork (leaf 133606435250403) (.fork (leaf 133606166782147) (leaf 133606166782115)))) (.fork (.fork (leaf 133606435217603) (.fork (leaf 1876069) (leaf 59930430971973))) (.fork (.fork (leaf 59930430971941) (leaf 57731139018789)) (.fork (leaf 64328745918533) (leaf 59930162274341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328208785445) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (leaf 107598678058756990325784612) (.fork (leaf 130307766132963) (leaf 130307497681061)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 134706081112293) (leaf 130307766132933))) (.fork (.fork (leaf 130307766132901) (leaf 134705812644037)) (.fork (leaf 134705812644005) (leaf 128108474179749))))) (.fork (.fork (.fork (leaf 134706081079493) (.fork (leaf 134706081079461) (leaf 130307497435301))) (.fork (leaf 134705543946405) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616163) (leaf 61029942616135)))))) (.fork (.fork (.fork (.fork (leaf 61029942616103) (.fork (leaf 57731273252903) (leaf 61029808365639))) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 108203214755541699262988326)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 128108608643239))) (.fork (.fork (leaf 135805726957799) (leaf 131407277777095)) (.fork (leaf 131407277777063) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 135805726941351)) (.fork (leaf 131407143297191) (leaf 135805189808295)))) (.fork (.fork (leaf 9076870068535266394310) (.fork (leaf 9076870068535266394278) (leaf 8781695141208057757862))) (.fork (.fork (leaf 9076843046387410583718) (leaf 9076870067985174806694)) (.fork (leaf 1908841) (leaf 62129454243941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (.fork (leaf 57731273498665) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 66528037642281) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659657)) (.fork (leaf 128108608659625) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)))))) (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 1925227))) (.fork (leaf 61030211084363) (.fork (leaf 61030211084331) (leaf 67627280851019)))) (.fork (.fork (leaf 59930564976683) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 67627415068747) (leaf 61030076604459)) (.fork (leaf 58830516477995) (leaf 67627146371115))))) (.fork (.fork (.fork (leaf 109412288176133265261609034) (.fork (leaf 109412288176133265261609002) (leaf 109412288176132714901618730))) (.fork (leaf 138004750246123) (.fork (leaf 131407546245323) (leaf 131407546245291)))) (.fork (.fork (leaf 130307900334251) (.fork (leaf 138004616011979) (leaf 138004616011947))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962027)) (.fork (leaf 138004750229675) (leaf 131407411765419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 9224444023324234498250))) (.fork (leaf 9224444023324234498218) (.fork (leaf 8781713157805590528170) (leaf 9224444023324234301610)))) (.fork (.fork (leaf 9224435015574619766954) (.fork (leaf 9224444022773874507946) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 68726792478821) (leaf 59930565189677))))) (.fork (.fork (.fork (leaf 68726792478765) (.fork (leaf 62129722662957) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623227781164) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350669)))))) (.fork (.fork (.fork (.fork (leaf 130307900350637) (.fork (leaf 139104127639757) (leaf 139104127639725))) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))) (.fork (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324327)) (.fork (leaf 61030076833839) (leaf 69826438324271)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 110621361578709332299202606) (leaf 110621361574202983892762670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 131407411994799)))) (.fork (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 131407411798191))) (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462))) (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (.fork (leaf 70926084202577) (leaf 62129856716849)) (.fork (leaf 62129722695761) (leaf 70926084153425)))))) (.fork (.fork (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 132507192074449))) (.fork (leaf 141303419363537) (.fork (leaf 132507057856721) (leaf 141303419347153)))) (.fork (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 132506789224625))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733)))))) (.fork (.fork (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727)))) (.fork (.fork (leaf 65428660215895) (.fork (leaf 65428660215863) (leaf 65428660084791))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (leaf 135805995376855) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))))) (.fork (.fork (.fork (leaf 141303956299993) (.fork (leaf 136905775456473) (leaf 141303956185305))) (.fork (leaf 136904835801273) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)))) (.fork (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459)))))) (.fork (.fork (.fork (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504219)))) (.fork (.fork (leaf 67627683504187) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665179) (leaf 138005018665147))) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067180253)) (.fork (leaf 141304224653533) (leaf 139104664527069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127525053) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)))) (.fork (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 70927023792239))) (.fork (.fork (leaf 70927023726687) (leaf 69827243663455)) (.fork (leaf 69826975227999) (leaf 69826438225983))))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 141304358985967) (.fork (leaf 141304358887647) (leaf 140204578824415))) (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (leaf 2105473) (.fork (leaf 70927023841345) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 141304359002305))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (.fork (leaf 9482770506747171700960) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3285391) (leaf 3318163)) (.fork (leaf 3326211) (leaf 3350935))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (leaf 3178761) (.fork (leaf 3211529) (leaf 3227913))) (.fork (.fork (leaf 3293449) (leaf 3326217)) (.fork (leaf 3178765) (leaf 3195149))))) (.fork (.fork (.fork (leaf 3244301) (.fork (leaf 3260685) (leaf 3326221))) (.fork (leaf 3162383) (.fork (leaf 3211535) (leaf 3244303)))) (.fork (.fork (leaf 3260687) (.fork (leaf 3293455) (leaf 3326223))) (.fork (.fork (leaf 3424531) (leaf 3178773)) (.fork (leaf 3195157) (leaf 3227925)))))) (.fork (.fork (.fork (.fork (leaf 3277077) (.fork (leaf 3162391) (leaf 3211543))) (.fork (leaf 3375385) (.fork (leaf 3424537) (leaf 3522841)))) (.fork (.fork (leaf 3162395) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3375389) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3408159))))) (.fork (.fork (.fork (leaf 3440927) (.fork (leaf 3473695) (leaf 3522847))) (.fork (leaf 3178789) (.fork (leaf 3195173) (leaf 3227941)))) (.fork (.fork (leaf 3260709) (.fork (leaf 3309861) (leaf 3326245))) (.fork (.fork (leaf 3162407) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3457321))) (.fork (leaf 3522857) (.fork (leaf 3162411) (leaf 3195179)))) (.fork (.fork (leaf 3244331) (.fork (leaf 3309867) (leaf 3375405))) (.fork (.fork (leaf 3440941) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3408175))))) (.fork (.fork (.fork (leaf 3440943) (.fork (leaf 3457327) (leaf 3522863))) (.fork (leaf 3178801) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3522871) (leaf 3359035)))))) (.fork (.fork (.fork (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723))) (.fork (leaf 3522875) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (leaf 3440961) (.fork (leaf 3522881) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3293509) (leaf 3342661))))) (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3211601) (leaf 3244369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3375445) (.fork (leaf 3391829) (leaf 3424597))) (.fork (leaf 3539285) (.fork (leaf 3359063) (leaf 3424599)))) (.fork (.fork (leaf 3539287) (.fork (leaf 3178841) (leaf 3359067))) (.fork (.fork (leaf 3539291) (leaf 3178845)) (.fork (leaf 3195229) (leaf 3244381))))) (.fork (.fork (.fork (leaf 3277149) (.fork (leaf 3162463) (leaf 3211615))) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3293535)))) (.fork (.fork (leaf 3318163) (.fork (leaf 3440993) (leaf 3375461))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3539301) (leaf 3359079)))))) (.fork (.fork (.fork (.fork (leaf 3424615) (.fork (leaf 3457383) (leaf 3539303))) (.fork (leaf 3178857) (.fork (leaf 3211625) (leaf 3228009)))) (.fork (.fork (leaf 3309929) (.fork (leaf 3342697) (leaf 3359083))) (.fork (.fork (leaf 3457387) (leaf 3539307)) (.fork (leaf 3178861) (leaf 3195245))))) (.fork (.fork (.fork (leaf 3162479) (.fork (leaf 3211631) (leaf 3244399))) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3359091)))) (.fork (.fork (leaf 3391859) (.fork (leaf 3424627) (leaf 3539315))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791))) (.fork (leaf 3539327) (.fork (leaf 1245208) (leaf 1277980)))) (.fork (.fork (leaf 1294366) (.fork (leaf 1376296) (leaf 1409068))) (.fork (.fork (leaf 1425454) (leaf 1474612)) (.fork (leaf 1490998) (leaf 1523770)))))) (.fork (.fork (.fork (.fork (leaf 1736788) (.fork (leaf 1753174) (leaf 1785946))) (.fork (leaf 1867876) (.fork (leaf 1884262) (leaf 1917034)))) (.fork (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))) (.fork (.fork (leaf 1114120) (leaf 1146892)) (.fork (leaf 1163278) (leaf 1212436))))) (.fork (.fork (.fork (leaf 1228822) (.fork (leaf 1261594) (leaf 1343524))) (.fork (.fork (leaf 1359910) (leaf 1392682)) (.fork (leaf 1605700) (leaf 1622086)))) (.fork (.fork (leaf 1654858) (.fork (leaf 1769560) (leaf 1802332))) (.fork (.fork (leaf 1818718) (leaf 1900648)) (.fork (leaf 1933420) (leaf 1949806))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem exactSeed (f : Nat → Bool) : Claims f s0 ↔ Cert333556.Roots f := Iff.rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem start {f : Nat → Bool} (c : Cert333556.Roots f) : Good f s0 := init ((exactSeed f).mpr c)
def a0 : List Nat := [5100505088,9395472385,17985406978,17985800196,2555188035206958122131335022597,36243146758,37316888583,43759339528,52349274121,37316954122,39464437771,43759405068,52349339661,43759536142,52349470735,43759798288,52349732881,52350257170,234555518615963271040206867,28589718407188,46181904451605,81366276540438,151735020718103,46182978193432,81367350282265,151736094459930,151738241943579,151742536910876,310099059050525,327691245094942,362875617183775,433244361361440,327692318836769,362876690925602,433245435103267,362878838409252,433247582586917,433251877554214,32987764983847,50579951028264,85764323117097,156133067294762,50581561641003,85765933729836,156134677907501,85768081213486,156136825391151,156141120358448,314497105627185,367273663760434,437642407938099,332090902284340,367275274373173,437644018550838,367277421856823,437650461001784,32988838856761,59377117923386,94561490012219,94565248108604,164933992286269,164938287253566,314498179500095,340886458566720,446439574833217,446440111704130,446443332929603,50583172646980,59379265669189,59379802540102,332092513290311,340888606312520,393665164445769,393665701316682,85771840227403,94567933249612,94568470120525,367281180870734,393669996808271,499223113074768,16913434705,16913303634,16912517203,34630240340,34630174805,15301904470,3169281252226150223904815188055,51277367384,51277236313,51276974170,51276449883,68994173020,50740365405,50740103262,50739578975,68994107488,49666361441,68993976418,47518353507,68993714276,68993189989,309513052259448694554757222,156149175388263,164945268410472,164945805281385,437658516031594,446454609053803,446455145924716,21208795245,21206960238,20671924335,30335600752,19596347505,3327718239459403756234183542898,55572858995,55572727924,55570892917,55035857014,60404697207,55034022008,64699533433,53960280186,64700319867,60402731132,290175256984305836835211389,213330223204478,494840100849791,494840100718720,494839563847809,248519427786882,248519427655811,248518890784900,565213677258885,33021397127,31408621704,31946541193,31945492618,33019234443,26576783500,66311587981,67385329806,65774127247,65773602960,65772554385,67385395346,66309425299,67384739988,67384215701,67383167126,60941764759,60940716184,56645748889,302267762492004626020763802,274910391470235,266113224181916,266113223657629,266113222609054,274909317204127,274909315631264,257312835668129,257312834619554,556419732113572,547622564825253,547622563252390,556418657847463,556418657323176,556418656274601,538822176311466,538822175262891,538817880295596,279308438046893,266113759545519,279307900127408,279307899078833,261711418067122,261707123099827,560817778690228,547623101761717,547623100188854,560817241295031,560817239722168,543220759759033,543220758710458,279309511919803,274910926440637,279308974524606,279308972951743,560818852563137,556420268656834,556420268132547,556420267083972,560818315167941,560818314643654,560818313595079,552017926654152,552017925605577,552013630638282,283708095367371,283708095236300,283707558365389,565217436010702,565217435879631,565217435617488,565216899008721,565215824480466,459410703171545494076164310,459410703171545494345058521,20284766926826317993020278772697307,27599157735718176917727,2079964022845956595806848924893103446132967,4215751915360192745,35125825667539936905453,297430878405752597983201518,379629716617174097436412151,393659256113405,398961164933269543423674623,33945666458381073975554,1339508263928650749553873880646568086112538,110876395803,276871759909884336914172190,372366272082772259572418853,20852783344124905237900351823284531,24990285875059754478898260718422341,302266581738260909161515336,45454596981626393364810,2846334344300562825,309522350535468915193940381,3723878398533872699523302984115,37783526090991440660920,301054554145080655097792955,3070215825937757376390993578436,4258801486053222772728764074494,33797750194831491500543]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 2048 (Replay.Compact.unpack 512 2048 321470050318848253801172368214479232508895223260791591942998298482828285476701026600342087675668291217186864157721756293135598306516305022118126127587250297323113311704668390132423912089105295874808353073060679804977988296060525150397203566471087542604743826362448974344879067101435164091442651643169276586993995362557533129600234196865311192999849573410833891444495976710247046514931168611235550592285205626562891076904506575723741055703577748190136674753331129097171484891779531993193572223971497153558940641125036041851704507739657816281141807737853470977247132999680498678733443580511624916584946767310966360726196620597787764549657730045760622544326142677495923922966028960939185563030570140648761289042305597960430058138169150525311354216108361040330571140384113695058577240058166731581059799810475782626829411182308148753948253205008476247348456203056910949161566247539668545184005321807417205896246984279674658323710894459022641654125377730603623253018246461357646202519881785072952024988705228636517965289489861479533010418792846195928888072644397296609927620417443882864532759402745476879606260368349175298096694131464368913403481347700670496398859533834572601418028060755388556391402941994338987138364132056083203229121227755787622045857217359950249084399795805281675744410576886368290975112913568568588204437464584511522564343117784493767557556836647847427329012221008144892723837182746168312835024682102049933216932371306852729542956480661602772778634538257838964197510055708884761410283417355525398300283230971236967359365893139599906426354998101218105157659477862763733861778229864597455257660967142102624039565074942243791687729555224453371920684194588294216628671957669242466792787013584799690497546705512969188025439072215717813997083650130303970683652402440039596831502812788548182268699309394636384007344733959284679077733706819032413674238749505502048850715503881851767933741162937834281236193764071717286629138670356381074878084361964055077653812793452147710565355185208247967534482789876584860171884513790529706723841302866153954923908658687545672195623062823360556692166852316681990610563919790015712522045843894895337893467016343767791605080691012321028022694191079358444540185988337612759753067641253157500545916848002182543342596054638833836142790877716115379536993827820894631358579150721242760062345906435519447907588457215000331032854583897593306962952084071819955034069167794221327258106852970447182931840861273907528163260844223507138380737441072333900158635640474265031184550315892227932330522132949477338046873650723625907271767375784345703734361190770609366932313483926592539791076481290180182817650813986920903929467303951828940437570365255530416436599153669431104248860331828989870243594583694032217828074252858819220280266303737218180281934044421842911500736535163592288481592241937224521945924029430887411257439040483021821004442459370997822666772990977018973562793379957216930780021067241242200036404735257700171936972604060270597121298808267644441453219062113549298229143861463425360260572585084727435924860282819843488498387747232439400625963670041628484211807959539813638319183357295088437604580435705777619669278985399316677340454565117409580818245652201270472374570568349381609661118045136668650541832864195077238961897709178050921000478336732100475079534772849321736507823797917362691898020984947628733158226177934430561868934058443302958735757491175949237747169457385737126547056035957262274547139506412510780098287240838270667289218079049231724542529145365448158940494711728106702188399402810096927719463863275686063849637849342657007375667304368177747376203936601728920970237205083946725505300561191242398293060929550189399430841148222993925366919743816459174732537898019116270938799211565517322214008946690)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309522350283265126031854081,1792717325280772830698851371525,267204781166088321321798150,20771049518427755739205377152879117,309522350427382521452694036,2971266472762497472589513132813,37387422305038,37387422173967,37386885303056,318896762948369,318896762817298,389266044062483,318896225946388,72576089885461,72576089754390,72575552883479,354085430528792,354085430397721,354084893526810,354084893264667,107764757334812,107764220463901,389273561107230,120960507808543,129756600830752,129757137701665,402469848451874,411265941474083,411266478344996,402469311056677,411265404078886,125359091256103,125359090862888,125358553991977,125358553467690,266097116482347,125355332242220,266097116089133,406868431899438,406868430981935,547606457191216,406867894111025,547606457125682,406864672885555,547606456208180,134156258020149,274894283442998,134154647145271,134154646620984,134152499137337,274894282984250,274894282459963,415665598663484,415665598401341,415665597877054,556403624086335,415663987788608,415663987264321,556403623889730,415661839780675,556403623627588,556403623103301,138554304334662,279292866825031,138553230592840,279292866693961,138551082584906,279292866431819,279292865907532,420063645240141,420063644453710,560802207468367,420062570711888,560802207337297,560802206550866,160547758836563,230917039950676,160547756870485,195732667796310,230917039885143,160547219999576,230921334983513,195732665830234,230917037919067,442057099479900,512426380594014,442057097513823,477242008439648,512426380528481,442056560642914,512430675626851,169344925600612,239714206845797,169344923765606,239714206649191,169343313152872,450854266243945,486039175400298,521223547489131,450854264408940,486039175203693,521223547292526,450852653796207,521227842521968,486039173368689,521223545457522,173742972177267,244112790227828,173742970342261,244112790096758,173741896600439,244112788261752,455252312820601,490437758782330,455252310985595,455251237243772,490437756816253,481643276635006,468448599706495,481643813505920,481642739239809,235322603572098,508035851193219,516831944215428,516832481086341,516831406295942,2810305546744662919,27894738008425143634826,25385530401691149667212,3296971418328042385,1557253750077788893370729159844776258079645,20852575296445711892293424809937843,19180023936471727815964693173432626615317466108,308312834348003921971907581,2931588307957787853947193658367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 2560 (Replay.Compact.unpack 512 2560 11552877073518046723855933110800787654706358764631338241442409691775409630523831146730978750889988081478288667995319415430069395524462703651282188612985179602328938573648236661912051912024591532083404772779848187435253486080919680792981392317074072440461899185976439753143636281875170535770508070499511672977151133031434529683050278501363498744124596594843932393913778111438335914402903868504388680159592389873146592682666736833771223410954942725216060325227002356538862667403359362470845419012285422453159553441682714691338493804150576128203470968995699848395981922598555731287293151503551253465175736774086122914759016743650494473507355876077837295471853102489782549773860354736050190003312292103220776818633026708781014290279739102833115564041198148473107621908030619255099294135849117167150091767156941537521325457267319123309322762782052229188652550838404866838340635615167496953170485844866567052013736508715111102157088136065139014403264259489722621797230320869915368030648456704714212719915520251024450716022910475548332824395479141931919890047436957760028506365268665302209088127297711465464665312430967077113669478451591583893035147106685189675298899160067295952376971046467612527565481021066021880484083978332424263770422994288158031709640207588973138192706713216515930938000666484018798998332144764371390902044117743805680696315308535870576600471497169566211075087275942295648747555861571330627171652812682869524873635227343545429874637048777669124806653838481150715865177682937990246117024517879375227053488905629533517680580399925953747559331679905288202001332222153868698273530707763022781928868748264107218198894163315251955647257904628634775584941089314893489984292031268170786768074398369154733210051065307845404474907200772530506256373266888834104190654928000498715655008352724531147299103348277019492601137488353434672717668380343733455603092546043874236976720305786412747904245539929547886088780256739050609698299362830703094777113576145697413471066635576044955182907235236839702296159605758714337576113810860529307341149678520898810602693523056530711871015554213554708334110529790664054498363538178248500028755453669811139365209946809793222870135325827761936157189759145525234092493542419658312613198064407517138228186703863242127070385704264451712786454252230684756427527702899584509897758784422906425347272746421480505095075892442348002612953163633375398463436719937172974776566967150055066973630262604428336796276760203974330744222139700374305696428085072187345887537837710398919070682655131929598736526902320441249501851532529699789981173712032319011940653763930913937842103147243893651918323432944685349245659629191244663285215840187431499157874718310089774754128219903423417458779381444476899363798060342740721050276045729371226743300916867537774529030657226267851871874848123303684567666613157691409191303813631110050122671722908797508515220235760386214031656526473015263808512555944445379403420408849743486207110667666617258662123275592880534983930847611281926736398505680305421174896129375530283746331489314247375171738879061263127128672193642935844740783973654303888737790350663024386058752153879399832881916316510543093694305293265734527212847326642605516760450362904864805362535611126319375935352411960266048263654345091068761427596943231214895369886030378951153760286890623902309900340118146117433301102)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [308311210854361661912189962,3296966988606114829,36602538102929017277455,2456354751308286840052063571103,36749823440260585721017,374782205314674245554703572,1881891329073827099825386261797,4258801492398902734084849831278,2341308192612594500829734014507462941773200,297423351269384841254342033,34888101834201523257013694065053149,34888101825733434709512882138418674,696982703330828670541331277600146264428021,1852177137516074153362888297981,36896911294401845988863]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 3072 (Replay.Compact.unpack 512 3072 5719021891509301607582267767276378693136474447631656037527022415574445738011582642039645152084530455103062303214554677254261277462756940954614959932925164016286189883226485014610518898425666755113132049716219525599760333802257065908209977321937737291698612040937628557575708308157083409176202307829027684665442855637592009296438402159536716935627196902961564240094214078378745077875285231600482763180890885499392904377195954918144184762970122089060968860905201579492583442884154058437131688052297611982726667383424626991609087376240469978051454845475475853848206308665146392838182865773236789472961877204407578365755839456780926080475085912191946437626072789855419492385429309929151507875598966658964912906973774818703574308944459044898133909803033181893471842272429094127870313029455281574115979192605143520149492190395876038501508627335022415105401135742627521162695317963087036214243269968782169618248062477965158796253744451168052137423436741833288528126219474267574387660861890727003873301343621250137790939883363304256435348588986660763014088207616123351716697620267804267407078091710388139604314977475247932836013668248847370586400608326482863799690302619438126087714707967977906336544601605006752311467732761632090643412242922152768482589055508158315691939685330618758456445340039921641470010601924530865475124887489163437882740071751697585337133308971514082006506993184392398490950559667824550557616346289997580629983569080791908976510838802365647861406253181726895440621796612288896416083865825804391094025849487476870743086523054487739846925018147863160060932729649864369809608481027840501429794590483434018530067547754445761051427539564982180701078960508892408193998591953151698142325333279413402200922381395105566779576959217744564514082454884079889372877060561826415975146247915193421427498662429918940094772969708682000072793747507408215354380296273408646468342647487371026110589131633554666592029654385106199775162031022660534410075361304208371975389195426722944908372582221044264733258682623505293411413057526089982344231944667746515771757781522706975595074388347615076239335383205488813552457645580687163891554867504982046185492854187886210948381882027854833339211983980666739491059023137178357851769873535633007597531070506456409298091550041940079368646052937103358616457586241547535890580703675157313871646714003862943790478471373088580641397991292023404225087647912189469151426379476757592480043215672928479993945491707142758617331653909308048333022698763195523665199261568690516461872613345485601305157751722082059663802851786201581428361236864632485417310779288976762375420548776902290614793658659180110759654935096602289997000219977594984209244645052401129140092183351617555322640186957866898334497307433630900446691900148173643684514342219667496601608051597347456930568133349417157778)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [850148571453999752141022818522028967875072122958876182,521223543852723,4258801492399028843700305563325,4258801492399208987685400383230,305886274800611404637605648,165508845654262083188857611139255930658,4287706148860563235,34888210782596386873351723057188697,19311131982072180606163021475417946,285803330255489439759525279982578601980,4287941463410446335]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 3584 (Replay.Compact.unpack 512 3584 90945945870081708036036147842002376020024948151327478789778659633899102218950762179664873501765501768023396431410722856309896304940637309360798662932951491632216873245371208590911462015262579571924457945558911817845066918470892193126609465564699554401454726129073239876952100944400604441911914283485035415684818069490615380148382495489904087399881850358553916731929279244138521412024950726760921522044006779985467174336145258481717779297636901875792486277023618489184479587050175179809155060895929491655922808550785547669483649259580292501711022351958922528016410737609748619606179092773741934224176707681320371292499174080475765852449552379705878627263512580200261171153293678468777907390218609006444548731246607669597422437294709205757303868735370865080847057623144315250079196506437238671709228253156387450549584365350616889452243293324728703828070200178668800079148069131642165089732171182041027964400274803327504844547917548925488690996968559398678297802991589653153473581585185313472801483882156382130507099073606150200508793857734966039551214018174805793727071809683151535329356202510316649899177737144964056982798311792905979444711575768262085279904749680427355646368817449702431561527360269567575889322659391608790638983340664036971349810519729470866814376583827567927556742994963271349949039030384061019210591585001595493333526270811061970292221809614090318775804063252253306174241857366742540675025454320538361817852890464844576224160473650499511682632766586893604952100599894868655631934557407611235049910154237512701704384757827720645896577685563212239059235962730672300658781944529250247196282182755628277227495690805209181286752577065968783738050463201370849177797163055240559288916579241178291824954904910804355610638603310158711897036593467882192029243425601131705699656567790855305694267798524165321495767472678688227880901396111337105032693696452965029545547993493944356152736513746439690821381036111013015621474305241435247675062162500854335519301146081648865123388067696818586287638519107264169348928194614881577168381332740137641412849861039784479781302086355886876960298288450366601700355020453376296248396835160302119734117797969229269773351073270252177398305338208280853962425687436542704070437601111314324024126814595781216208336126963348130700432876316727371341534933596724173082717026860595348744462137693778343928746204427193915144176985946393206967930300614735363892887070646370717820317374822055071455292082492961353181451905387982402367979679789893592684869930452919258145049045790086775619257344466820935385708313656388242418864636166488554310825069235195151997171341401270881629166540955180843841732770016576964671899012169119564661636015147448803887971793655751522334367588665353701684534521920025112826526378904062417767337839129481391375570)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [519873229052600431406256237,269616138650479159271526563,2558288692545687716,25680714340065568034982,302259497323733326052528295,4594223587372929206,302259497161586129560375483,2069086287733614592039125919798403106410712,1388510253262560120437959129314795220832696,35125609417774827147723,24795162524941239325133,28189687753052203094483,37634745028552403784149,1361287663908885043360889160720253763916260,76738991622333056479996615752632605604639165270002238447849978,1143500082054726903958190199863614570856919004771586559]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 4096 (Replay.Compact.unpack 512 4096 5160706417348374851008892327287183609262974924844151379276004893503706353555254831504396383693133959146035756707625334157778788476872819703220419189378212521507658174084751468693061859878963643364709204629875138875681532375824435217894657946202288051745759295354938687365728134724014531934837551180088329978270015876200337887167547490181179991103212555145984321353908483763350087049541092917299252848766266967901552829831339614284550913128424669377851196256371935092855637392355225376425852197524708403917460040986935270404722652421456559834585747945140253919457866772065533109325269788871670554099658613486265464024686600756450801365476978268800023290143447746516446140704384066862731469302773693924824617349700400765450197986595049739147163370211498859778187660661569182923805317898007403566787572816635451204576278880454664475182484784777122520027603828087418633783840208999925999994347484289018072072323281128272301068133842991506329540478317137057462877942178159265998642360449154447912735833117097938219141341356401616440783581673643330758343198867501531382227272491150295575059777234211887634925624272311362811692570530998822828846464618391667833287953549957240549716514979863016998130285881639674747117475450884893116042339270593672632639559923620761873456495031561559275934841661335587277285108670022565367021474343531843834002456904106818341835848164616323245531703541853825812552747450222241273359842114722932178383299366407443849524219268822346209850799760369390211719554069781233465351250052767013493116454712622377225410658852057876877242597577364827857435288970228295957940283205220885228129529975552350960349295865275483016659229442460615848404345165647780741634356332250923708065300653499384498471979934761030199720684873386887651749124122162103863857741518438646146117214763701887752212603418801795646238882385756195611446563738286502056625578168224332558359518640557583721231551904975617362541875338262771037897628778608404731311994016863789097814298687776928855507648414146321639248714422376280284556596000451182264498436309424887267232584543479058717579653470471456842676591872997915048614082814166249819824427738833331353932997900983803915326494181738527293849599684787250982056009609155668745005535585531687286916084988058352652018559758361355834366890615928221427769427733877739672030283591239461049356006530649055380160229367081504733654782944460882379819198205234949361739702193983128798657440939307337075723492703517254470903471698876782195737444631743117042598794420012563578568744566080450041452658852630507794949784356070927861928898250861189834830838010928542279470949014446031159902740677065340995201587862045706670455061160867719966434148355480268628177480152904930212935501268115106003930214809876621450481281368779441796021654492475183287260318389039968502558919285879650743852952520485247741)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [19311062638084656663907589525017171,2357307450938068440418406928981,299848729882737921609733075,28272977366043552386094273769785281352028863786535922980945388411898795007]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 4608 (Replay.Compact.unpack 512 4608 3434321871057247306186710560146669209664496086806924739307163585472408814563277378924789891392051840809583032476214044745524887621782640079251042366469027313946035743456573643238659488714394211503335679987309187630780414928707757493583836275211229898903309893490530894634289051147172326337524062734745845600428835547985816546231672184562605613629201009159812687633605484763579532765208123233937482909353651587128392098404853767392784561330043823485134461353721406955450170418216363783595365213628289989576353506076499623274834307906414193407383239154156858045821832123341209793461001756772533722844650326175912529786099180887117301348441531478177680587115657631003284933874257833467524068431584131634295324179866453798831030608489385333259266599999377947548535322048366470261444558178939374169720660565338791181718975755365853481669270519082041225996746085729206894379340835608602707730357386266138249890425086689809515898324421708297970717055805691119043433885259851044759211345467899508569461649851196310227704929428160300982207875154150165737081143168578930109198486789345991947737786043561358411080073195920966279927320266016674356979162616812257919187823004296516850286280595621360677731902706492632112181805598844986638374670283180809118580526511651242507985524811714017022336875542252931785243167580334127507613413710750198430002080541494109492137045829112483664624728953195520967138586538327991412104670762034933470785992147587937442252403250598924902149037470147385276742405126835376681148908512450394116790374240881395740258265104653135215386421204472777921440181866530463013423826753981505891272110340072754414609616002559845301264695384555313477732053871140442628506661856776701545700198681851110902283601855138472174014670887689838190041167716214223195362687241743869695286994096022018547424233043395972271828711217695967677472825944579114129051384028448405352364595318499629065165623545740118315979627258473572331545083588861127686134096140324652315109224531862180105281240259517587715803826653824654679868019325489511771711392956300487392245606951509829118418834835170545719513788093141079097826738030564614279265630961264125220450092821903876384114240841142056046839843907984636578734208813226775557092759055069943337621337588921523127791366243754401047987386412484269965065608330754833113427503046470943474330985953696748217047004406120288592234413007204709530543313914253702619774981198201983511946519947813015263207419270978977619682524074533464640689160255821162668804659244927289412233940385512105068101145271104229818033148717311447733910560182408941118029899422849794044002349033420639003770470015830970693377153974334479280959128231559415792382463908397634392587167353886874097317249594783320722617827290359882060402101586488194026864865526307814162240253144)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2357307453446897929532529218644,382646959838319,2525685437399370349226075919489,4215644158388507895,33650104160455031428355,2357307450938068433821337163049,36749823644775654266155,27894593589770247902508,20771623987893881337091418655855922,2357307452118732356225441502516,19960248363496042059649643313403332,19960248357444181765597912844375516,19960248357445214855567731030529507,14848506652144307909084099893892583,30993334403585202578515475069605357,2179001770810963791306396898800,127827189913591418706602931006624034957495852609796720728454362004286182815675478906344959]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 5120 (Replay.Compact.unpack 512 5120 295584817345516979837548006176808221152197568140577338460231602657911698219067949998508233118466603514682643081148222872712259386443565484502097297693019214665534691509851329045190414883118338992015221627507067413772821153430585602488632449202539018564697763250451015336540853517840311064316602974890476349969287271657604669304974125249299347729969160229953519227039314677804587822069279017890719459675496956754191174935550703788205889961574480358235032360543815499962370169841145348212941951739997705333072506968223004592579204919293851216662840273478656654188294432533679340192039225082798871461176240283975722891884218719875782676865321278554618877503664340379732262447539147804836001629282376256441220948588474080385571237267666541474966460670247572442463863199543465389139123143436260419215665364308239373975442207431716126969908408574618847208280561313535839736583824910508417962018585792166315991165514196859502690228738923185614116957705259053378363563008915507148876381868376497810633267350960576869582118434121770763994620597698574047210999778498573170874145356794272593675375796502446944086315505854093409471226620339139920886223227831382942989614154764195747089221808961739198403605997379368420966306350221553609561785565851423013573986289605562121145958264961332020512766527018533539647343802607988474211774625867515362162611899824207576416346457287713900069136232339748901370895807082733533366175080976177687757750028488015912938031720116582637137413107467131267590201115292705334607792576595173711989738282929373529647038621928937343092799162666455414474356570000313964952497309382527929134067116599748788537788736787449375627497887881352621096273489600264078102044452948419454369717773182558880103747921585405523428426550692770669996520751999292399888193860070057935204668621484771851186127298494289824005840800872377036838282291763815368707322457674811574229800259609569757989110826714804683000295660939452402895834514087559853103276036396522982539397859582888494842190021991778027981171697678642922277087152057365046016475381010513745468617626073323484006907841745910645671891728873617796037793641591915824489103759772396181143887817688845985669596466795450622660909682625683981414013127678705118900900256529578126388545538367492230475530245857578288136034296690466120038983521997561586018701957030213893979621742099976187398591938991052058621412379990875667174769118556381333128968113234832080671653842700029694925017079526980199214618120612787106143063897993807687098212439907135658404107310304750857444451093578063369647048821376486372215356978324065031520612500489849957159214815253998761067105439474820640924100806315456945078075416126756615227141277172844274899275579751694266164222942261215549773143059784003723597877873275895858882492488655283452409817117299025831928176)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [35126618309886282602170,35126618309886286763707,3405060008143427265,413831213629172283040687008085848350660347,712452460552244166824447278340164982433842850559039254,2565139919048324641509446326041,577170740356342609080727552959273228179226,28042438110221288937261,15172965801606695946030610273998640,120947913956924366239364898266107685824131173062467,4017560550699112260,287757257194588451726268326,1437510914099175259177717387814581303383977,141776275190055225444230373490308032904714453653422,282919045699440450763823023,3208867530255628744059902891953,241808926157854640993081267,31436800801886366504887,19311151829005442614013734154409914,282918750533501067196700603,29665499290362982897597,104432244670,287758586296972062819030975,10616368957642378879003556824020103806006204353,146231307326075310523560380564234180546,20932100390462391452028047697516483,11776089417609015085696787562216567460358920144,256318839808288192746100689,282919045699420643714734034,10616445213458980584929498959612614205047150591]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 5632 (Replay.Compact.unpack 512 5632 70665289379354200037058987897486019446721446201381609028229351603187585100075050701216292041159005713580565337576053463561314474014041927501156545634055644121560907961750869628561586757951942486285213535443171189149457774051582143717863779350460939874660299374908093737253833153749993674840137202799434862513009100705824355623504628022103658037330514464962391799139033348840548248126272523814922435539726514847995782712408052355497128888464402541960641216912774559598225145001599214131841182081612167417643388402620639392303861157494843024067783626283071003718919191484954070367750472144304600918334371528259067498036233317242104439136418841056968263176316814915945865142593933388189473979274056026233537418761549013493965267163747893508839530560593547716193507386651459421559472673448908244786210135792743592218299939011277490667292747187942230396217974723454643872175570399584480177472226792918144241092562271148316310800419078880777056721049647832815565256169285000157980907183908759105341499095708730567631892571875403811801138494887628562816400773485719305979077332261865903564504851797868721099534415062477741142842628962694627884537461833507628811169775381849540724101624154619242825054459536345022168430529910600572270467660409759485744934530388361546854819800363111921080062970586351471787059222610018540564729511850351264485840986628889101985204885488505778756988789240524973428434351817420612982673181715105164496235024666260515405537118908860629840682832175011807948470816777444735133728846332419121180299751831111069834440595385471114931082007924956997126411231565133107071670839540403620067445754093063366852240627843540315132152032329401519138173527909180387694058840900934776210313064421696453813094242756027621442087026549370874583254021610870263785434000775434701981253367655250187905745338299265544262496868656030218171186238567288392993801911546613704894850437778211177918432100940612746375771214713455889473713693258038708201943671447064638068557663090419828130304669599713683092167809767656969565192654712593133421615914843185506924429968378018966106804352921617851326044984867103246565391540594438153431752728952777328079598932877032987933723872954650846063116389439622013368278615758470425414970690883588997740643835556011360018748752758611103433321184746263517226363069738939817423270567012950254961199024413926021454090644622765573453572623144406086411659631279911342031024631099052620252812940917403407693928180394363902705295212236265950079066629719931022445806180404808459165722410431499321155191134504377711002645945650199506824507259511315228209720254977622104218316870004802685388205041527580908113901028426236237479478503806256339029037650374885614660900239704497324291285048992634866218907270010958174008836442449803263796573487266372522962880607038306136617082618542007704400149780540782056418878341259648)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30108185119335798413317,34831632655246777522404,287757257194588425956464950,282922292308369815158004026,3044796223718693183,326426352707284061521254722,2683989421245119762466266880338,88860825939,4215751927441725783,4287809520941865307,4287530210892945756,96913889633,38733272719353108177348029144731967581500263766374,2357314711724596440168829655408,269620860728786651971918194,18093949665748455910763637523061141,286545527307685660637403542,246645219479910935165278616,19311062674353023493760250133977502,88862857631,19311181539570813168124375574878703,158196225428299968462036960983726791159,5836425540525662671685338528673292811227697145387881372156,87787084286,1295946803563960162659179125687480253422079]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 6144 (Replay.Compact.unpack 512 6144 26244432561563078543523218200395143686043556553256136261202323990223445762875706066463018644286152161212131522775326065530136789231765062174709637673407735279320520737207038161954235476517854268363850022511276146073111593976756927704763468231640250174047667070746842682893134259314436655041809790533812051475730148109439940444678712475359990268728820523375291664681624058071970626182081845717687012378702136771624259832215418767409043900608119470110648401242380513292410251180557625422545214645861841184320885928876224639269180544141683516132673392635578351138691369412165093649696235442703547713885471813932470430464452813529831839573953849359490058909994593101644171968961880326404876174777991502967768664120049647700979016597288247389485355607093775507619128639886543426530029446470444777383760135969504757329344269918552750278559383614676840916413577905320309541694825931066256044479555362586624915670226790290690681800394303648102556428315634806993388537810861868803169474509123439410198453053733754356386232222303361816954654108662574929442426823973397813855126810435801518901081928700847436191042440646990277252775499209317439970039127501290363777809001552134153041260336935835024508217647365545194347073691506085862918993547353733052960484689770405749567615751230624861916883739625936569583506417784794055445842031880897587383165361677297288596116567926661091719637711246761324618822986428267311581514736218608741269546894612084402517843589262128970313250409488609366012900101498620325414141569348201978241782634071004113968225165795680569346245294738314490516300520270378699411244584003670734620541821865976850831902067909718833520247065688681978320505803641424476915841707734224941925293725548285692100184331237452423611800020835632808998626831941019316520121112741859822910717553072939726470826886959997094254155807275296993984451188592367366265367543830435169714283820492148226932390928106470902448884187107079467053005838699361925912490786548070444204073326179037154755329041942160797095927764482285062614145283373849670657883289569655467297996990965951068432824010451004851077801406998666098785890622584517254832378149072895890973304243485526387932134474253754165062953670519712195249396303175243256182405269191866495116673050458242929431592244972961621207929510787819311414259484093603016239538472413527443188082334495711305429030954941476010870661287230751584197528728766608566707678612627299039722313333252211213212023541972001919677106806288915679412618497811407482846018507594821013083161604736511227927402995865930674694817734999715738144911329137135971275575859807530433067845828935134650963727758672997561923134439679932797103558143064283572442854880048664149808364110201682311258022718819222026942379129341478863175463377573448858793590580866314869281649331118612962164719183644528517393293497919682925954678691191138006271185912896452508938174298619188470524512846106687314548)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [287757257608928423469488724,10616368957642379186070723566488029288634391132,2357314711724722540958396029750,158196225329264765319584909517331733308,1295943478708920572749211738687335934761837,2357307455365359313203153967993,86969651579740838110987415712138927939054960155547,5836446492613135480193961409949350891311797887615568747519]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 6656 (Replay.Compact.unpack 512 6656 76378487237058578905439308894147093131997942912853116808347828379915256905691907425946678384604540620592530573714731452681528218381763326483130097137926783652001489227395215020375744993964767962634178186187132223785207063053232098647705090794912995050992158557581239415028365203110718371087339448420668245661791318080945887818392387181995787331581868112408021653860659297548460190371418785021163214585028754600181691273396302785860578694393194440581681733250514088476108869595337136454923253099052252902424012825243801683965534475966295786036161857219282001217297314585201915465516308022135334175066032480512480422543618647950699923309179929292541559386763338066735694393505329915975310017433717927719278663799314155346971479304545234484048217913337281645980800201176572689113809466498179495384601014195756995980464467492835604669789927777173074885251468177498471864585878112504719405673384309982459267554229459037524680053051192061194568901625906397091589263581102383787089838790417866560122128029968416091630128615816543082600072992117550267619903159792701135867850097926405807109824811990364787839217437419537871771014080843380984961484815840538173905514167814191796183059429117017851034530480796680332185388311935271985947895188210649930347506814637640476133265848435337987194159544330080898103287803758231592533358751533321321424979551399838434068345669048352082953273395437583047943877936587500824996753381794613616800596948874764780395750837762310044890525072563987449716166556098340750661340237836699620905695724763568063514580055675074144200442289295130900943301608841101270265722643740826325025358555888399140329167093345537373927178983645160907077589969251449610350650921083359216427320237459919902283675757013583124753696263138261578929821753627168213471755140780186460395064998521060546430898380408202226911135205807631063464268080668494486288825479571938310784258054317809523194018554748101005162472477610618072388688887037306555495090242616927743440393473387328774296740755025682423549445087193853714471454852434553247198179790877614203751217876201256397254307395112762284749337001702477616429682678890924670800151649479071463149366855827369888842746843646063914870467435595387664909575965579244452388490258193783453132261521221008896634002415673709241491499851713774681361514329028562704674134510654489477098881273000673542554069597162196141258695855669410549841595593389648102697764830983904787446742567841580251060639555328059466025772251645582177656216646709595585386595575402225036777334113467974203452177662547743770915330486845275455281268894298133140122399442865628817298549121918650105832672850870422401549070705698151622673953312478704518484134448492046003371253480349872386362814299793726887584290119116469348886512)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5836410556843984399746129175982111834567926175282032155704,256315298033415040828841092,287757257735029213035863524,86969294501006369724314520711222870291479403830757,19311062673144097674035652079066606,75275095902103782092297147344985395688509295304184,7994466605343942975492301690514800345404347064761253502463]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 7168 (Replay.Compact.unpack 512 7168 1359362737190135508677077357633270785774246828664492185857614091632894723912500413854954593942895756125406634756824684438641646711922648673354493725680234318507222292197545633456041430904912306020105452194263004570179086298732269557869703926866473235960753142761039802411420507057935930647255910636122453125372676938374127447765959256691797367105532497818393770564032622752732819175762967137805267412370157749751048380629495207821653331096037753944963778745679234325291601448489401540611526038262422094096712065798254335227697606267006672783453682910773520732733513568605379898002972290370812443383273280575407558243823557794644445602048838732526577042448106704628089525051851979630909132451504265917998057780969349362416592944944163234324455416362003898575295811214378981133560832242983153504107635972512928112532246191659804526741199793441540287885207154617883189264567953946868220066046001390427168868292624375054903978811963401978522960962642404905191370992757501675193444505143089197545347135173525575128367159803199377126941223942849067673867168347857570672974704472457627536001045931806447573285751253553984611292428358887133954006648522115711348124398232587630305516563851765668130606703209187905288932128280281154477212310587926775969085847492580692692606707967131252774189476155969738735491815089785307985270013945407665569191219033977581317854540772270388165184515371270543809344696877050315439720498600526548812693259338154401809303005581160257645192279298624923239629037209415363200392235804016873123159713400692881648951923340878719662864909197633474593022069571303469506951978613678040545541470583109990448701793471192774782549710750403463874042352990886858769434474525241568288489871335738657972287455503037853099198704236104894357902569144474151104468499930314894426679349810090843821990416216369790354659485287539446064465276686035383164338470679198190493085580245115479972620074123505501535761863147066036328097799571822525212608682970551646126521764688799440646682486042724840603966840876248109820100742794558984406360399931822596685526510140360541846359007099228051258117182785490712254205035102068135289935933044847274770096967527316754358768672062528423852488684142712729769233484528603315527875811540594136873398887425448108425430230024210612679243295696730123280582079658630567670348064718856283089547335134730182593291852163183331414217733054071942981002645010564593138657608106102730759746778143959100546285645438591166041546072591045761348391627951876929200078327978820701888062265457436525010472847268262159497476406020500754767114159585775782020319883280574946976328648044965786429154437640025801783882280286312670929600371162811474633612667768860385121550929343122293655973682599532012116455151233912541614661864117330472485139899704186239484455169376)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [450828761439898,35126618309886286307033,3134879219168255717,96835099842129960710526850370532710844482650939128,239280350383217603037129673429980815122,3062687468871851795,1295950127039360021299745636718841008824089,2654275228358480268711885610780,3134879219168255777,257879075372624597942732893487337119527,4179566972655345448,287757258005308963430932277,2357307450938068649350852419383,2357307450938068653749435866936,1437510914099175259178160253774343463640889,1437510914099175259178160109659155387785018,1960184629689736739063808068263940158922555,2357319548609043087908461158205,2357319547427514610715342446399,287757257717014814530051904,287757257194588454414294850,287757257194588453877423939,2357319547427460558722378800964,2357319547427460558722915671877,158196225566963760562653263009207885638,287757257194588458709393223,287757257194588456025169736,712457212618071256621223473309836035233193335355416405,158196225448107009090657167759393365866,9514444770155990276904629582643646344021492939797133828036,35126618375858058239945,5836410565979485040613890386773374930417932280512974626763,35126618309886283784145,35126618382455128006610,35126618369260988473299,35126654446436519059412,35126618309886286012373,86969294501006369724532451359137409703755439710176,391674882307407229628794161339534117479751489009626928391162896354,19311191443089946445205894743760873,1295943476274704497740556216480943791448046,14452342177633425911035999278466036630345293816,3208988432430023237098808713215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 7680 (Replay.Compact.unpack 512 7680 22493299209221324168144065555932993786041561039076187451091719793174126440371563295724525234510043300464665217520229676023456613062011753338821831574438550743421527239211268751754110016723303900733313668462833941551326145519919689120990446441953048726212802672955049845083351512752881586304776126346721149294078761592396820871295940503487233766522396812250588512781539773297928122509676137304964898384431538535322343887495392670610420129336981147926830609651798684971437716029927096985898722609379624644177644725748211912453733901538858226900868364521059524728236634467532666642078539412215032272768179939540825894398956215083987024304881768904549014263900665906767052217764640845899202001073392317886459849252096044149459999020124903381077532463289847726957180996672356072538599391651956925416831225283543671909849232272709935288361910159772825155828277157172512550382572052660055704293102546601080725358225602878356201196953970825708724900122151316391654826747620797292933282261723279841204744543665707520262809951804525266597865096608950234930911077363240678162848652441892898441258422875333678643347925125775316953422911858671585938906331989689573351789352414523990352241492813726848541497192594726442815806680895831451357960879194441808687608247199270150582412641792275829720459832927513159591561009481579307447557959015143944909798854443530602996255401854688251167179717580230585064981215481805362890640452778828608785637827546712978387807073081190404597623479523216187659241602192472146763013177226404835488277281589612328467498553151884592393233166921984572638062696329026447861235393460370777998168025409977974609667185222504409608575874821289343422051516679244958460275755098377281506177293402843909487173205109058362869057938761810925334848389771363230601099921442860085306238236332467893882264242459670833453669171202315044177925321073176532198172996386149310473287287295327444772083671484416827915289223353640943913189049028072211683374353831444837735946721862509512501133515053541488590083272808542735715625494745255051254390379401866244575173761701694038638525459885730231300112445580891024708980221963597641440232294466909568876507380348555462895021145689488217401915104711200017597985601882549485187740803698716086840987231193750805744515174213744671976602306567360250680724023160746279417044985356881555713506103314394029642408380435801303092188712076014323868019118237201379803293175278777256758002344781173816197691605922427368189751582899814528727532599412890102282691964933046535856285812307871075001725245167086328661866649933745327461697052657193588515473629664981438718289332658194657362645412946897594695847965952035110346454714077070945523894449781123672319329852862763163464153793415869715877337273855271489122405139660570508909886993136753880843927555523794691733547229663629469288367780542354222414286824055848253342789748923439752834947540124524925812172571714680788244379719944270286912823672986271957399427602776783553466589666292832075267616408769)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [158196225131189522592325407151651790861,2357321965279532142342386819279,19311062638084658015106241099112680,19311181539570665179831782747742507,19311181539566385462810436901839270,118392248992760778754140182697961723414664555078074,158197199172153217746625170382952669659,86969651579713586583987454856787937519955855352298,141776275233643938148514866055478816762512191791610,2357307450938068598754524897789,638503580410295431526063594515198787305375801830701910306047795711]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 8192 (Replay.Compact.unpack 512 8192 1450521070095943012620982104199349203021086219474505689881929598420162599257717007296256284030508436947475577743209592452886320705170282946772220051979752362185155262299702711264911006559799122427971547330382283553265113337909072799875547640124374122002476409674924587458174410701720631391613763702778056906051778374082213447422594037932581605187305334623935749872335958397381951131558095250243544300492751951409590866733555944630420936865163475127670526306357962362686628855240305064295796780702270911321916737918197846916948026081665746996140336313209450027385044489967329899452505307017008322818642324188168757247592413707882657692144880719609757565638203671645421967265541539343755520218345495012011265981921515306615404774706940639745655274182299155958695947728660131462769842571692920217428576233820588015852097197275718587212650241512745426265318272401715670318888308868270466348787422108729326281179233371520497229066789248158852976043954257012169161507025393014481573005679516978598951407258141881697146192172152912421957622039227180013711844118063014920654180624111345155589182022680771753141269768844134889122700824304606153514249993329029267933182322766983332013779033606359739749596853108339773854243369801010929580465091407812810548791650574609929766987551303569984581950423093484551946042091784445546801947978681268538113326321520572464189671185871297468824480916757669820259078822537920723342497199982415612212769046051779462542654997049251410328151317318594328673146823292972198946134457556982321383398171637627451065374734656067395101726773510769422366920987577480522484888749459025616344858190195079643299871541290995410745224271628170375029376690452339866362861974576317152962549042611412531081270456039750765142601283631487210315188549974403446953922008638820592902368976443614800505595169721596029992108737193596883664158609146443229739845508818364608371479942780870838616577751336361664226943541398644941735667455632787370356402203222292047531548966762801076298694403627788644399694799057725045978185119849464719447883316669943347958270883821871304003471140769370562283499755425318327417326068869873558701892104378956361110450462580086778404320985170632287780353579017140799927908646949932057351811159985258789044496430489741701179748055163837491107859233221179997432644738248488231532436629362563415803687290711891111369922634458057612888222387390349774583903723781376446601918893197162043528521409960427423030068475524316010622342433753608242568620454389157509600693679638226011235281339773732395551019380684878012705501785510588549565218221474050399470531462253063463856006741579176661921875181491075207471048079623912640032665424702617172555193787498170839643828871723302872388681638834655520116329081858196574164499679930370752732590099627276682861903684)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [802252603966489705671540038388102682578871391682372206,287759028964733860832420599,808238914717865387703651083704100484429001934208443225,158196225557091672319680201169362527068,2357307454479915597648720372632,2357307455217785360597102437278,2357307454627489550255310349217,2357307454627489550272492282788,2357307450938068614130774123436,1437510914099175259178160109667952286180269,2357307454332341645059043959733,256560314249126848127278838391270351866,14763904649640686424421465808425375335736026111]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 8704 (Replay.Compact.unpack 512 8704 108272350849457005783568670805884804066396823259815837286671896685396961111329416519096526653880673587085301869636340954896320299327763856555238431375400165214951487312988093609268137303847405902655037063610334094897015092657400965072066229015719740191348464837702891434692162856566374395382335266933875093456651843151670255567531756013277082106712396547762423329241280597005878614528777049480552911673515245342936869954318610204474110341732177238415152945605030888595048372569384218302078655360504637669590466214536567809065910669913488251740400092826318702617888828835197660945379974917850115750377083450294423083375250362719376609814218820755245856260487774074942359853707448807645433524425657144110850615928578170395064038870843619718168299995665015844520704715696009539965385113968100413707473926599589016997453074725465220332396543329067052829691932885502383865960256979233700037449280844159784170903475040212002574555747100517079912635824337961991562450655874465858209666760552429208038934905884596532337872059457436325486603432591050229773753495594011462813732262376549836381964559522042465085479554924262338254140760917334351053277759112172401193989858644433946503632627776487487746161556968561337993248677718208423723249102534743247120583667166038048766092957509344020175285213573394564936543020627534690760041759467318712828464997607853451264146320788977203037112267841306943926448490962790574396529963919609643282124117093095002740537825885330079007448345709988388089737700491713175501146227636397876168605016424010155340820883222297970834696607316913332484250984906415505901820709935032799651189256286840526602320823526302773454532148387499332945273266244828115146338974689434474790037309271039745366135244717704212175923162826468793972795664591954033194524586988824691410054155742110057795271899889287407027103632955841231939015468558284488286383424240826397637602390814796376703823832596891282510285154460144505981080890651837783902782417515682154821581308238198382682845827172594369210348142497106529305758144511130112912103091942617319764040651518328335435833727705012711996854502535329060427263859411438358215529852352876591423773074164572288994579583735979333624305194818952331733615626854879634169671380590304252195920857579941063103064139990699385229933558618629383087219707850675668711717680057681798214577309624677295296338687605165559953314123477781108285271352319003439269216843131840848383845318828022404307936015294834705731625072688271348652668439909235991815810501696502342144892027866792347130384355678010362365973809766047291516272335854967750515920396089463321359197050062346905493685242349023319365913664893417660345127531375063855599365500903868551736983644203406243214302182397487932738400937227392355466017952598528426436578140245059316385628865301996)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4287917274156049662]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 255 s14 9216 (Replay.Compact.unpack 255 9216 14371798212286768829380820181492759166935279575467556052335517936430073059888171818338846797681824116482762568158191040563035092083396752171381282560133312686911742243944689272131243875899727762139190290617318784181234744806826191964996959249734170228821619335920194480936564298426001086126058552250233922772973511213484698048009203156428855187584151591231632006750102211523240412388558235411945525846794888110694150104665358195850087588456930480232292461803154533261308971522324941186598013354265639730450021375440231197489775082063852390579133422431084918033566834952937955444651748690857869201029929578428349298983981895162176614313784406734150824823438827946870247980928823335215078631025672598902838118839421204476063086622858246877532855664681100476303965372011973433281906552007420192226341276901062168980408930240167520501003347506966662162609036610348241275046756619753005829625858162346459803814053948929225450737458000227663467473832116907890548974118443942461122865723929220423811216568700651858280229241161994337543179206256335887574117034770640232884200921394898254274591668643940636654183766723287770934210504374896705218613252223960768736715357923290908976463422142310610717892562250692053036204636574840988759273727554907280038891533315752421082420952515813569746576746593205878515413959732484926263134659022497037898217627647732252738291523567686505865240)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert333556.Roots f) : Sat f 441725246167929657741163529195929496772297538359041064622812575836405760 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 9470
  rw [show get s15 9470 = 441725246167929657741163529195929496772297538359041064622812575836405760 by decide +kernel] at h
  exact h
end Packed333556
open Q7.Orbit333556
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed333556.last (assign z) (Cert333556.linkRoots (h.model cut))
  have bit0 : assign z 119 = false := by
    have eq : assign z 119 = true ↔ Seen z 54 1 := cell (x:=54) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 111 = true := by
    have eq : assign z 111 = true ↔ Seen z 46 1 := cell (x:=46) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 85 = false := by
    have eq : assign z 85 = true ↔ Seen z 20 1 := cell (x:=20) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 87 = false := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have choices : ∀ i : Nat, (441725246167929657741163529195929496772297538359041064622812575836405760 : Nat).testBit i → i=170 ∨ i=174 ∨ i=223 ∨ i=238 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (441725246167929657741163529195929496772297538359041064622812575836405760 : Nat) < 2^k := lt_of_lt_of_le (show (441725246167929657741163529195929496772297538359041064622812575836405760 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (441725246167929657741163529195929496772297538359041064622812575836405760 : Nat).testBit i.val → i.val=170 ∨ i.val=174 ∨ i.val=223 ∨ i.val=238 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3] at ok
