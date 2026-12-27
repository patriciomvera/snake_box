import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
def a0 : List Nat := [17985341440,5100505089,9395472386,17985406979,17986324485,2555188035206958122131335022598,36243146759,37316888584,39464372233,43759339530,52349274123,37316954124,39464437773,43759405070,52349339663,39464568848,52349470737,43759798290,52349732883,52350257172,234555518615963271040206869,28589718407190,46181904451607,81366276540440,151735020718105,46182978193434,81367350282267,151736094459932,81369497765917,151738241943582,151742536910879,310099059050528,327691245094945,362875617183778,433244361361443,327692318836772,362876690925605,433245435103270,362878838409255,433247582586920,433251877554217,32987764983850,50579951028267,85764323117100,156133067294765,50581561641006,85765933729839,156134677907504,85768081213489,156136825391154,156141120358451,314497105627188,332089291671605,367273663760438,437642407938103,437644018550840,367277421856825,437646166034490,437650461001787,32988838856764,59377117923389,59377654794302,164930771060799,340886458566720,376070830655553,446439574833218,376074588751939,446443332929604,446447627896901,50583172646982,59379265669191,332092513290312,340888606312521,464033908623434,340889143183435,464035519236172,85771840227405,367281180870734,376077273892943,376077810763856,16913434705,16913303634,16913041491,16912517204,34630240341,16376170582,16375646295,34630174808,34629781593,3169281252226150223904815188058,51277367387,51277236316,51276974173,51276449886,68994173023,50740365408,50740103265,50739578978,68994107491,49666361444,49665837157,68993976422,47518353511,68993714280,68993189993,309513052259448694554757226,156149175388267,164945268410476,164945805281389,437658516031598,446454609053807,464046795098224,446455145924721,464047331969138,499231704057971,464048405710964,21208926325,21208795254,21206960247,20671924344,20670089337,26040633466,30335600763,19596347516,26038798461,3327718239459403756234183542910,55572859007,55572727936,55570892929,55035857026,60404697219,64699664516,55034022021,60404566150,64699533447,53960280200,64700319881,60402731146,64697698443,290175256984305836835211404,213330760206477,213330223204494,565209381898383,494839562012816,248518890784913,530028768430226,530028768299155,565213677455508,530028231428245,31947655318,31410194583,31408621721,31945492635,66311587996,67385329821,65774127262,65773602975,65772554400,67385395361,66310473890,66309425315,67384740004,67384215717,67383167142,60940716199,302267762492004626020763817,274910391470250,266113224181931,266113223657644,266113222609069,274909317204142,274909316679855,274909315631280,257312834619569,257308539652274,556419732113587,547622564825268,547622563252405,556418657847478,556418657323191,556418656274616,538822176311481,538822175262906,538817880295611,279308438046908,266113761118397,266113759545534,279307900651711,279307899078848,261711419115713,261711418067138,560817778690243,547623101761732,547623101237445,547623100188870,560817241295047,560817240770760,560817239722185,543220759759050,543220758710475,543216463743180,279309511919821,274910928013518,274910926440655,279308974524624,279308972951761,270508586010834,270508584962259,560818852563156,556420268656853,556420268132566,556420267083991,560818315167960,560818314643673,560818313595098,552017926654171,552017925605596,552013630638301,283708095367390,283708095236319,283707558365408,565217436010721,565217435879650,565217435617507,565217435093220,565216899008741,565216898222310,565215825004775,459410703171545494076164331,459410703171545494345058542,36159618064783734802672,1921484855492486644512571132145,30831748607244380878374322094868725,27599157735718176917753,212697332059394925716071893277352003853,379629716617174097436412182,393659256113436,398961164933269543423674654,34536232491313149577504,279289906697023172663281954,3369077396248791353,27599482030075720599866,139590178387663195232415501890818142293801387919701,309521316328562379959077211,33945666458381073975646,110876395871,204710523527916563978587924063203756420,276871759909884336914172300,276871169596059578356861328,1287144137193678900698663489353275264285992865729120718,291386396016846357744880086,7552898375643756857983716621613984038326215891847681968605,707617985816522148361360651798404855350564939984621414702065682943]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 2048 (Replay.Compact.unpack 512 2048 76788797188700612052650041684752710663025322426684472783520109190873261484182794769764771312686534386327239298347732336258577702496000031369073411739123440843116493656876506091530630800008191116447616147225176583621782466277411048049658861356310462954614719334170899017617685020600136626268654008531177655826537815005589693694293076860530914808064975042651045421030266475867855765518595508132790061344212692985575099026261033088261696391665702176650722236343968988757947694271974263102862306952799569508556329271644963704562672579594181319497052021567385842284859976900492511630500565606113622568216730534380742723234112366394521401012009666140491767715889191035358878603936522041133614993542638559647664297135748695682800788234275791154210057405728402013856496516974094970523265910274782323298864742939099740627766361300149524164192538304325897322384550810773326082440043175284223350368582987413207472558540179784286755990089029710510283824540347936801607445113246677286671596339589315555246060028047195214639988136697677482215859843320172642182491080208470698572990778959706616062791502573334986573993797661658453433442627111872070123102897333785229573261931765449016662586812627989538408848198464528708256680310515019665146684406287267393182624233503822309690661290110915734665174001786494490923594384186684921342380281116389234798191390150847366148306299211385013421746417842919748351012144834403885575036055804892987335151657479126028796122264615366708096971542086136066872855732894249575007998605303154017956458859324780604891854423177041325327195599183154255614587819012192418210717416598457900997505721852438784766903131192200173461374630718392877914768795812076807939330531706861028683659991414391999561939903652371428499443654014618428539948636110371373985196539271317082621882169597043264206763042857560257273728329775519388665249704155883786932826458971124380045843430455066033724034333523231619676734428428852855618332768880641287487800253744672682193977707323535547456797212472015477303164104858338187136443213637507991610026307161317232996466970966596785246360144142691833329273453504778077723095658589664192665653835628507519610023780484667805922604676087616859852487798651748126830335451347419604228249909567120436628615226329360430344843882005301835365443005646985323463723386861195679258098511794962688708834864281649064915200301514976395987165785220135473989952012773505637075433152942864723278402409250173014781881708659929854941131258227158882417694080374753598534739391598666773437337269348981888662199923524118431564211994028407338895799919329618788471386566771598634658468261876768464830342410168683031166329236860860394575295404897229589764906016745972333103269674651597376722912254176421866249796627031054228102272784137270038431770514395904490066755072141822165934252701274961990381367590575231724080780620695682289939515325263844637338248222962912995416669146749731272141820551907359301764946167550119850431095867862633281656927426824805205835632434186010270024141358943237594854045667082649291311996758854574893016111886881345964984049769670451525969367355388871383568133879302150721984586990221447861442314945314749024952206765047606538727458829907879643515410383425710302210560658779923007942476248753402093294975070409924546913844684723279428947966342722220510770761954614984124453653553165749273186256973507109713321348381277689597249078645114311804722293431031453299284360279042467532377879651599181015092033490063069836393852177500294430578885648877864975840026912211499400476748971444023755627245387946395814805667719514111743455750505121776713905194383574621596368461692372943010411888689981430222648631894354450073405653050447129313332217257151294109492340985682232155394987292150817190539231469773420324942481799048817774533175555236093522131707334928750720657129474)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [372366272082772259572419080,2624527186287626206351070530163,157122086978086220237196786912566313069268532759275,45454596981626393365229,2846334344300563190,261155133526670053709974289,3723878398533872699523302984467,37783526090991440661334,301054554145080655097793369,3070215825937757376390993578849,4258802694979060403955471518717,33797750194831491501054,20771099043283620086169228448533503]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 2560 (Replay.Compact.unpack 512 2560 1676584683118091641246602624713033734688337621524342433909891910280123620420224702852242472875653309368464167126495395136687739526446007234318216257305905281490223089116087618555009118776270103172798802437404353894922953324597971114438393833768679186268958851871601368438093107914232095635243100057224634170368802467414510287317038457983146233707605018200066912293303899094887038025001542699425270265219125696948431841251504301879907109665626923163388472678503269519241448826591161629144626060144624901102522114513294099511022812465547108702604147566031968610658021143804577153209454352165412933144877352835213302127311241739179302918075059247916363928912465742054835946743694060489549706937907904357641174609349148533516875548878099664429602107934561699907239407164716260813630108985413938988868040060406568421244595381184447980426436362927275050258396257652172387803356497849908079584621471577214753634028523377090096112026978873727375386570669180245692660754403637014231084258683848312906984653642996349939525687894645386036578864455019119600432949264063564383432105806024205881747648975487685771330084957672218410058778611307547083342558878846952836597608029038817807074423572787175264184911117236579991030414703121545938022440916943028189448398398994033427473980679109095717864208874371941668892266137698520798724818550766385286383367480180269134322237082308165238962891393176606253184246696932146029134938796539231570145872722913125387264463348536014115502767061915242928739085783479673518873804532624493832609813459762416409660375563090537521467905882460425525236916209904406525906547381798695603503269366965501354049940277393581136075195802332605492454062724147790076800963424873369967589840059225677891559903421372305882574395302056248521542403324764318568222930958961232640123575549790619253857297016375463190802893020790237237309698392379594826496341532696893840461217737927559217609342609427180514850698982926673110703423295079968062460850371610784456143492786744803534543787470154056694387274796237530746757051769267955414991333585641589438023840203570764289383058330739898863990001309135652382804891854286463931913021954934164291266893065243428278698920997139794125186142419729735462969524660100579551434441330854913233766261018757784142116057642676084758941916735505085415636613057148260616626284931313766161572920145666667768945991868203128082401589499590658882706595581862586842823686632294834109766369791443881922248834922385191633491030087878263177055190179956296471208309775986481522808587554456597726270028906635033809874869044058000107111643241312553872720839001791556268828418447948019000012584486046550757893785261776190249230483638414060807709715917260260265047333173362147501044819022436181202616754286039286962945188372444476817685163691278146780449861649977443981)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309522350427382521452694538,162845115156577386949873254797378096200,2426581311316785454143442816155,1393958755653315733802244317108141181668521,37387422305484,37387422174413,37386885303502,318896762948815,318896225946832,354081671908561,354081671777490,72576089885907,72575552883924,354085430529237,354085430398166,354084893527255,354084893265112,107764220464345,389274098109658,389274097978587,389274097192156,530012123401437,389273561107678,389272486579423,120960507808992,129756600831201,129757137702114,402469848452323,411265941474532,411266478345445,402469311057126,411265404079335,411265403555048,125359091256553,125359090863338,125358553992427,125355332242668,266097116089581,406868431899886,406868431506671,406868430982384,547606457191665,406867894635762,406867894111475,547606457126132,406864672886005,547606456732918,547606456208631,134156258020600,134156257758457,134156257234170,274894283443451,134154647145724,274894283246845,134152499137790,274894282984703,415665598663936,415665598401793,415665597877506,556403624086787,415663987789060,415663987264773,556403623890182,415661839781127,556403623628040,556403623103753,138554304597258,138554303810827,279292866825484,279292866694413,420063645240590,420063644978447,420063644454160,420062571236625,560802207337746,420060423228691,560802207075604,160547758837013,195732667862294,230917039951127,160547756870936,195732667796761,230917039885594,160547220000027,230921334983964,195732665830685,230917037919518,442057099480351,477242008505632,512426380594465,442057097514274,477242008440099,512426380528932,442056560643365,512430675627302,477242006474023,512426378562856,169344925601065,239714206846250,169344923766059,239714206649644,169343313153325,239718501879086,239714204814639,450854266244400,486039175400753,521223547489586,450854264409395,486039175204148,521223547292981,450852653796662,521227842522423,486039173369144,521223545457977,173742972177722,208928418139451,173742970342716,173741896600893,208928416173374,455252312821055,525622130871616,525622130740545,455251237244226,525622128905539,472847183613252,481643276635461,481643813506374,235322603572551,235323140443464,508035851193673,516831944215882,27894738008425143635278,25385530401691149667664,19180023937136260684218736650794801344638389706,308312834348003921971908043,2931588307957787853947193658829,102316489349062919546074173925865443800241772203479,3296966988606115290,36602538102929017277916,10544332665665629530336200453703593945209246315780945153535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 3072 (Replay.Compact.unpack 512 3072 244691294216977045353585327183659061299553256643865875793754130841151273266524796024192619763194482242492661799004891144711569901983134630726345169560548119311978746290631443679674564862928339557692313774695935852174014829379498566675120260636278601088373477192233414253444834932401130235249464354500393323591072625964546279004400783956097551663271907603329158979272627151049172997549789974032334755758859010488741856745532426412065935256800167091954769003939390436050507489413099279915194676628252881841624544561918716158399975242701434502461000810330309026496050890851569123020316779005182176381276324408027546121694065849127999004883823055097223435571980765138034142313411228009787205497819493892376522870430724777810913491217208274232033931217822980730173879488107253818823287173890564601751923672920409079731478554337116233059871671631663464532392911904554668565123578890137818759564189399817202520129498596171154275597138240586678610190119471567212877920345074753695757185842376564492820394276616264909157416336944589293074608234275204398740068612248724107385952110561562940251796775269085588535145563441255853017034980672064590718294134770184132210759006368090851841057582740488151404518403027082521591407651155886654025876862885800163058686428685360842443175079501257003424347060769542086629808109355413920634092304398539206827742442994472517982619252561559113950532120091532754028266334570207879687240710409376268784332474711567705836990601285840927141599643731054963687472462191241432200527629004004217751680427101157882874032838920331052581010461019107288801555057917785767091460041802626070020263085566658153830327667031117387692603548601354917032678313409242160388574618050646933242903058069240232205060442651756400527484896512454428822737052156226062271803040159938951746188874388524256246072515932527875222184848064542879843943947398063353335430171590860243706029541278878480123847293366755752283327097964028039437150801491415255679479144360414345884153731048548459400361511640645585941319461777802154617763772628902772332822715392819584899231795073650231260920213866215297877766239620145404217723756737442543087693896450394962061050137734593146085898556940340973941784089681406244230351766933789291996478574153517057192762556632715652248885323270365903941084425260466584655511751887243846943630263848398715288477539926242065673417717728190550830717647585053055113677324289635345583932722138039354642737441036646825688987071705819501167902908788096884979325310500223638021427656236736912501383171323414783979233797675478069467639185389694689222286126523861178368488971362085316726399118496195946639632371099209004089833623221909840765655336907758084328001700158869847563077423736564731525657667847868400845171064017153643268440629335785862535865517041502235954042470460017793869878543200901504604927431004726728230255385047165314223163892338894814649597826832864724909784390188592290877317183838433921599492881355863571856158794828193270135842859723210143013350881709439967976893348901073620487356838572522332315532619632801340744153217420491577926038050739338822523623830859938315861761305164557294116276975538315038039858363029781073862544570935392258714314780463464465685640981188247937013655411656001538771347123298603324799518978820985630797667964958528487252123149055601877373117491264991442733859876323866076459976116137868528984)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [208708187609737662896901227654887837368,25152555061454353981302744422223550,36749823440260585721538,374782205314674245554704118,2931743062566158852934279139081,163513786666432854364786926614408826695,34888111728043347253024249896800197,389021740227119680593568336023596358821652520130091294989824905627324371701759]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 3584 (Replay.Compact.unpack 512 3584 4951769803841210431094861430089606468968811443379099634779487601263028138501802529065457279231061716521561631257566289858451571398640471966988444920214930029908381394577889532593510329377933467925909543026666248305660210423813599234375400709895846141306868642407515887522610011712604936943925428749195697997253672098311071438565240143568736336903721359400991684490421748254416682569840275745703621502721719734965976839190348448912257088276365790124072337513434504024384274268574553684584936396265495097827457369295451114888110011157434270675783279577763683144664168649352510879638922178282239186452169398097483928533919587560394639607793360840807314723327186588149457707664792009042769601449406710340971948230264443849776640309633437683212147691759013558374203145711507769832557841918766808081018806886042363137759653658056048087280389352676550512445418228324585889213513499182442359507256181268803082905559220387585661169954288370034892977996609214686814759540390303802668538669742528623762598933586373627582388966798494811437404697432153498521946530895435604648837540230812075661084652327486605797371019614860595253062855520598651591926364057439784025944823179210124225227775431307372031525999058071868163945960093517165130024564582117383657488577672064303604127516600726878594197209280745615156437186617108756852756469480217017020657008638138078012396152051476064259223586649223593961919366225248594515025888465124625871504989754823435569586202914204199224807342927974054926782395003909439694167246836034766532980053634526861145645955950854405655281524249824382162832328521217166708036367301954869142109869638074340407816943690286598529590847413929120767794628734888382808282305646428124597287199024991425287827513711510528818624042359211133797033103644143498136095839504813577484453114792421674844647714072826807386325368991431695406664567540485404413194529926138016120455904252723670008480113981074637355028803712459449330660073453725368222800073101460416714191594144942358330990306365907668211903219573912714418710701304852188096456302591034392078518631721878751334597046095872691257973520246814665603073019345490570183896466904515041728113033820143194069019067095662497118778465080740040081068939539457076803775880471183203027470319494938726611302117331806288556432331096478424829178749467227763122669909524785341936751163964005849776124891677718896888457189909124924499467983083155159701562328219037558557740069813385773156013578575803866625727760942020561591281663953446699140427215621453528794588863491869105316051672890170604276319496129531331392412871408725238971773313796198969080613183069904277370394680589092165392528133733794844451394024207331239020727939904532627120750595505166932685478999351789231334103471944086885392266965584958332606522040510749738864)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4258802701177166412721880862735,297423351269384841254342695,34888111737721689966105502873325653,153544251208874796705191500573104705719,2476175090564401294441648296122,34888111728044823172942651448398098,2971207225803642205595889701146,109798986142,285804303870570327704382313014070907302,34888111728044232769037074991190441,455802078425892603892994478,34888200880284850890016958182625790,2149305718158451564805531767295]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 4096 (Replay.Compact.unpack 512 4096 2725274569108497987453602806061479269495613709765893999073695890734113204206103328487130747394013813646331560049096306191065268999223880386334546893203736494172576647750862093188882092094228545148840808530633730872378841912366030069030237989916084565391567240151031928073531774880503786273780210396391843962624157128717712816350074199738973385482622452335607860454478672231418897381192471084608493144761167470037928257665336352270228468047448550435758945963498868739466728501442748952415590765865014251739274932305897947182378796966202066183161508238016231795049692634642995793695659717311728287659345572822499326225455633261317188690513361357772866159604586703982917234911944620538231168367454046312412191831540130162937830280398248024812962919973209754330182909573992994635084615093938036686481034007088213719802552299416251643857287070723707943830151804997679095057740414907258832889543705315057492555495721333037870835697550047432189122988806175039780643340640192167785725024498257567922416230072361272812300098550737852694106986387643581189840284440518498691060454597134805737007698262937932656833448203886543086633316401079585715038578285238380771183078290462282894178057180851944740163141000500003127067449893135837291936223268079791526773328715315857772362805691972414956521903195139914805786790287627896155122446341015133558498763708992262112272706306909210501040718625592801183510807561403588071882977284556815356719682651906384539943121531809550046244279633725762597343540094740286057838709293178958363613818138426085373237000444137201408097285608470758023794007286418969575808848770900667463835421667892455746276486768771660915534002043288264958664553319462173096576420089234379727437840587544556477204985398383732347107200310728185364404334538112985721986859960065689886460885555270092562338113645796316263248679417848551975117260967646521699880558319443388773831025499139854897453820097195668270252251774992983863961829273599461095748007222052625106706453203074969458462457933531307984349492582014915765088375689675873500538419629689289455355922475069237965667060589753306155103758951797082039744794121327410709662130773404729941724003365107520100035622682261348998503026026031277308701514840920455809683721842251001453041357678832335154880613952222112886491589288097862725939208225425479321336648337265211632020538887068917211036056515791693411006911076482287021801146821547360633360730658606033800303070139230299492559734465813943493150257267179612952349515508170135259035655176294471275869589593081254413704394957053017063922646228373614105240404576563075538024063099766123399682708879919430056681399274156828792868252947453158145324771946217147097961901224755617614865632898180234239462209167880298118908074590984805291670044966135269574239073164)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11107110622449009808928545549643620243297505800,521223543853607,199404727632458929047012399225511219803,301058835699517910743716483,301056324510067788845585082,154209190695949329343247914737654338384,519873376608540821864879058,3783373272568611171144740836312,24795162524941239325658,766337663444605289212145069955663648246927663826146273,301058836672403184004666338,139584513475723678347347454991035781877920314627048,51628328754544825668677365354344585727364109896052789599867903]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 4608 (Replay.Compact.unpack 512 4608 2568922973950793881672482967130948226020083945184946180707071067653180908256434293565836895576705714924088666407893735383514144696360756997927001401215084757955274064686478445157002785817736782014598350380966701445536706233292582971343970000419308720362227586958427887668785156812157719931527501529995782070482595577036690509148993309992245159946887222408692294531619328026183702168698107884736566323316097129093646234144417374679566273846933442191893606719089042010550590720850435814280642168643450525360690189487675486152511631982686875718842804517112378403618642777006081412212066967407954818820221021532120766118181942657536321971996419779146201926957096256931606782287362039809754629229193971353837474414948372085949177331801526354749725004697770992773990201176808174096903233675693250630778724083610995593303449020893957240619085469020831195684712121925766785892417654624174954318123696281667484489532112510312663198099847614044310925165859901631216047737004843271486409260513289051532893276116735150573287096760644127948377249400364591299805908831640890946156379960226508803030115022539533678687904469990835098519385364500901285728910137572609033403343790333557661248764647695602167808394347755116009506805173414092790718571932649023556751553925482153542655508649531481666338754463325881219398929749866891882923463327920314950940013932708834833379381068029842080932366823576249667225655067654593496685726540677213577542141776656651327804397101888494492874255372260507616792223115445327043867862118237657326979984354143694438315714314022347696382178494274210326195055025134123035627587532200768656192777920120714563963814294009940847590413287886651502801258595290078701975836105831122932830566013706097693865734714696359950573644644082807960379138129372078051006792308443496167372081701605705376680391349056647427020190092519247707096473251601759265397612628708634986645857340860241860837862676710463276188995737274058161781737116559456624380165976030697331405043078727377484623831865124643436547227972804253999293191415939612956538618828550494083883403124788236370717255149801120380023866923683857241001388483023689564180374366854553229347377874527255593529539049805429474782589699983481746731857432781748356606420349020939169049795037300113054325397127470177514681616137340362337074353920906690988296237265672565908082183181886502275673834502035420429159712533687582796763941816348965423464089173955662906695412986969154983777733734383981337728300247546234671605728795130501694675687765420896840555513012758048548318166629584097178445259114643913082755202716993554864150741825031337487190780470530558468797371281443424466431328323476506667404231146083941683522316049759443480869689620459886449227850790911324433240730965046647094935607497073787418693008802318748071519854812)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3050588914961165962162239312932,268409573888082164520522789,18012661590353257199775986735354918,287138724341509791109869228531174216747,2505848168460351637285292020809,31731822944967078155341,696979375392456717300597975355441349137499,299848877438678312068355366,37340479921227044328746,295005647204108173386585387,2535607094700252572726128907569,1301387330180528324204459330551206110336329,554188492739932,2367209764835379373700080244087,2426651443034803605871177012615,2367209762474123837176708109731,1339510256958971701755675988073990986110423,20690543868289624334285262646711807]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 5120 (Replay.Compact.unpack 512 5120 5181300761265063528970440474078146181751142471382448592196733552963836125908203528835035850964237530454031943314855730257430444963091975722133903642527805048740315864664665794930811635126596814174096736389504102511491902901589124750570272875743049394416497024121106053879823465103307170060240531773200232653321096315148513398163962607849374036785585880987377273791372199340330699365120504010007501342126513503606211051690205964905267287185139096869562599410332140149858566839622879234846418139342177855821813193713782064171370325431076978582808378158229737808958314487129981720375018711308111406216591852507798152497909073918101615085424841713518121367064724899643408940006614440161017855786570790400462071138267891962574628267810991132287071443999432286785274962529516543986084256103075913825656102323540628245302728468540740748337786350022850356840750571933007866735512627369318236758329673303043837810768500590412985013807231790658534967352236352897077362614936866744320623312343531679716164310559540443935148768022040177280091039078282906411545506127690080917556235997355556796381330921148489331044764301390095389676569988038758833256421793136974810375395912157807721234996463215757276369919110235597876226559126112225593037799279207310071598226083766593140647871259382270868308477619820500292940435378328552113695934067878778566086999822499722706020405875480978366846725503689393237696324720950240589230503848035813942135802776219674014152726304285582615298249031532579473522140730255607736507573336174407828336275021561426035371538057134360813136034838124037552467560611933192251432277817247862138558812865402032237395119653975220059577660439937107045617862421862609995657935579730098110596300098286526702546514403338764948327600078820318685344971216160509888926951426690823683265238745730762779391567147203323142393038269871912923336216258900325706796261776834077749030956272162642462311445147561935781312957821616453667067739096593113291206028913926315347317726761487387064551270443678283081653823798448509020703377537499289676261378548652020840152033143629503287990543137407358564764734599473823377834695054231041253456491566653461778693731952141467602190154850357913897171045226567820249446529154483066524295464593687829768113321793105815706136094895305805879002508892866588474112528798053011765037132872191443286116250306825895029911418464432113623752183338105088360236948454020787152194604672611165383606937067421539767198544532253059507177034101474860822694583765994976806811961588389016884017993426794805323615577034060062019058245573158187277738165931652987365462278423401717669052160943266073135005690980406736900327605841202713086216632140567106915191917059604423549365567509318284189199907523747209901581804594355305898338241984677819167252503618834513356935871157912017403938475232456565587075763623094263204)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [34536232497912905831937,2525686646177634027863106950662,282918750533512076003186234,33650104160455031428809,20771623989102659600770055686887349,19960258259756750910964488257968065,19960258259755717820992471048558589,19960258221071419975338743471380479]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 5632 (Replay.Compact.unpack 512 5632 150613595014880992166442847407863904949598506377158608239529730759747003418070948159078303881733382200641637148044043102333453506559325631797148156677025324781384614675229683629419428128516613535177033470990251076927959569644137952921286982802221473445989152755791223234470489945784590853655489446755520909821391049719177505347064001978155954476995647130721900025620454900944919527872351830026026234193292176458832390531989791557408895234849816116975191448810128701719032282600979309800958942889169669673816308706774425840497842690157535194601419446096677330898433079531822123722990526273065304550942224529103289292408320579015874362794317332564865303491909846224029407246025667045549501648528180568212611934972595024052134814177484796956166610690477454334572864168600344307717252322004789523526370273754217555706575784260411770155473895626802810800156310753136151443139708434605275341779335127085137791521255619026735637471038773065700636709845697836773090807800426090173092003947978586635380025306691552595993216080263149228128834532901181775411753935483301602379694979006756743886110525707376179902011763004997093137406850329552097353247788170018042744601118640244387132233335388058841678332256449796235266292150046857150741813143894215372041409873227500987127949643616488309276232954489357196263207729800183450350184992447605073133910301292061378325393697301796317728142429042964621106049517779003869481558612259546610439601541016694571870754438195948046275867474659087332936106123349542385104739118748313229539297459049865204539470272328420381920828682214214742357498172140156982758565777757117169369018471040040226946521735745305926703527490845346162813138583359385793356263439178887870618358249847669419024809034465439467280095766562420597143512580248700205568924655546185942408323936031223008159488734298038290307618519731616605111812049520644658749249170523810059629222296914514775120713369574782972138739506317179689895917219960435233182521838057483428380734631396359761606970924717410500111410988299499513959654415130945220070163944548981335913332162291566329418570485914742187760927009392300323574156114362841006012579078747478257471151612329313832234815926374225344219212387093428382515417699737454827428389634344031981216779323066079478003091342053352098404924771174664258109029362709481707315919182578934264060302190612909722304717029558005383112785005943690096710973281131566524470067366737796533205976822656370546090962994187774178159485745871343745754707053060204514245223177502650577777230250809437477454208978901794580369633436439038274286949383665630479718697287478340691576835859568958813655353411138732611178499109613311894125728403603471782500894841662669969896983181426115319480148824710975797251217929729581957007621969144712853796288238590714)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [35274174250276741224724,35274174250276745386261,37192851901282920569121,1881862310574007529369762240803,3405060008143427879,286545527415750042132257105,2367209762474124026312571853184,87335294592552817441627530356750205803760005323159,2702227953391475097,392049154462304290171592381129256880707997,45861611317434095414129738227785013667,19392182374188024311782964720015793,86237250211882195954390780135170805130973971356118,1301397302635791191223427815430086279535098,1852173512509772743219036133887]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 6144 (Replay.Compact.unpack 512 6144 100007813062644902029156395752904408266781642055449576489964808601404671957861616272662094423323243364314465665051418973697676361158639741564240478310333035328042766505177094016088708564208487709588212492066651192006895932571648273872806327773078142785727796722219963660203106109032219282231657101364641786076584722214662151486418367343786576072510789489626272488057056504984526459569373749532741320018872131922419797352385247062479147931042636397958454168096387467869165436178406477247107729736113284308311087157992545521450729365886757169026905280254815016159505593395964600423087288999241292985312989790128507970937732210056701057287376084804393008662025269016180148231534236339990101931369979184583737680122133178156487889559440331737966666509711645447577746020543474037914793103155454560192402065697783841857379795446557831033851161480491543370246278471565436409198544257947397637564622483450332847281443497997840597927378456867637230665804058795228166032550365841049300259936517609042157707234671694190810714793509826161202919310947830460106037007802341925014371242885613458249928242820764520297083949339733774821010789912121110388195643848139408314183319891737498018446319311585090799293977905671386275630675107176107283019295800716049474339682602351586590698435029019805857977071863368539363545127780263651913875510965513081792736565511768937087986952514327097489466660361570837958772556973438268369311425081820351647232308352707795208606544725282370309328485162759900137332268648087709505331622641139602102072270664195963217148355022032797593066165063117841155188655537715699729477201472568464989376529404676513799370118502673884721276084472136085550551566581287406974892600576261351525238068792717242344058470964900228430507018947013696312836213772520332226608774260953907086878406895410970489115302423130875721612402691389183742126855817680632493888942409828913470283420972484296626661512257589661615913721291652246431723368190535871946882811845370154414561808702283245375157490057762607260575531655020080270844592421413907641075009195205133332312594390645520323684190142578546814261097497325911164769110801019036847805714591419492832613304279801026367995789939482033041927983392308594565004781802247301291737049207412633357001808455983814449720806726203479641171011879834029530684420606306410118276621981326202566734848344449596657311307657910831347081438967540224970537657221230628614164194849848081702215787579596187247319095960252701973594585150812918686983999316365140770341993704021122238799971738781737995367599508663703112232684622518422700073057457531936683974309039331543842241658972782461379109344924734939945342546454575557246475894000615367984494979780505942156042504488236252720376187620798219382866668175128961586308465402400104734347135985787680895930200629656)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1301396638021684357624034910546629348465230,715445250574695458190130855254846601526358917727263358,288966035458267088757299840,120947913956924366239364898266107685824131173063315,715450733302127342279355244097718957208382457847618276,1437511578632053417950287260679150806112999,26775128095257494165188294511762180,715450733302127342279355323325881767863711090633481024,295005647258153567938288449,141776319786101769329869172018873718081848319548232,282919045699440450763823945,282918750425291513653599052,715450733302192678487727336177894015022647314726656924,256547169781843630561717313732549614543,973821075773690868235389992617110927673879392757591259426959216400374341812021925397569608686,1771370217781970256028926073881140705769003725070684260067837368052320619641052159]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 6656 (Replay.Compact.unpack 512 6656 3762327680341244667785899873425291169125139209809573988118361468003150305602601479692113689597442891657546408316977995321186609101296960494540608591771252569296116838983257102816411248930714327275491337742998995328905698865360999399993054214213785109164042088301582845063275833574902602338475407034246819588347892247556384725825735593832401378040312500823883180336069540720757599611929986937541280820857320027398106407898478214883090645649868498487466492211775009852021548299205420895954654506544720391540560297994254050976114113214751941209150206837859812474251515360815812177860473195897371210819505835637139852238489635060858070883601427599544320808707056223703306174439062962762699203374100278524448916702381928596677282589093843528876784554091657695273567639258226625615585068233258183699165542787320940922863397374265055066425269463906176604920245614670597522988507735122829658682813502058087480913114960027096084799177812039065843810293493731460071089943827799604036068605499627834208339840737598405155399119588428523243111234440399507104265849494010328404986785695668346806555557963459853362884752926261074059400480840714307022006502914042957117335265795771920037754670254186975398414910111164363206691808223681648674299452773827798907712846473910641153779509332732866960228834884812550798401718023834159952717665385491580863826370633752396622733014331361619663494025736437209068270357649933169839493941383679954384350282908893416661768883411744214238455240419333800598400007239164919155598827889154586572375366282760740269181282349155370383194319740824983433211036813226573869070768890243209635703738823735091683202086684489569178697982079931340497210417599433212451066522608490210610623725515635238984960583426518598425417420074941010015127880285430682574617029134854384984863110926314179492038330239914867805099694667853715605672167315110760982534315074981365312286624274212348296556629377045340930259176003942691763072388066907401194010085996099849660295972118352562805086410304529421226937854098219509397341765814400969313792653742659258114554116764810392756107192995795637811302122907001040874970767364900435483602336631431834110971370653812522733000184509696148728372326395823143378662579433677783073449617978490950978808553775281392696744819394136544106325897583512132699337647621906725688034478858813065167269727912418789891813755481194905898234719893406124741509522675331153394975907017023813569739095117807117561721962783111032039009860300845469814405238240875754235875954536254680688635555287549772617958217054126396301177422304236751016511038083705145618063793479428189970543431914349876146878079736592519375281965150289469968196201339952740038943707751080408506522245247896673418234483451333978718326390582332783846761801167248234152745023303082333039280623181959483759136404896935845913)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3208867533797529713606557572153,3208867530255628744059902893114,3222078973133089071410430490132033515144057097725297914664653640834115,241808926157854640993082450,10660965004186264606933770284378077777524563034,19392281466211271068061882170743905,34979242645429834620003,104432245865,2505848168459973328318717369451,10660965004186264517802085389705280939872099437,2258269834371358095707079842926,21906359317443357737345202329558192,20932100390462391452028047697517883,11776094862126804700978517609631247408012860745,715445250574695514024441408816375767162557613614603617,286549807799121646650006883,2674162058385910519246627216827,2367227903297466123411763600882,4305962475362524659,104968986100,19392182404415006905143570431450621,21907201047756577711413200765001215]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 7168 (Replay.Compact.unpack 512 7168 825920301837183289556041006054009096660407923402876357842437997695883631765676584533450793370336663194251852677706274299806012986473199582683813922101985623071336383660069806333467499615892366303098568988696415979426345708201927843656046502637308320410478379473697875239687838037530255432169462515194703486624864860325924870953380503717418338035353596581148788563270399257529221695708928108785587818878905487644527595290873585148257414075369046014533982270905153038872574748352110421049083060315369264167987780146954698713004100387449819367992823120675267516202660783467164655601372678426685993943655386830018835442644990729425627175850130616600635011263537683761614174652674760538199780626804116233978497730553950594347696350368704167462040941064228709193511120868132144657764170073587215996542520328440076695999142386249508276540341604304773692826534146664746236465534378014002863148495786404423303089478611519330723317713988960353608191257667314661205077865413370541974516900783363417812272295145535594544422554248966476937211984980674889191038293551595197578414087633868739545027452874641546403679498823410141117438354852293332899494656544779938739629371214258475424653322403043331995314112288277001820566440636347475569845150984084749151467435771471925737070634459452005629633482705967104247582200966280543903281280846356384323134955179535483839965309895037860346879104662545686607538238351335428955966961856270535422716432254475625137187384164390728691282240107601443739722565410772813838855926840202791551852303053111311655671640215405970485221130539516877951173381353488016097826359047006633841825839394586238137692536523593772355341843459247526672680650575991547424845106577967962669701529396685742769341311247506490849554380463609102122561614335617023318495573090817836624955060396059466588327187950024273932509880834564121425815028727242802591067444252892065566622413310443307218116606496123098162277580690986309194610549921238223404367481404194000005803011542015675702453503102838334822161077300968718443623870865274474428903822814675848688144163979714304813812376410882064935791541049398624665093589936687914957502103586348119374425640628843771711725814531809990944928855569484322915160128238430358312711282104376265342492093776003885613977909499850523678991106962360949277681977428831749140210495932208226954645984087508008890860362862259359077124167734874920069778395014226430404054111180788487886879550795183442166814610120677842501904361527036039350616775440054951450923928276400181921963863812354661541528543709617602397937047398679648630357107544198982489916428272396406357251770182544986555048865509825796183472741191910147904212199905140791372206064944089187703304477218742696316727325214091959778834497724707862578991572279916733757907052002481877092660291574432101381694504478194981466393913544779917824)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [34831632655246777523754,88862793313,2367224276520007279524239482726,2367209762474124006495592750956,2476146073245245059217360789409,2367209767048988662539320401909,3370358675984590989410341921342039179127160506755068608300770488819711]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 7680 (Replay.Compact.unpack 512 7680 22280303076577436645042470917387108987929540749251920701826299968629181852871488288490816213702349020475822901814411019374066079491621138283251517748908117097258857554180862683017561994907046176342409219353817076706834807750865456648162927688174183016669289364908032496137989539444116588093063300211773483086810730401889239217681383373760306012740731428000866817948208993407636737689400963251176659172678626554320941643010857278871877356316739943276410062619048959428091809749658048987041374426582197860168691316663490213964646974593673611806102716010647450350902112721325502487492580023422487497722181934433607035692296769635387216805566281353176237059368170861331496949069400509925788186810454378287175637886476321809767013934197008012268348472981515803101815408816125731373360487355539369830620995551886119614476264264586569017501927387357265678828780140659912346603140732904836500687565286977472434067618631334141646621446675462746278968247410941095703770834313830331938970125599986221292493050088411144343569832949137092514261762070241530826614790595699515218862132617292543466598576828571664560754846470437306786938933363158840329367463111690111661873612891063897253256603691181236656128165926874342887652370751706612037267954279973655078543699692449732810350739132346537425193771844748230920837694040824599804560680740348571849956924106902074345174127862734487086567804644215489072319809636577926325741940617554650936288759969109435908487382937816997099444458702850892317291300185173909318340029314652818739515229560372838559475308208366228967196295446744168679043979558391211044119061835451194430056728034688087460168554903970185470237484727333702234416591030221740877030070188274710082602249451734841337736160560875805195386583645006942920422777048472290154844131130533446519687842050295511005444901817811414966299607726070213930456448905376552894393546009336970741945467633308356398233414698644594111033225255173699972377816686952485566744922249907290907669588946011987943006245131456541431241444003299908217085575471273315070511221544628879795174371863059022309520965837288637898911655987420559909427274082637546600730296968141627707012072078599447294464260882462563978533700940137000245874597999869969081471356037983123493406079536071130248318425854503892657019573488939086959689310115380201479034229134759326438116373835162574237850398479322221382360981324887030861226373891230666186798461116687638215647472327253142656640356685246580591197137573808659593600186722637456454660636423287639823791671969600318676332577167531033080251515782484043340679842083922968343731064063496303275062333902305364777046282118636429115957841146998502738142348821943877482309045430805010492793603648635221952673740981142412274142386903672482212762825270808645207324)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [288966035458267062987497498,282922292308369815158005810,1301387331397522422867180452089233874002048,275665195507590542855020712,2614616411532981756440455880873,2367224276520007279552425206247,11776094852153781599964823844093568860463473134,1301397303690902398806785091802149199192560,3044796223718695409,715445250574695520002478498492486106965717918826177023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 8192 (Replay.Compact.unpack 512 8192 8332046789208174573067709361987051909427569640649858027702890393013273749254698627084517089445918421937702878078281673317645136952188518575026228320891123389206966627155330789389677108553431305957259713867852339015373374222571866837312921594092436572781873917926270543432749555007612253823479880508315638059078809450781117866050877794527676925632485290036905642838467302535605130263122504249642271516965542751539668868879399645341909163873393995448368405966178317559646704556770135168527448708323495984344260064110505948085483318629025246362397709093588602597836487936512844992617304828684651875410294041571899980541463282262041122250440312476231889529876105468389495821354890473376344864101071430038763075005149554019719385394408537450504443871260092072709364597039544391067575824461712328648722684150349312731630186212581378040143450290891166035920147411795156174584319797722464948932680547669792782946076804315842147386056987979454718702463863282641212340690110387714963165882748966617298322243932344506303655660094464104589319792546682386870323161106142657973055162475551704482659770610363566092951956946516905279854566991640442085498653307924281062425548820730412018331551288870628319608623480788042412768338558028039638833455556548168554456728931072911114763794606637835631876000633539447645470101771234794117391952309696384774026877902728720653195476577634464810362064529816850747745804806860425657309584650308589511468260314197409732263494587222769071907329687633330564726827726940039893277699671352723147383131240859633318259545124259591078772293593377097599367643587844749161004564689945201901278940574403420952609571564033928101136791679813061898583450344212442417295600721815744624078967242617837830818806088520275605000453953932719891079430915930523731661920946012109607697063808202735544642745412602779891781232115776816524354981981879747215381974659328833708165523043683725691367740809937781884901368887569600244914710181901410612779895621446021634686236774656298257397492765632036446827275790286794268840579882655424024135920879633748942533234951680312359693885390612963812177931546121897189404035951236881052059905678393153251116598191813696512827298780157336090204148695529162059538061305426418516423046645013102565844133215303104902781998856597549289474925767900367022391890374152901626965899026874997412123648627868942832306941774071264911220721534238116607084333953231844391476909256759038969324088998609906941969635228608784384182093090224308899875875328346664108241764721598603401203946663647990594047987879890534278773180597352473896717733723318239061722194369765143446354436928060367962549859791261604481770382113607910546709074524011702982901546044056076990393928243456644748029179325993317531865152069593636347942312366494456740)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2258248072672524371794887942985,3999392205530964813,10660965004186264824869252132173206422500287318,5860927492707905378613809038067183658173817797524116874072,256315298033415040828842841,158861813259190660532995554062230561632,70457603141392298914065890264048018277,282919045699440451300696934,450828761441128,35274174250276744930153,6473767068166070993417980849379060119119704050211091587950,1693689378054854075996249957236,19392182374188023879441793706795895,1301387331965380369327872507281422881694673,2347321718797534861142987547606,191033156092168481469801436,3222103652285700081691190937876102844781849245778591343458316143764466,48013085959882599993563145899943767867992848011293446010774522,288963379631523633386890239]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 8704 (Replay.Compact.unpack 512 8704 2184831235674834892018035182378924801266866420732065873063812744087145997872055875622066940228064376956459685055284617452503549327623255429885159799456433951334320704932976590640255819358868994362457853846492018549095767965373887056919871599666364578043233311468472004363772302600652347293066490699968357103243281523250717993683308254926125373860636615176534385947849384920062498385638239319459172169797137653745484261713223566621745677510658110322221166299975568050251000573331895424681292543094491725083444949081534912579948103841614020950054512018393998711804264955795905282479944433037647587511952540171104096367589695958070619701941202911739495618870926893995487138632221104684299520024184452686581307624142704261872496889437688391787963292297736822594347120808140150721618408093153937149474521913969828032693926237279557099665922066971995697207200675738512273663950362269766601879371668278754996882826030762388788734299955749353691172123300706124015633226006410716701030131010808438524107726657284006268542663694350201626718211078257631552790575932208190163028342113632220004702206280148009198638117318018094795207209334732149083160277628362169812432822260847480101319291702100086961334387895775747985819867461817689077278884236001966720779319217821148885287652781700164756394130632598879757800934270593200039594497777118678356967567604431511685578258542463230562160520953663776870845330142923820620118243589159376562506120007633681196023594514982378824549167899593469587948574091137349851103633988893203832598701122366279327457172845453922115583677819368991354865505033263251652658215288234790488790953001205214662476574980722505558480464130646289701203112692583327715383325096419009275910482338824514265381394077440602311815961560394364098534954958860023597156270843227316406328835436690695363240283809284932473233650188465514979285640942742376722603850583001774245940221815410514485756240669433662917558363763282273162216823123832073993679599531940930211372683877576254135148060073608864653114744108215401837710890303206393139911151208376871974461155828934522942611735166439549582987882660042251748537563396376907534388817237926082963941906711971234169865260928415163650101233202767208747071318220465689883147325548716860333561021617422078446871714856840412738726606178562347859685097028311428490140755987706211571456318178854804517743843261258890342321316356971854980156399126592571787214047524188196675524029220429317777795536962487919918253582823070033297405108812841367369302113736500708645365484201432551667001187806671529895018689329446500262144641608712338212693938571656222682962415264544801599530009028268630521875435445861292345369917163226780113692193674041948267181137050723475434719697775417654777911081439608823854194583982111508715539463252163906763717544695036438493059751714650954038242314238)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [96835144438176504596165648899098396021616516834395,288967806868186106771612836,5860927492707905569191873177158031097275480542847388820661,466671193164186077697975483,239280431512856017496255433226842285335,206747125045221493385110811,215348809881853422172997833683334636831,35274408428636574557535,35274444598171081876832,158861732030514624783927972042138690917,19392301273256179855304704197502312,2367209766753840757388152710604,317302970116940662188835054735511424259198437642413523,35274408428619394557397,19392182409247463484523782363915749,51829612854855740357237440782147365492913007005100433108837871,326435798016710553115108850,288967806868186106771613171,147558506704463318342027549303596459516,3116867012970030589,15521912181747116642012406007255006177988879871]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 9216 (Replay.Compact.unpack 512 9216 3672482131349234386059746902542919919697932020409168125154674423095557927766638181595367447183004674252710037086722867445331540803103150088793228969997566340166803937113432294510552209829488492025412723393623310789500303843001438528204313990250985051368031865932608971718001257231855633866830991221123049317019933875507721957307541594096081967921891426076428158741697990814464562969064056582982176442557404133171380290968132368077229252855528159997613424167893576075106442400726406065952520164536290221348418130102484610905573729388346613222867345843325907218457700673804407048097758174019330416853563240437243895054937206882601009909674755760228805715822261458763759304516581563191052338958987845923729920215621784846262333584334561785525097154036076644456935232484361695843469342791485796237463842073404504256255284704951020410164602512903488206159821490107889402910062335587035408122171284853483739287022240605529370708656387688551090088773893179499113631791874522994324931912438373236517856106373795146367359861535507356998492391905690911172349533339791763708689320560038302538313482554728515044220696140232461083844433481878241493378704679625277768797795409554834529326928279470189171968118185549609235859256104099680438520139918385129711639544339613966125522972256575039365308166889821924956647290736440704692672224279649744611989626659145585008812418077362630776561251261205591647729654804228809901632358413308719554903694286884406977367408312505667053693626738474349100614884671464238305530209078489917381487596392767056409599914642782352906067435889441340818389595525697451856980675647914846176719768578867669896679223731359829114327414234443321456263637651489464482931004272473574055441160231587694375049500806707288190350357087767643749952759503798222611469519578723745576484485760549892785441704576154874611882966312646329842129515363837568143274181479908325939604584673180534020267378279759066734617064332145124187026477103198474675227329675463574376583195146122575682559417131726759398106377572439788552245485880807914710451059286706847107968317872791793283343619069795255297778688055238684191206471239436655382222840310566110418684950834096895252192846762962885078348127117420846051608414689918343537549722822878173545019968821094491798290483538828820035456774420106244174520837445629070016521429558308629542690535719255789748684124499667147097800546213988794654280223822091052983794616341936925970558430291815947875122113427373364495235607827212778629928033173685813344803632539076780561322347415267998662142754811045248045581249954799328937939994142229124737966811901772796259806726085452225102094324261426812556303869819210759138626351867658389404982379906261003504016149169502081963902979330249806889516688074546888508734957786279373730152619827337399932434557479968936340172224958636352162663403332)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [158860758296583026749888191710642841186,2654275228358480268711885612644,35274408428653485860548,158861813160153039243035715258380723922,4539868146650228435,257879075372624597942732893487337121511,4179566972655347432,3653466093584933688002486916465251390515394209836876222033920279127825,715449637176057255723776508556219040027648281167537977,87335160788092924452424287329047259406699667466186,466671193092007537381025742,87335160788092924452424287330080727434790139406295,103895181272,700473629095495203243775790633903523210449449478596576,79197349858,2367218231890909210812387338211,1589958079012633849586454381790406421653476,158861569771213613659971378341435549669,303475654897548588949546982,35274174250276744439783,2367209768967450046237867157480,2367209762474124052707297109993,2367209762474124043909056604138,2367209762474124048307640051691,1437511578632053417950730126638912966371308,1437511578632053417950729982523724890515437,1600847114754103880417577553166597422786542,288966035638419880149821423,2367209763949935658191015946224,2367223068923326127908899366897,288967364470525932088829938,2367209762474124065903583995891,2367223067594223702524150720500,288966035494304692611426293,288966035962679053320038390,288966035458267091445327864,288966035458267090908456953,2367223067594187664929428121594,2367223067594187664929964992507,158860758435204505265469679278278125564,288966035458267093056202749,288966035458267093593073662,393666775066623]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 9728 (Replay.Compact.unpack 512 9728 5593400052378535965419463600388509724112594733783966630926386520547806290380711915002175827358715499266915434446317374042474635744645113676107452792131356340458667313882465463900205457024764812357498342830795367028830252241954177719265287946077618409020930505187055192840337558774966514902622458648558636328499438536462607418132429856920503646748328084195646395946672946159765036598687349892767674899451223746864606803946190303302375822795851032941211103395687165159645066684062295123716800290302254307490624734068540939379762252048556323215718953606633070270401518185193192699908022707567676416441996098977243271813871333389928821146751160913868948679433183236730472485962421258110320906892589412413004610117383552083084181418577485183311460579611806004718801819925691364570849298883948535751775411911950923370790022008682538130252928375000386022567986140897053961857803142813853386530039652468762821525750138094838647259963092522564901974372806239761673392713697822240053096538739012347282774872354499849034555195394628430600155695670577587314803675369834984063905781006222695822312795990304339412764720713611015009146174919418114358836356610156677005820849085398381346381306395838483363429380647870483321156161290685216982718058921560808115338957653278058221535971735909646865444374305082864691474759321276253554269560621996148099531443961644113003863913771276275780654214228463012365555081265904960291683409719345703583800490379814693723073467054417536093308760236081818068998065375490154381271844593107971627275153716181346788886784782187105458292549808557186192833628860330649730448263580546493282231179950400694122266831643597586222676307685515951178591288445275565342899764738286242963833233119022747439516000074574797217491708587106646698803269112050884956401555680572320202930491050469051976958089947297169436446357185116243207949315408701784165223746702562734455096030225075106998784978310515201363036987938242287385511579960003650647764172974119377158078844075451358619365376549933513665999961437054263676339944661924009147922409431337108241120532876141468832784531888944958585192450569524580222253535243282402659489218238201467896786828480457334881028038278184866478778939788248816389150321949405964946343768603019824092527240083684713329771890774467088416428295693529930098211438777252121673853169101431305759321223693057758487371665623175742478766290787220610060858493960688721888282345683377613243169373792985680520841739640372502207379615865074224457882371598037507513263861146830403065956464297613430791317924506408003060341771355782285389723948346828196400374699770978866113330911207977021635598332161891947253676582437063371894028429790283905320014909403851547192912652334602334722697314638547117874200679960399361045224742297543974946060752766002737870572408342327306736706915949135164352598177423607578999012354323910202478740224737479656401127032918982664113)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2367209769262597951416682588162,715445250574695478129524466557193845311474093424584721,715450367926723456065338501095040089445751281336789234,2367209766754255097357752805709,1301387331965380371750004331640321276815713,158861813160153035848762684329844615526,158861813160153035848762739305694439879,6130697610177728226917008189062038423842695794708705323476,715450368506793279049188513484082383020152560302631403,393322999634921672976720244739971460996172781579439513680207882751]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 10240 (Replay.Compact.unpack 512 10240 526054818879529257250918961127049783998165818845539247763205490646473242947471632769522285648256444643987891352103090151743603349715767421493669094849494239145041392502370777545017987607665922755477403572553255731980112826506638230609155089482928956541694758345915600162684763162370576650985042316960013470646542890614437542565585377053233206871663997826321601839787664244626896648424373231155642631385294593065178201704818665163439463583384761872712025779448989313329413300841548378340270468703956047512679734693358128022869440623031073115974283145463459043763111006840785081494377673003531239288867431450241464668576206901581052665776999472035901320265235846145021491267700235429580953094910038899768479520141850090225667602040100265705695311227057897594734091123711239350561082197737527240067108665641541230085062084110990259066306890767725202098580280296718110232322099096885007347760005581685224011785953336409383969368748691152800515980720194960518380850320719760710558984500121800730776421011369846326648350142311087518977567172061893165294229740100487652820721996527132827163566272476355877893922947920248888125131940445683744391552749180701663509094313415371526134077785167940145612531085322160478198837392645517339115307955842007395769180608714188652804808401062694657602610947852219522696763571059980339736408194227061775593306172488142564436693880762885745051636633149382734443646088517501545435821711925859926526563548966031218590123893993534354466560055270885873687245729007415438191742965897875138300111252727164235776227636283010147257957647364235293955884461615858133141480668223906285839132866882422151843666473621104084842485557715445347952835338616618465389437960016032086728606437730799087387033911397949826069179304171159944181349845481706398172126638772804186490698650686521892241002003926081175155312623284368547232848435403596017272053009687051781772107933703676428001652229590843705123979415483469464948741450014043606367197104116208629673371016134710726486748870242129215883346188582650931551312448609008139698050556602825604733944233861444571960657131968858489731734565646430786430895858878537485451221182904443339492998515697235276977834659705662940368453492684929980496842453128864261604343188754181834110769092690822251737588395635944803297444532701925633229748798955795200511930041593536773433544078974604816995644991050165469935062804224294539623090542856617930598822733964958786056002448410929710399019397424479659981637097678170289159703705859381042700963099841096833861165759731051515220190046137564699194492756197665873105963244065997411684694993202623947516397281421824984760011007719033904148826962807591529293670002536454749763512684550514917748288209743141540970629504882047636844833748017452617742803485770670748914093720911327273979301)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [35274174314049493641974,3822862820445806641833331337975,9514447762946012728195995266220561025640585455864302054149,35274174250276742408971,35274174320646563408652,35274174307452423875341,35569628503585926261519,35274174250276744637200,87334625314293880877569997369230380784384842443547,19392321080295627325303652106939170,14452342178297958789194771848338901199848024881,158860758009348295162198271721154521920,1764182650876154342885754388335855329684295,2367225485446241234151195093906,2367223067594187664921908620179,19392182374188023807327049762384790,11820696342550842846218880617777888948734012329,1301387329612581204949933274134205262244793,87334625444964974559749530717351802821084868553663,26395270923221286783489172100679818066055230978813718409153161908000533494,715445251645261964612259514498821203474840332146093055]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 10752 (Replay.Compact.unpack 512 10752 4396318370714653255487481264198955725703657337070927231629637374826224592948975582406211024625168372510758053243288170202356583480003890412620170821242643075880471437163344698333009962047321343478304144249653635572357229736104481484452055596816150479648277275330080690304895687098007482587694639372556209701002083630438939267182181150882820198614924430598275776215780891176835884068209147695494826509561598258262702743021379750250535334153340552106828098427087050301105723942711642064845074701676389026995808923804141903041879912381536585782460827708307297527852035884955889894693930757788290547332107313139794595789766808286162850215220939026113786829983233395752767879528175610382948131658525040586234523182692336781689971223716784441517929947223893418492106033983125422642338963001692493536987330810585477074860995643701078845412390579084691617043797264564244211234166114755224845674104558180790617128972910487739334984779084663564553967255482676753795006990644406102370686261007765425152457488083937340972630698123809140359694594485730823979913280597225702293054217763523096832007686206291183437697781260608645296179800197526533644972426389209905919878059496000021351490391201494018206613378458349629895464374578655156986832986708531426687352126215540616747931444925249308586376369703501856071197962954966127162838189464288771236524464242318951962963397043388733106579058681019859612673475077508068780672002170662757592799875772811094845796033504402644929288080427656354509233556252402774376611097189417978289724288977319747390632456572706501236266562273752210983472131380469394480068989190521167226287753351071995968215547125681346199852487740067287694441796066950376538911812373434814347549847422652603180925322791226381132386675357986885215418681317128809422357743544394583031846121176898679180463004246002290101059105923475366734730316930101157477278357157692733203139065976981107546232024378353765065310455848844481104141805265912652661989319678201389654940834763934966406192843445262053417129200941032854575325367738789591946075520424042112749133015432331822704245199030238732993652151236598292898140347182874315752968159663588923366182993440726229940812686005589180626857673859287240744421460758243723038597567034761509096079922556126322758943587960357348604886546976490672684523312833527180208608424131508523080859026224258667350151227097401054527950970587908228560040946733165604147556759288545807520005408860333637109545820389237597343780178063673961416679971976014138330941713620012775334412767826453775617791920873492967371050811667207816472361393110886557908372761397866876822602178257908100017002859941016322077452155924435528145454147891148048312889317607958931812261854963640522439163371824346620614268495348651613576622813953382663204231451760708449107800573716389223116437820979228259993786254333)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [118392293588807322639778981225788962368097735486535,488204371602504,118392293588807322639778981226527408591798420974668,4539832956370201677,267858833422231708763687285022869695597,141776319835133670595763256669126502122693249477769,802252969297302993182693075934112775549952021085105389,437641867210023,288967954766336290789338501,19392182400784982747065213931302326,19392182408038537664752988979539429,87334625477632081783595086284147025275906060234239]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 11264 (Replay.Compact.unpack 512 11264 14141349323764729134005754025097797343716460295480844103753211260339115229555157061038735913535480360632287183581626892388338164496525865079614106047283476127072837940727680783510288753233759076306841916416660191905557474973190489105947110384149742744152301767324879474080710889660929384344547348904970177438061678709122206444605091482015543540204537820312975048207189574539069888731960956124490251140542161804530107550331385960232067076887342400070880635372329711475958227538952590255725534525633280301546569942934578514726858842086322003145145656580274333380533860410913665639303182750360964962986578333597968773164572507809631576043425022463596866897830406880892247251686954422822651661100324829764718533829765904370521937840639245287552722544419745806780577459255856725762241127130390849245213557930106928010809341921973146257624383922637354126699343125019747988954406045311001823953371544398412077515355475370231302737900327404531894698172636107663978574121363200759009121940807629011829119473161648491929468891169190378956764158724967927491434729205548691720064739017482651183795137747197058521513092710451138222388189702663409523555237671145554067433864967644949740217560683547204191720326798798626938027137331783170193830936120406028924555116431624002788473829961972098675396999693743866500155213387229452403345114288728827622286048976965631646973118003907003805615274140306164978147157215362902967728248682069968707490651740204373270193241675976370203397410904151995254547622526730612100689576871340009351306170549057085680207056994651927912595176695498152085046895425738561605072159165529481634794055147002252055693279953956140347123374950454382846163628908023240178793534966004782859601256762943820664131307339110129670966507627354130372695160333642991342355736847042262563801038309166017966376631278545115937059602582471285077315767605334477542686845774356110109497741842227143267580502816123688157883795315649328308733798581914040866088955296788081962701238007383915313670884909568472619443701398082711662595395505307000054894908634601322780892566569595208039827747994676349459145339448134879919307537963957414614483104882002908813961039052805618046313309419251594193368708191038556270718510549361847420671709716280563377948382291820452054134201950389697854642750920647896348387526644792206573437651977350781012564941158048632351044488793613260531482640231590662101161353945225835821674815353099217938544365677960979157596203339194759867948620467517912132827347337323661713985540638204736895654899614257503537400365528837558748063937800423833155231420705629654438584546652694949999652866583536555367595046211324227202119907743014034836212616570727200385314560574268885441349490993659820805278894092771463974805388661441129232061699837)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1047691708264236189370951872703579106711936668120067699,288966035458267057349799889,288966035854592662258921431,19392321080296660342971754067865591,8092552323079075359643738400480543864589849888511387578367]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 11776 (Replay.Compact.unpack 512 11776 715469901586767103541896207234300819834145359746735221533566395225632492031793171579160074277394038402228565915915864657633625346775440072317958029302096108916716969376851879530226229549399451846764975706883972524126068443833926104319677502712617029145804466608933413541510962051752633976236724705932859503761450269697814148803111744749214472202584799084313439043980416769475784066493412499856002659738694296929736340399509159096797194679540605842802635031584589226210759197129703134730293540253579835846308601541928011350729076391311181026844223556755789673080186701470719411307305311010782200332702184615123784513750067843647943532966140459696589719305976272529337737246801497704311365343875226839589376089663744006762467528920022117882815561179433905594849284427003900467870410129948018267366468925292178710986024993242426252523010639964896040144298477526335147637235164784123137396450970888783813715215873387519978720981413068790093758686477884610650140099888938557250272628639778852112742331379859137266207800295881881197968249696188598522946843313576332664246025447109298456148812931278904320845513121089044991063129773427756208827631155654444846566427029407729239885799056915627507351938070217086213993223867287692089987030469006775368347173203069877697355335543209197486353512679133879934202141021667793816097766763007770573011574789964466135007843436773754428514612661088457712652673635682773850387947794318527243991391752398965865870724538833001971694314882117397576472757745120990824112479875400356443989589722710517877761280546107711506244398382193356114952177832574449791839945118217697694929571608154396075860016710675576288641560107422251251193631865488039462485253934583959633570361810120365988830241697636736150367064839759146762604848283900659088725248931580734900158246756120500354835155972238792214148990765705792731871234722402088679258507674851318076473790950265152348574843321950079772789397922409394599586738121582895506494379852400729066391607512602343983976763086167049402746762596176052592849132528676409803306780807069758405769653961182811251352125707196677854111695641041424731829971055293295432269018690056074706910581857830164122223102825070678478063021339637173329751147886998634663763850504683210482219636234003691729062827425498321585426563235076034858945572505471784170131631773762210012499884916529841205242850767401951959830068215073415299829648384088118339285022976108352765256653415757607787087820458980735472814311298576719850574636047313103941503167229183663695389710292543120822427289804640662167230810640205249927765888939378455093234910016634606757335046205427375404188963207504415235027315735334031980170063737828655932530979027505688420014708055369969403952498321298014636912829013965208184341805173846867127932876444126557416)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4305929473910747331]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 196 s20 12288 (Replay.Compact.unpack 196 12288 5850410937377962103889954920021594531386003845139718845653260126215440105541322577180569007791434840850467162637777407049947829703770996138437100693419645956265085637430603864251610864817113751580187001431143126671524507892043995501225265712893907489766367677274558930843160870586563194733596116607365285063999133045880691823956929785612388011241420650636113701894066316482742986231229486000013774406758683751682450572379231923066877875833215288919680389407010099072486828471580114070359336212450672995062080263119896315225554660153962594316681344367849871982537952832568658304157193086362505096494024929429119895456347455097685917766110787708161429483816943384657217721373202417253629805955732118565862946107883246951996965720107610830429929919326168553396972005735358166348668206509615551850375212793267640047401936590048799066089719747662684684195417152170454789312526545783414308394874497485499792586422385989703517004705925012275411706016580657188667715067289295368638403138689057343652375602129251332794508957499898230604068466415019004267996)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert333556.Roots f) : Sat f 883430272375858952502481058130543728821589848859765223816264323965124608 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 12483
  rw [show get s21 12483 = 883430272375858952502481058130543728821589848859765223816264323965124608 by decide +kernel] at h
  exact h
end Packed333556
open Q7.Orbit333556
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed333556.last (assign z) (Cert333556.linkRoots (h.model cut))
  have bit0 : assign z 119 = true := by
    have eq : assign z 119 = true ↔ Seen z 54 1 := cell (x:=54) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 111 = false := by
    have eq : assign z 111 = true ↔ Seen z 46 1 := cell (x:=46) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 85 = true := by
    have eq : assign z 85 = true ↔ Seen z 20 1 := cell (x:=20) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 87 = true := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have choices : ∀ i : Nat, (883430272375858952502481058130543728821589848859765223816264323965124608 : Nat).testBit i → i=171 ∨ i=175 ∨ i=222 ∨ i=239 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (883430272375858952502481058130543728821589848859765223816264323965124608 : Nat) < 2^k := lt_of_lt_of_le (show (883430272375858952502481058130543728821589848859765223816264323965124608 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (883430272375858952502481058130543728821589848859765223816264323965124608 : Nat).testBit i.val → i.val=171 ∨ i.val=175 ∨ i.val=222 ∨ i.val=239 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3] at ok
