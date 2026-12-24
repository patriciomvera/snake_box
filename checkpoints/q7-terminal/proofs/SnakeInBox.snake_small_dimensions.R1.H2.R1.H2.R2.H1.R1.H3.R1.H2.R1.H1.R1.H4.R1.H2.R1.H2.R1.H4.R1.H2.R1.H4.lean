import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012356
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,18,24,27,30,58]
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
    (degree : ∀ p ∈ [0,26,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012356
namespace Q7.Orbit012356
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
    (ports : Ports p a b c d e len = [0,26,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012356
namespace Cert012356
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
end Cert012356
namespace Cert012356
def RootsLLLLLL (f : Nat → Bool) : Prop := (((Valid f 4 ∧ (Valid f 1361129467683753853853498429727072845824 ∧ Valid f 168)) ∧ ((Valid f 2088 ∧ Valid f 524328) ∧ (Valid f 34359738408 ∧ Valid f 147573952589676412968))) ∧ ((Valid f 2184 ∧ (Valid f 524424 ∧ Valid f 147573952589676413064)) ∧ ((Valid f 526344 ∧ Valid f 34359740424) ∧ (Valid f 147573952589676414984 ∧ Valid f 34360262664)))) ∧ (((Valid f 147573952589676937224 ∧ (Valid f 463168356949264781694283940034751631413079938662562256157904123007964536898648 ∧ Valid f 57167437642717661861846934048537059524608)) ∧ ((Valid f 710509582130919511711526180317532025520128 ∧ Valid f 178419572882921822670824281165484162776301568) ∧ (Valid f 11692013112258518022467017200265248454518188802048 ∧ Valid f 50216813883093446124297610062498869867353827852983004561408))) ∧ (((Valid f 743176689355329604204010142630981773819904 ∧ Valid f 178452239990146232763316765127797612524601344) ∧ (Valid f 11692013144925625246877109692749210767967937101824 ∧ Valid f 50216813883093446156964717286908962359837790166432752861184)) ∧ ((Valid f 179105582134634434613166444374066607490596864 ∧ Valid f 11692013798267769735078959542428457036962903097344) ∧ (Valid f 50216813883093446810306861775110812209517036435427718856704 ∧ Valid f 50216813894785459212055797666658317698256104572413882138624))))
def RootsLLLLLR (f : Nat → Bool) : Prop := (((Valid f 25108406947392819186041555504221542509420207914052143284224 ∧ (Valid f 10889035741470030830827987437816582766624 ∧ Valid f 8744)) ∧ ((Valid f 2097704 ∧ Valid f 137438954024) ∧ (Valid f 590295810358705652264 ∧ Valid f 2105384))) ∧ ((Valid f 137438961704 ∧ (Valid f 590295810358705659944 ∧ Valid f 137441050664)) ∧ ((Valid f 590295810358707748904 ∧ Valid f 590295810496144605224) ∧ (Valid f 2975429016356685924523747567383381240971264 ∧ Valid f 713811682219520298560974767508049904244097024)))) ∧ (((Valid f 46768052582424759922875946478703839931325894098944 ∧ (Valid f 200867255532373784630581128083003357147058157525185157136384 ∧ Valid f 716425050797473105960373484493125884108079104)) ∧ ((Valid f 46768055195793337875683345877420825007305758081024 ∧ Valid f 200867255532373787243949706035810756545775142601165021118464) ∧ (Valid f 46768766032046541039295982328440765673828761206784 ∧ Valid f 200867255532374498080202909199423392996795083267688024244224))) ∧ (((Valid f 200867255579141836850945449602000778500731415149109674246144 ∧ Valid f 43556142965880123323311949751266331066496) ∧ (Valid f 33416 ∧ Valid f 2361183241434822607496)) ∧ ((Valid f 2361183241434822639752 ∧ Valid f 2361183241434830995592) ∧ (Valid f 11370875573030079695092125881939966554013696 ∧ Valid f 2854715888385684530240896205644606058566516736))))
def RootsLLLLL (f : Nat → Bool) : Prop := RootsLLLLLL f ∧ RootsLLLLLR f
def RootsLLLLRL (f : Nat → Bool) : Prop := (((Valid f 187072209798858547294839782911950972131745166524416 ∧ (Valid f 803469022129495137991484019935349425585368242507182218674176 ∧ Valid f 2865692036413086321318370816981925173995241472)) ∧ ((Valid f 803469022129495148967632047337140503059979579826297647398912 ∧ Valid f 803469022129497992312644859991591048864059342492389659901952) ∧ (Valid f 803469022316567347395615021601900590879804670018076259909632 ∧ Valid f 174224571863520493293247799005065324265984))) ∧ ((Valid f 33686144 ∧ (Valid f 2199023387264 ∧ Valid f 9444732965739323982464)) ∧ ((Valid f 33686048 ∧ Valid f 2199056810528) ∧ (Valid f 9444732965739323982368 ∧ Valid f 2199056941568)))) ∧ (((Valid f 9444732965739324113408 ∧ (Valid f 9444732967938313814528 ∧ Valid f 9444732967938347237888)) ∧ ((Valid f 29642774844752946028434172162224104410437116074403984394101141506026860716294736 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872508630849880656) ∧ (Valid f 29642774844752946028434172162224104410437116074403984394105863872509730344731216 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361442896))) ∧ (((Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361508416 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361508368) ∧ (Valid f 11462800812759569695365975751890014145729265664 ∧ Valid f 748288883132693406010933534038733200116892129296384)) ∧ ((Valid f 748300256512744656628735717255052250781260179308544 ∧ Valid f 3213876089266269389615127193632012456011702642385754787938304) ∧ (Valid f 11462768145652345285273483267927700695980965888 ∧ Valid f 748288883100026298786523441546249237803442380996608))))
def RootsLLLLRR (f : Nat → Bool) : Prop := (((Valid f 3213876088517980595870528189348562012239918319305190589595648 ∧ (Valid f 748300256480077549404325624762568288467810431008768 ∧ Valid f 3213876089266269389582460086407602363519218680072305039638528)) ∧ ((Valid f 748300301070678910724101877003176846326716860203008 ∧ Valid f 3213876088517992013841180801286140447696845927828465068802048) ∧ (Valid f 3213876089266269434173061447727378615759827237931211468832768 ∧ Valid f 3213876089266280807553112698345180798976146288595579518844928))) ∧ ((Valid f 374150150649674330647486262225282291260432549150720 ∧ (Valid f 1606938044258996007034925275928505547572116832011306653450240 ∧ Valid f 1606938044633134717200865599149124631603607487062679853465600)) ∧ ((Valid f 1606938044633140403890891224458025723211767012394863878471680 ∧ Valid f 1606938044633140426186191905117913849332071291324317093068800) ∧ (Valid f 1606938044633140426169858351505708803085829310167592218918912 ∧ Valid f 696898287454081973172991196020261297063936)))) ∧ (((Valid f 43016 ∧ (Valid f 8796093032456 ∧ Valid f 8796093057032)) ∧ ((Valid f 14637586295471088944340522113284941383991296 ∧ Valid f 45675413380286921971238723685360805124878893056) ∧ (Valid f 2993155356740902872686923910975610601216110479015936 ∧ Valid f 12855504354071922207822910434935078193750286927223103313412096))) ∧ (((Valid f 45683776159736370954916799579713048260443635712 ∧ Valid f 2993155365103682322135907589051504953459246043758592) ∧ (Valid f 12855504354071922216185689884384061871826181279466238878154752 ∧ Valid f 2993201025879476313586789883434668200979429538660352)) ∧ ((Valid f 12855504357065077558289006461599896838461269767397407973179392 ∧ Valid f 2787593149816327892691964784081045188255744) ∧ (Valid f 151115727451828646979584 ∧ Valid f 35184909099008))))
def RootsLLLLR (f : Nat → Bool) : Prop := RootsLLLLRL f ∧ RootsLLLLRR f
def RootsLLLL (f : Nat → Bool) : Prop := RootsLLLLL f ∧ RootsLLLLR f
def RootsLLLRLL (f : Nat → Bool) : Prop := (((Valid f 151115727451829183848448 ∧ (Valid f 151115727487013019066368 ∧ Valid f 151115727451829183717408)) ∧ ((Valid f 151115727487013555806208 ∧ Valid f 474284397516047136454946754595585670566993857190463750305618264096429771459732496) ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960138093597107216 ∧ Valid f 474284397516047136454946754595585670566993857190463750305693821960155685514716176))) ∧ ((Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783151616 ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783086096 ∧ Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783150608)) ∧ ((Valid f 182735790648197196431609540482060775486488838144 ∧ Valid f 51422017416287688865428768789248859429646888326447400226914304) ∧ (Valid f 11972804104203914506059771476080836012500162868936704 ∧ Valid f 51422017416287871508531944755052388607179541316528134206521344)))) ∧ (((Valid f 51422017428260310233842035098112199296187242278172076607012864 ∧ (Valid f 182735104638945483819667198318852193041774542848 ∧ Valid f 11972621460414729288543630356206019813836984175034368)) ∧ ((Valid f 51422017416287688864742759537536247487304725117864955512619008 ∧ Valid f 11972804148108506615666935785979281361776624583835648) ∧ (Valid f 51422017416287871552436536864659552917077986665804595921420288 ∧ Valid f 51422017428260310277746627207719363606085687627448538321911808))) ∧ (((Valid f 51422017416287871507845935503339776664837378107945689492226048 ∧ Valid f 51422017428260310233156025846399587353845079069589631892717568) ∧ (Valid f 51422017428260492920849803173522892783618340617529272301518848 ∧ Valid f 5986402075801943544339407841337532664657873825955840)) ∧ ((Valid f 25711008708143935777965958668835716406886885316671859494748160 ∧ Valid f 25711008714130155140621003840365621751390735797493830694993920) ∧ (Valid f 25711008714130246484467892503927274466277366571463650899394560 ∧ Valid f 25711008714130246462172591823267386340157062292534197684797440))))
def RootsLLLRLR (f : Nat → Bool) : Prop := (((Valid f 25711008714130246484124887878070968495106284967172428542246912 ∧ (Valid f 11150372599265311570767859136324180753022976 ∧ Valid f 604462909807314587518976)) ∧ ((Valid f 140739636002816 ∧ Valid f 604462909807316735000576) ∧ (Valid f 604462909948052075872256 ∧ Valid f 604462909948054223224832))) ∧ ((Valid f 1897137590064188545819787018382342682267975428761855001222473056385719085838730304 ∧ (Valid f 1897137590064188545819787018382342682267975428761855001222775287840552374388229184 ∧ Valid f 1897137590064188545819787018382342682267975428761855001222775287840622742058665024)) ∧ ((Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132406784 ∧ Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132405824) ∧ (Valid f 730807267426735239741669428645019150993028284416 ∧ Valid f 47890485708507788107478984425459448865726762630250496)))) ∧ (((Valid f 205688069665150755325819909103449452949854270081838647980589056 ∧ (Valid f 47890485707854445962990782575609769619457767664254976 ∧ Valid f 205688069665150755325166566958961251100004590835569653014593536)) ∧ ((Valid f 47891216458629555271484004294702815811216329299460096 ∧ Valid f 205688069665151486075941676267454472819097637027328214649798656) ∧ (Valid f 205688069713041240977182037639693715575128440873903984251764736 ∧ Valid f 205688069713041240932624103385598349415380316278358527570870272))) ∧ (((Valid f 205688069713041971683399212694091571134473362470117089206075392 ∧ Valid f 23945608235260191150584638980983489046656018840289280) ∧ (Valid f 102844034832575743043916251648569873243180899654711961515458560 ∧ Valid f 102844034856520620494536432334689494621196301577999846316441600)) ∧ ((Valid f 102844034856520985869923986988936105480742824673879127134044160 ∧ Valid f 102844034856520985869597315916692004555817985050744629651046400) ∧ (Valid f 102844034856520985847645019861888422400868762376106398793596928 ∧ Valid f 44601490397061246283071436545296723012091904))))
def RootsLLLRL (f : Nat → Bool) : Prop := RootsLLLRLL f ∧ RootsLLLRLR f
def RootsLLLRRL (f : Nat → Bool) : Prop := (((Valid f 172544 ∧ (Valid f 8590106624 ∧ Valid f 562949953593344)) ∧ ((Valid f 2417851639229258349584384 ∧ Valid f 8590098944) ∧ (Valid f 562949953585664 ∧ Valid f 2417851639229258349576704))) ∧ ((Valid f 562958543519744 ∧ (Valid f 2417851639229266939510784 ∧ Valid f 2417851639792208302997504)) ∧ ((Valid f 8590074368 ∧ Valid f 562949953561088) ∧ (Valid f 2417851639229258349552128 ∧ Valid f 562958543495168)))) ∧ (((Valid f 2417851639229266939486208 ∧ (Valid f 2417851639792208302972928 ∧ Valid f 562958543487488)) ∧ ((Valid f 2417851639229266939478528 ∧ Valid f 2417851639792208302965248) ∧ (Valid f 2417851639792216892899328 ∧ Valid f 7588550360256754183279148073529370729071901715047420004891101151362490968234414336))) ∧ (((Valid f 58713680718006406239824508264707014277464064 ∧ Valid f 2923061814117951979293116196693031741260818284544) ∧ (Valid f 191561942666775563440936264140319908418044339226148864 ∧ Valid f 822752278660603021136024047424818138237899193282491880627503104)) ∧ ((Valid f 2923059200749374026485716797976046665280954302464 ∧ Valid f 191561942664162194862983456740921191432968359362166784) ∧ (Valid f 822752278660603021133410678846865330838500476297415900763521024 ∧ Valid f 191564865667262632096956343617293376200002605902987264))))
def RootsLLLRRR (f : Nat → Bool) : Prop := (((Valid f 822752278660605944136511116080838217714872661064450147304341504 ∧ (Valid f 822752278852164963741472561569795188738995876450753225712205824 ∧ Valid f 2923050837969924577502038722081694422145389559808)) ∧ ((Valid f 191561942655799415413534473062845297080725223797424128 ∧ Valid f 822752278660603021125047899397416347160424581945172765198778368) ∧ (Valid f 191564865658899852647507359939217481847759470338244608 ∧ Valid f 822752278660605944128148336631389234036796766712207011739598848))) ∧ (((Valid f 822752278852164963733109782120346205060919982098510090147463168 ∧ Valid f 191564865656286484069554552539818764862683490474262528) ∧ (Valid f 822752278660605944125534968053436426637398049727131031875616768 ∧ Valid f 822752278852164963730496413542393397661521265113434110283481088)) ∧ ((Valid f 822752278852167886733596850776366284537893449880468356824301568 ∧ Valid f 95782432857412970107848719143175012664192719713730560) ∧ (Valid f 411376139330302972092037212099789656191964655096416490414407680 ∧ Valid f 411376139426082481894517934844268141704026262789568029618339840)))) ∧ (((Valid f 411376139426083943396068153461254585142212355173085152888750080 ∧ (Valid f 411376139426083943394761469172278181442512996680547162956759040 ∧ Valid f 411376139426083943390580079447553689603475049504425595174387712)) ∧ ((Valid f 178405961588244985132285746181186892048367616 ∧ Valid f 30354201441027016733116592294117482916287606860189680019564404605449963873009926144) ∧ (Valid f 3746527915612080055285708376801784187150401536 ∧ Valid f 46563958696790876487034287460286638278632800256))) ∧ (((Valid f 766247771324976959379333806744291029712163475476709376 ∧ Valid f 3291009114642412085201970895314861303134608169169953641082126336) ∧ (Valid f 1645504557704329952169870057912990195158031880723242638544732160 ∧ Valid f 573046784)) ∧ ((Valid f 9007199290916864 ∧ Valid f 38685626227668133626773504) ∧ (Valid f 9007199794233344 ∧ Valid f 38685626227668134130089984))))
def RootsLLLRR (f : Nat → Bool) : Prop := RootsLLLRRL f ∧ RootsLLLRRR f
def RootsLLLR (f : Nat → Bool) : Prop := RootsLLLRL f ∧ RootsLLLRR f
def RootsLLL (f : Nat → Bool) : Prop := RootsLLLL f ∧ RootsLLLR f
def RootsLLRLLL (f : Nat → Bool) : Prop := (((Valid f 38685626236675332847960064 ∧ (Valid f 572522528 ∧ Valid f 9007199827263488)) ∧ ((Valid f 38685626227668134163120128 ∧ Valid f 38685626236675332880990208) ∧ (Valid f 38685626236675333384306688 ∧ Valid f 121416805764108066932466369176469931665150427440758720078238275608686021425240473616))) ∧ ((Valid f 121416805764108066932466369176469931665150427440758720078257618421795351892408401936 ∧ (Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035772416 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855491767336976)) ∧ ((Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492018995216 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035510288) ∧ (Valid f 194997716015951768749588320576037273008292757504 ∧ Valid f 3064991094041789066305598028428334853739373795668393984)))) ∧ (((Valid f 13164036458569648349549764810047708013989603411570534458090061824 ∧ (Valid f 3064991265311512191020783755422651187678790161597988864 ∧ Valid f 13164036458569648520819487934762893740983919745509950824019656704)) ∧ ((Valid f 13164036461634639419863560985116723019823934023212051611395293184 ∧ Valid f 3064991276551087771080217818756653197093564360612118528) ∧ (Valid f 13164036458569648532059063514822327804317921754924725023033786368 ∧ Valid f 13164036461634639431103136565176157083157936032626825810409422848))) ∧ (((Valid f 13164036461634639602372859689891342810152252366566242176339017728 ∧ Valid f 1532495638721564234028592107224456377993468318717050880) ∧ (Valid f 6582018229284824266475552105899647100005090656909048649927884800 ∧ Valid f 6582018230817319807341435519740123392139984426534068863820103680)) ∧ ((Valid f 6582018230817319715997588631076561739425097795760099043615703040 ∧ Valid f 6582018230817319801632450193434154602922255962729807226580500480) ∧ (Valid f 6582018230817319807252237983463871634589256967437194326087565312 ∧ Valid f 12259964341377993755514620012917618909626051233344126976))))
def RootsLLRLLR (f : Nat → Bool) : Prop := (((Valid f 12259965071950406459377834129627749521586374169262555136 ∧ (Valid f 12259964341199631350069340907908656475394615607627350016 ∧ Valid f 52656145846538557690158601635761591187232880863719419968451772416)) ∧ ((Valid f 12259965060710830879318400066293747512171599970248425472 ∧ Valid f 52656145846538557678919026055702157123898878854304645769437642752) ∧ (Valid f 12259965060532468473873120961284785077940164344531648512 ∧ Valid f 52656145846538558409491438759565371240609009466264968705356070912))) ∧ ((Valid f 26328072917139297048507627168744702349622502374970472625046814720 ∧ (Valid f 11417981541647679048466287755595961091095527424 ∧ Valid f 8625586688)) ∧ ((Valid f 618970019642690146075148288 ∧ Valid f 618970019642690137485214208) ∧ (Valid f 618970019642690146073051648 ∧ Valid f 2937989375435218415158481668111785738243883925504)))) ∧ (((Valid f 14986274997984442271605295927018703997343105024 ∧ (Valid f 2937275925813437298738445818374859995741016817664 ∧ Valid f 210624583337114373410108706518972326968866343743392178937773686784)) ∧ ((Valid f 2935135054274378358916858389420685753036442697728 ∧ Valid f 49039857319840223080039627378298617863919365634452881408) ∧ (Valid f 210624583337114373407967834979913387147278914789217936233199566848 ∧ Valid f 49039860242129873895492483845139140311760657378126594048))) ∧ (((Valid f 210624583337114376330257485795366243614119437237059227976873279488 ∧ Valid f 210624583386154230714962654601027512075559665680292840574883463168) ∧ (Valid f 24519930128557987334452531298125571495490178155072716800 ∧ Valid f 105312291668557188172621793284389411182615719958139463454446059520)) ∧ ((Valid f 105312291693077116826475927905837031856774020272139786876721561600 ∧ Valid f 105312291693077115364974377687220045413335834179756269753451151360) ∧ (Valid f 105312291693077116826119203094946473646756095403676915625288007680 ∧ Valid f 105312291693077116825048767325417003735962380926589794273000947712))))
def RootsLLRLL (f : Nat → Bool) : Prop := RootsLLRLLL f ∧ RootsLLRLLR f
def RootsLLRLRL (f : Nat → Bool) : Prop := (((Valid f 2475880078570760552616820736 ∧ (Valid f 2475880079147221302772760576 ∧ Valid f 842498333348457494542454670967768498622328934674453621683693551616)) ∧ ((Valid f 842498333348457493811882258263905284505618804062493298747775123456 ∧ Valid f 842498333348457493811704549200604493602459691307508132117024342016) ∧ (Valid f 842498333544616923042537626172185458995726093819510719495228358656 ∧ Valid f 842498333348457494359945372262993878832000616331099431118749827072))) ∧ ((Valid f 842498333544616923590600740171274053322107906088116851866203062272 ∧ (Valid f 842498333544616922860028327467410839205397775476156528930284634112 ∧ Valid f 182687704666362864775460604089535377457528438784)) ∧ ((Valid f 9128910848 ∧ Valid f 2305843018342596608) ∧ (Valid f 2305843018340507648 ∧ Valid f 2305843009752670208)))) ∧ (((Valid f 3152076529341112397317224563529210008701295919104 ∧ (Valid f 3151365693087909233704588112509269342178292793344 ∧ Valid f 229076042272456377237747590061428050434619080704)) ∧ ((Valid f 784637717151697513905577075198176749089497733424432021504 ∧ Valid f 3106407390767671497451252104471610245382236274688) ∧ (Valid f 784637720029739698653995359024317714519620594895052341248 ∧ Valid f 784637720029028862400792195411681263499679928372049215488))) ∧ (((Valid f 3369993333393829977439070652798772351715366014304457057951996182528 ∧ Valid f 784637717106739211585339338944840741051838636628375502848) ∧ (Valid f 3369993333393829974516781001983319495248525491856615766208322469888 ∧ Valid f 3369993334178467691439402473616440193208954650884685449198135410688)) ∧ ((Valid f 1684996666696914988834071953739039456312610456200550513670713507840 ∧ Valid f 1684996667089233847295738107682201387099143261224555688427121541120) ∧ (Valid f 1684996667089233847295382689555599805292825035714585355165619978240 ∧ Valid f 1684996667089233845834237864147873377059404774490664709293783121920))))
def RootsLLRLRR (f : Nat → Bool) : Prop := (((Valid f 1684996667089233847272903538395480937166157031695755806767591718912 ∧ (Valid f 730750818665451459101842416358141509830113755136 ∧ Valid f 10871668736)) ∧ ((Valid f 10745839616 ∧ Valid f 9223372047592226816) ∧ (Valid f 39614081257132168807509426176 ∧ Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556671012864))) ∧ (((Valid f 3656619739085268480582899421588742863593349840896 ∧ Valid f 3138550871347105625617751272424616057701021595552601604096) ∧ (Valid f 13479973333575319900987272787209671897639355060920130113872389472256 ∧ Valid f 1569275436063191432917602683741220098510222970008790630400)) ∧ ((Valid f 6739986666787659950883275013713562996348589600119777229168684564480 ∧ Valid f 6739986668356935384729939629486210719494720820215797928194316697600) ∧ (Valid f 6739986668356935384728517956979804392269447918175916595148310446080 ∧ Valid f 6739986668356935384707109241589214994053573628634174168102569246720)))) ∧ (((Valid f 6739986668356935383268443567341607433946821371429083070628760649728 ∧ (Valid f 2923003274661805836407369665432566039320455020544 ∧ Valid f 11307843584)) ∧ ((Valid f 36893488158693392384 ∧ Valid f 158456325028528675198362189824) ∧ (Valid f 36893488158190075904 ∧ Valid f 158456325028528675197858873344))) ∧ (((Valid f 158456325028528675197825449984 ∧ Valid f 158456325065422163345244422144) ∧ (Valid f 36893488156579463168 ∧ Valid f 158456325028528675196248260608)) ∧ ((Valid f 158456325065422163343633809408 ∧ Valid f 158456325028528675195711520768) ∧ (Valid f 158456325065422163343130492928 ∧ Valid f 158456325065422163343097069568))))
def RootsLLRLR (f : Nat → Bool) : Prop := RootsLLRLRL f ∧ RootsLLRLRR f
def RootsLLRL (f : Nat → Bool) : Prop := RootsLLRLL f ∧ RootsLLRLR f
def RootsLLRRLL (f : Nat → Bool) : Prop := (((Valid f 497323236409786642155382248146820840100456150797347717440463976893177943756617034039296 ∧ (Valid f 497323236409786642155382248146820840100456150797347717440543205055673761350136868438016 ∧ Valid f 497323236409786642155382248146820840100456150797347717440543205055692208094210577924096)) ∧ ((Valid f 497323236409786642155382248146820840100456150797347717440543205055692208094209504247808 ∧ Valid f 3847859779535267839333138973635838887687884898304) ∧ (Valid f 3836486399484017221530955757316788223319834886144 ∧ Valid f 12554203474609803325665199006700005518084953815524891951104))) ∧ ((Valid f 53919893334301279593170471972032881507558961530961387888804043423744 ∧ (Valid f 12554203474438533602540483820973011201751014399158962356224 ∧ Valid f 53919893334301279592999202248908166321831967214627448472438113828864)) ∧ ((Valid f 53919893346855483063761145795038097489198833759076563400275120881664 ∧ Valid f 3117153562360213441477579628714242674582930587648) ∧ (Valid f 12554203473890470488541395226646629389482408266787987652608 ∧ Valid f 53919893334301279592451139134909077727505585402358842340067139125248)))) ∧ (((Valid f 12554203473879097108490144608844446173163357602419937640448 ∧ (Valid f 53919893334301279592439765754857827109703402186039791675699089113088 ∧ Valid f 53919893346855483063213082681039008894872451946807957267904146178048)) ∧ ((Valid f 12554203473707827385365429423117451856829418186054008045568 ∧ Valid f 53919893334301279592268496031733111923976407869705852259333159518208) ∧ (Valid f 53919893346855483063041812957914293709145457630474017851538216583168 ∧ Valid f 6277101738772134591679524791701062271354830556325415485440))) ∧ (((Valid f 26959946667150639798052468914863366042130540277793047592964991221760 ∧ Valid f 26959946673427741533439127377953956934715065158177130389067519754240) ∧ (Valid f 26959946673427741533433440687928331625813973550017605056883494748160 ∧ Valid f 26959946673427741533347805826365974032950476391850635348700529950720)) ∧ ((Valid f 26959946673427741533073774269366429735787285485716332282515042598912 ∧ Valid f 633825300114114700920150294536) ∧ (Valid f 633825300114114709578804363272 ∧ Valid f 215679573337205118415796186192115421052612056396682897494520329404416))))
def RootsLLRRLR (f : Nat → Bool) : Prop := (((Valid f 215679573337205118556100343375882101200165800337446067381489853530112 ∧ (Valid f 215679573337205121362183487051215704151240679152709465120880336044032 ∧ Valid f 46768052394588893382517914646921056629127280328704)) ∧ ((Valid f 9044720089038848 ∧ Valid f 7957171782556586274486115970349133441607298412757563479047423630290551956722979952394256) ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124476655599616 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780181620877028229136))) ∧ ((Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186106884469555216 ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186123377143971856 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124459475730448)) ∧ ((Valid f 3077758760035500484610121444999227815697192471062642688 ∧ Valid f 12767678303733656929168860729440276447152043278204928) ∧ (Valid f 862718293348820486197022786507396074983779320130746779109542223413248 ∧ Valid f 862718293348823539215483105270356085753247471137323519566387198558208)))) ∧ (((Valid f 1538908610050502304881295531211683647502708262473564160 ∧ (Valid f 431359146674411775623282291889174454202990507028882668687011946168320 ∧ Valid f 431359146674410243127741426005760613726698372135113043666798053949440)) ∧ ((Valid f 431359146674411769636971585387240619111432447638401413895220541521920 ∧ Valid f 431359146674411775249137872737907825013582205268928209374001506549760) ∧ (Valid f 36172283286388736 ∧ Valid f 12308790173627061671558124920093859052070578371864559616))) ∧ (((Valid f 12260899687975046200877392455618735202032244040627388416 ∧ Valid f 3450873173395294154617065906141157460652129981497083360074036408221696) ∧ (Valid f 1725436586697640971370994426904938178707919319021751419335564832276480 ∧ Valid f 748288838313422294120286634350736906066036485259264)) ∧ ((Valid f 40564819207303340850780720594944 ∧ Valid f 565286415630848) ∧ (Valid f 40564819207303341413180918202368 ∧ Valid f 40564819207303484965419040636928))))
def RootsLLRRL (f : Nat → Bool) : Prop := RootsLLRRLL f ∧ RootsLLRRLR f
def RootsLLRRRL (f : Nat → Bool) : Prop := (((Valid f 40564819207303340850230964781568 ∧ (Valid f 40564819207303341413043479249408 ∧ Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977974034303549696)) ∧ ((Valid f 192544071708522474055826254601373990141551176941830144 ∧ Valid f 982129100460591332896396700878589988213851993145344) ∧ (Valid f 13803492693581127575851640824840417665935094151926115299533835116478464 ∧ Valid f 192497303656302109734307257180020316883927252424720384))) ∧ ((Valid f 13803492693581127767366815380681936067345954631067842195247235548053504 ∧ (Valid f 13803492693581127575804872772620053344416096730572442041909910599368704 ∧ Valid f 49232214307207387585949401051752680181714687127451598848)) ∧ ((Valid f 192356999499118343054159703436079553714040282900594688 ∧ Valid f 13803492693581127767226511223498169387198400887127079025360266023927808) ∧ (Valid f 49040652364599325703226471193852184781561349802502914048 ∧ Valid f 13803492693581176615521876323705529559509891303232306872669785626247168)))) ∧ (((Valid f 13803492693581127575664568615436286664268542986631678872022941075243008 ∧ (Valid f 49232167539155167221627882054331326508457063202934489088 ∧ Valid f 13803492693581176807037050879547047960920751782374033768383186057822208)) ∧ ((Valid f 13803492693581127767179743171277805065679403465773405767736341506818048 ∧ Valid f 13803492693581176615475108271485165237990893881878633615045861109137408) ∧ (Valid f 24616574834127726794194457465269455925323135994801684480 ∧ Valid f 6901746346790588404009589989916707360976813994979687978795986363351040))) ∧ (((Valid f 6901746346790563884080936135782085913356139836679373978472564087848960 ∧ Valid f 6901746346790588308228618685885765999511885044731987902127323889008640) ∧ (Valid f 6901746346790588403986205963806525200217315284302851349984024104796160 ∧ Valid f 6901746346790588403916053885214641860143538412332469765040539342733312)) ∧ ((Valid f 2993155353253689176481146537402947624264145941037056 ∧ Valid f 576645470256889856) ∧ (Valid f 509258994083621521567111422102344540262867098416484062659035112338595325229161326900675584 ∧ Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910857115905818624))))
def RootsLLRRRR (f : Nat → Bool) : Prop := (((Valid f 509258994083621521567111422102344540262867098416484062659116241977009931622626739754107904 ∧ (Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910786747161641984 ∧ Valid f 196222285493252101342574523552525037403307969986309390336)) ∧ ((Valid f 55213970774324706473873054498258519370434079703953333761184582531547136 ∧ Valid f 196210312871839783484156053048348598604006968848214392832) ∧ (Valid f 98112645170309575288630902205257137536196201422457405440 ∧ Valid f 27606985387162353262384193758334941296979600159232586818841388704071680))) ∧ (((Valid f 27606985387162255182669578341796455506496903526031330817547699602063360 ∧ Valid f 27606985387162353238438950932653877028857468846595501422808720568483840) ∧ (Valid f 27606985387162353256397883052176012087744348071013187168340819656572928 ∧ Valid f 11972621413014756705924586149611790497056583764148224)) ∧ ((Valid f 607067857485824 ∧ Valid f 2306449939632226304) ∧ (Valid f 606930418540544 ∧ Valid f 649037107316853454173242459684864)))) ∧ (((Valid f 2305887127117758464 ∧ (Valid f 44117904072704 ∧ Valid f 649037107316853453610429945217024)) ∧ ((Valid f 2305886989678813184 ∧ Valid f 649037107316855759453301719957504) ∧ (Valid f 649037107316853453610292506271744 ∧ Valid f 2306441280978157568))) ∧ (((Valid f 598271764471808 ∧ Valid f 649037107316853454164583805616128) ∧ (Valid f 2306441143539212288 ∧ Valid f 649037107316855760007455580356608)) ∧ ((Valid f 649037107316853454164446366670848 ∧ Valid f 2305878331024744448) ∧ (Valid f 649037107316855759444643065888768 ∧ Valid f 649037107316853453601633852203008))))
def RootsLLRRR (f : Nat → Bool) : Prop := RootsLLRRRL f ∧ RootsLLRRRR f
def RootsLLRR (f : Nat → Bool) : Prop := RootsLLRRL f ∧ RootsLLRRR f
def RootsLLR (f : Nat → Bool) : Prop := RootsLLRL f ∧ RootsLLRR f
def RootsLL (f : Nat → Bool) : Prop := RootsLLL f ∧ RootsLLR f
def RootsLRLLLL (f : Nat → Bool) : Prop := (((Valid f 649037107316855759444505626943488 ∧ (Valid f 206574487426899142070581628995450307130248129354399744 ∧ Valid f 784844244642709600032650877012039105398868049697517338624)) ∧ ((Valid f 206527719377292146327015438973495350857700184701272064 ∧ Valid f 220855883097298041404439906967369367655634598190255755838819914674601984) ∧ (Valid f 784652729468153758514249466151559963671972336297085763584 ∧ Valid f 15012544821450627925604578494353623961986784269697024))) ∧ ((Valid f 220855883097298041212924732411527849254223737711114028943106514243026944 ∧ (Valid f 784652682700104151518505899961538008715699788352432635904 ∧ Valid f 220855883097298825850594887694228739834519120754769120680908082405965824)) ∧ ((Valid f 220855883097298041212877964361920853510657547689159072670558569589899264 ∧ Valid f 784841298255408740932367778383416349372300423337510699008) ∧ (Valid f 203581332076433046043916810350739324290073824694632448 ∧ Valid f 220855883097298041401493519666510267372535969567499729271193554667962368)))) ∧ (((Valid f 784841251487359133936624212193394394416027875392857571328 ∧ (Valid f 220855883097298826039163674949211157952831352611154821008995122830901248 ∧ Valid f 220855883097298041401446751616903271628969779545544772998645610014834688)) ∧ ((Valid f 784649736312803292418222801332915252689132161992425996288 ∧ Valid f 220855883097298825847648500393369639551420492132013094113281722399326208) ∧ (Valid f 220855883097298041209931577061061753227558919066403046102932209583259648 ∧ Valid f 220855883097298825847601732343762643807854302110058137840733777746198528))) ∧ (((Valid f 110427941548649413027088109883937096364309801606408240093450430956175360 ∧ Valid f 110427941548649020708229648217783153202379015073603216088275674548142080) ∧ (Valid f 110427941548649413027064725859133598492526706595430761957176458629611520 ∧ Valid f 110427941548649412931307138581212839291821276355859898509319758413824000)) ∧ ((Valid f 110427941548649413025591532208704048350977392284052748673363278626291712 ∧ Valid f 47890485652059026823698344598447161988226335056592896) ∧ (Valid f 712483534831616 ∧ Valid f 2596148429267413814977731699408896))))
def RootsLRLLLR (f : Nat → Bool) : Prop := (((Valid f 2596148429267413814968935606419456 ∧ (Valid f 2596148429267423037786818600763392 ∧ Valid f 2596148429267413814414781746020352)) ∧ ((Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572592352632766464 ∧ Valid f 242632655823127178868502941188226441791199297054703616) ∧ (Valid f 3138793313276953930741189684473362846808742405569706459136 ∧ Valid f 242445583624699195894238181100406616701007518442192896))) ∧ ((Valid f 883423532389192165034094333985008081208714817967448236625486438335512576 ∧ (Valid f 3138790320121611827424612468638396211720254474400611434496 ∧ Valid f 883423532389195303581968871972136309926945275263253340178953320504754176)) ∧ ((Valid f 883423532389192165031101178642904764631498983000813148137555269240487936 ∧ Valid f 51070713226041444172974874365205652975181087534743552) ∧ (Valid f 3138601751334356845006494156406539826019926387360186499072 ∧ Valid f 883423532389192164842532391387922346513186751144427447809468228815552512)))) ∧ (((Valid f 883423532389192164839726308244247012910235676265612184411728838333038592 ∧ (Valid f 1569420695417413359248093089100595324757046665653696593920 ∧ Valid f 441711766194597651816519792593513690750327419028845567008905113643253760)) ∧ ((Valid f 441711766194596082541085945928897918102604272897625470988206088011120640 ∧ Valid f 441711766194597651816426256494299699263195038984935654463809224336998400) ∧ (Valid f 441711766194597651815023214922462032461719501545528022764939529095741440 ∧ Valid f 441711766194597651720738821294970823402563385617335172600896008883273728))) ∧ (((Valid f 191561942608236107294793378393788647952905340226371584 ∧ Valid f 36894227019232968704) ∧ (Valid f 10384593717069655257799864472305664 ∧ Valid f 36894194033884135424)) ∧ ((Valid f 705886465163264 ∧ Valid f 10384593717069655257766879123472384) ∧ (Valid f 10384593717069692151252827519320064 ∧ Valid f 10384593717069655257764680100347904))))
def RootsLRLLL (f : Nat → Bool) : Prop := RootsLRLLLL f ∧ RootsLRLLLR f
def RootsLRLLRL (f : Nat → Bool) : Prop := (((Valid f 36894088480767868928 ∧ (Valid f 600333348896768 ∧ Valid f 10384593717069655257661326007205888)) ∧ ((Valid f 36894086281744744448 ∧ Valid f 10384593717069692151147274403053568) ∧ (Valid f 10384593717069655257659126984081408 ∧ Valid f 36894053296395911168))) ∧ ((Valid f 10384593717069692151114289054220288 ∧ (Valid f 10384593717069655257626141635248128 ∧ Valid f 10384593717069692151112090031095808)) ∧ ((Valid f 32592575621351777380295131014550050576823494298654980010178247189670100814660783383039246336 ∧ Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289313879368400896) ∧ (Valid f 32592575621351777380295131014550050576823494298654980010183439486528635623842569805658914816 ∧ Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289312779856838656)))) ∧ (((Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289296287182422016 ∧ (Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289243510624288768 ∧ Valid f 252173338511623313118536595776198337343513224695250944)) ∧ ((Valid f 12554454895823034837562403262724474679805148338315302273024 ∧ Valid f 251425049717911381221477555424919036982746110245208064) ∧ (Valid f 3533694129556768659418020051159146922479384102893085516680661789818486784 ∧ Valid f 12554443671490460136227991458424959418751557380753372217344))) ∧ (((Valid f 240200717143210046809673255909657983391788548315152384 ∧ Valid f 3533694129556768659406795718584445588067579803377824463089704227888431104) ∧ (Valid f 12554442923201666424296094399384608139451196613638922174464 ∧ Valid f 3533694129556768659406047429790733656170520763026545162728937113438388224)) ∧ ((Valid f 12554407753626221091957873684666510583380066316555196039168 ∧ Valid f 204282852904165776691899497460822611900724350138974208) ∧ (Valid f 3533694129556768659370877854345401317949806044928989091598640029712252928 ∧ Valid f 12554407005337427380025976625626159304079705549440745996288))))
def RootsLRLLRR (f : Nat → Bool) : Prop := (((Valid f 3533694129556781213573600338868615567234532173627470559403465120319275008 ∧ (Valid f 3533694129556768659370129565551689386052747004577709791237872915262210048 ∧ Valid f 12554395781004852678691564821326644043026114591878815940608)) ∧ ((Valid f 3533694129556781213562376006293914232822727874112209505812507558389219328 ∧ Valid f 3533694129556768659358905232976988051640942705062448737646915353332154368) ∧ (Valid f 3533694129556781213561627717500202300925668833760930205451740443939176448 ∧ Valid f 6277323603027262994291194618817892945313276020633024593920))) ∧ ((Valid f 1766847064778390606906900527983612061823572091627028553124978472811233280 ∧ (Valid f 1766847064778384329805165141325148971232679507102148169042182370282700800 ∧ Valid f 1766847064778390606906526383586756095875042571451388902944594915586211840)) ∧ ((Valid f 1766847064778390606900914217299405428669140421693758376149116134621184000 ∧ Valid f 1766847064778390606882955285179883293610253542469340690403584035533094912) ∧ (Valid f 623748548390813696 ∧ Valid f 212250632409925606882631063260317821931195368422428901376)))) ∧ (((Valid f 16091203179270238974350888770210532174177947674975666176 ∧ (Valid f 14134776518227074652757583185035181139382514960083198092969610393268781056 ∧ Valid f 209185641328372235127502614191149489310139077070109540352)) ∧ ((Valid f 14134776518227074845852021334137177292534240381022155228930739788402655232 ∧ Valid f 14134776518227074649692592103481809384254065890914865471913319040949420032) ∧ (Valid f 7067388259113537418711653775783146590187461173153201097736509377950515200 ∧ Valid f 3064991081731777716716694054300618367246485443621945344))) ∧ (((Valid f 2317102145721073664 ∧ Valid f 2314850345909485568) ∧ (Valid f 166153499473114486427826228442431488 ∧ Valid f 166153499473114486427826091005575168)) ∧ ((Valid f 166153499473114484121983219230834688 ∧ Valid f 788469002543552212214262927986748721892897907353304694784) ∧ (Valid f 3831285620930740581142230026319562864828224363491753984 ∧ Valid f 56539106072908298550496805643990509241268734785810226539994875236664213504))))
def RootsLRLLR (f : Nat → Bool) : Prop := RootsLRLLRL f ∧ RootsLRLLRR f
def RootsLRLL (f : Nat → Bool) : Prop := RootsLRLLL f ∧ RootsLRLLR f
def RootsLRLRLL (f : Nat → Bool) : Prop := (((Valid f 56539106072908298550496758876651738498728332208424722603662993815014211584 ∧ (Valid f 836742612080827711252550859341983461176888189702088163328 ∧ Valid f 52104895158206239619430161381554302148818506712275222528)) ∧ ((Valid f 56539106072908298598770415181266008279556666141044965823985157585447682048 ∧ Valid f 56539106072908298598770368413927237537016263563659461887653276163797680128) ∧ (Valid f 787702754773832891631436734413702710285813285360404267008 ∧ Valid f 56539106072908299334368274796892660291563239173193373960979936233576726528))) ∧ ((Valid f 56539106072908299334368228029553889549022836595807870024648054811926724608 ∧ (Valid f 56539106072908298549730557874271188658442541212764214932910253243763785728 ∧ Valid f 420286925466853028622399853425194188560329892537869271040)) ∧ ((Valid f 28269553036454149693619685478382912952463105804939520397913217974455500800 ∧ Valid f 28269553036454149693619662094713527581192904516246768429747277263630499840) ∧ (Valid f 28269553036454149301300827017072177135902756824724940883878376479549030400 ∧ Valid f 28269553036454149693236561593523252661050009018416514594370906978005286912)))) ∧ (((Valid f 18014398509481984 ∧ (Valid f 6129982163463555433433388108601236734474956488734408704 ∧ Valid f 664613997892457936487932327167524864)) ∧ ((Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930603637481142222848 ∧ Valid f 3199850689327975936252228592689845575395927287119361343488) ∧ (Valid f 61300008706845132689907411157670955028976080846709587968 ∧ Valid f 61299821637490049719745800848128939283648555160109580288))) ∧ (((Valid f 3151577079790700437213940661334610836111937004770577874944 ∧ Valid f 13026399169569633651619479802436215744985798497926119424) ∧ (Valid f 226156424291633194199688292192453625321963888530856854700324876304015949824 ∧ Valid f 3150811019092477071140335017892694269204354151168851574784)) ∧ ((Valid f 3150810832023121988170173407583152253459026625482251567104 ∧ Valid f 226156424291633197337472912115361062810679426621114908159693228974941405184) ∧ (Valid f 12260151401991184607852226050977633092075419209599811584 ∧ Valid f 226156424291633194198922231494230259248358245088940287792742022702289649664))))
def RootsLRLRLR (f : Nat → Bool) : Prop := (((Valid f 226156424291633194198922044424875176278196634779398272047414497015689641984 ∧ (Valid f 113078212145816598699769584297746817657588965527238794859688834827754143744 ∧ Valid f 189153383372816384)) ∧ ((Valid f 12618568283489728859722629421555645817916697932059780317184 ∧ Valid f 64365561005205645473344695426947336448893106969173295104) ∧ (Valid f 64364812727785313592698254188779273467583004222773264384 ∧ Valid f 904625697166532776811013133096741612154722330340629892270249418193532616704))) ∧ ((Valid f 12615504040696835395428206847787979550286366517652875116544 ∧ (Valid f 12615503292419415063547560406549811487305056414906475085824 ∧ Valid f 904625697166532789362151612788371362109584482701662106107722828877234438144)) ∧ ((Valid f 61300569934891849298275680421113005837251589815868063744 ∧ Valid f 904625697166532776807948890303848147860299756572963624639918003786627416064) ∧ (Valid f 904625697166532776807948142026427815979653315334795561658607901040227385344 ∧ Valid f 904625697166532789349891648472862232784365385532925920394368876990827593728)))) ∧ (((Valid f 196159429230833773869868419475239575503775068391804502016 ∧ (Valid f 2884564357423824896 ∧ Valid f 2882312557744357376)) ∧ ((Valid f 10633823966279326986112769039852896256 ∧ Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878820466016525215596544) ∧ (Valid f 4119351007002862504956413290126568488514795015779370663936 ∧ Valid f 981566387079955067467697752036310435055426663108445208576))) ∧ (((Valid f 980800139355194049205109294716600431486001137911601299456 ∧ Valid f 3618502788666131107967393420831019243453205599324002906696666793794638708736) ∧ (Valid f 2158138342024900574711025799654624184816093418672105717760 ∧ Valid f 1809251394333065555651433486207972508073781069481989296458806041120824360960)) ∧ ((Valid f 1809251394333065555651051858900432662703779723298470420636713484015202467840 ∧ Valid f 1809251394333065554082159548938978943959421954253341393907029307679739740160) ∧ (Valid f 39784799108190961664 ∧ Valid f 39775827093308309504))))
def RootsLRLRL (f : Nat → Bool) : Prop := RootsLRLRLL f ∧ RootsLRLRLR f
def RootsLRLRRL (f : Nat → Bool) : Prop := (((Valid f 39775791909473091584 ∧ (Valid f 42535295865117307972697617837907247104 ∧ Valid f 2891310961308729344)) ∧ ((Valid f 42535295865117307935813136889742884864 ∧ Valid f 2882338946426077184) ∧ (Valid f 42535295865117307935804129691025014784 ∧ Valid f 39208338356424409088))) ∧ ((Valid f 42535295865117307972130164284858564608 ∧ (Valid f 39199366341541756928 ∧ Valid f 42535295865117307972121157086140694528)) ∧ ((Valid f 42535295865117307935236676137976332288 ∧ Valid f 42535295865117307935227704123093680128) ∧ (Valid f 133499189745056880149688856635597007162669032647290798121690100488888732861311079715086287241216 ∧ Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277540628050504318976)))) ∧ (((Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277252397674621042688 ∧ (Valid f 13538065608009262174737637637845831328087941405369941622784 ∧ Valid f 13535000617110218101687283808566991313810239304582565986304)) ∧ ((Valid f 14474011154664524441481373743013518878679669026996601214652901928114715623424 ∧ Valid f 983874109857313661822764716016648107673727537841264656384) ∧ (Valid f 983862137418588351732421656205959099972765893898864164864 ∧ Valid f 14474011154664524428930235263321889128724806874635569000815428517431013801984))) ∧ (((Valid f 14474011154664524428927170272422845055674453045356728986537726416643638165504 ∧ Valid f 13341918151399841415624475142956741364375239819129832603648) ∧ (Valid f 13341906178961116105534132083146052356674278175187432112128 ∧ Valid f 14474011154664524441288279304864416882526517301575662257516940798719581749248)) ∧ ((Valid f 13338853160500797342574121313677901350097537718342456967168 ∧ Valid f 14474011154664524441285226286404098119566506532107511250940200341874606604288) ∧ (Valid f 14474011154664524441285214313965372809476163472296822243239238697932206112768 ∧ Valid f 787714680809167592619259161316869136260064307658755145728))))
def RootsLRLRRR (f : Nat → Bool) : Prop := (((Valid f 14474011154664524428734087806712468369611644379746479037102726931190904782848 ∧ (Valid f 14474011154664524428734075834273743059521301319935790029401765287248504291328 ∧ Valid f 14474011154664524428731022815813424296561290550467639022825024830403529146368)) ∧ ((Valid f 7161357648868348994820090052554199922990384117392164782080 ∧ Valid f 7237005577332262221134544211819999383316282661769004873411715429158239600640) ∧ (Valid f 7237005577332262221134538225600636728271111131863660369561234607187039354880 ∧ Valid f 7237005577332262221133011716370477346791105747129584866272864378764551782400))) ∧ (((Valid f 7237005577332262221036464497295926348714529884419115387704883814066984845312 ∧ Valid f 9836002323665518592) ∧ (Valid f 9259541573509578752 ∧ Valid f 15901173732024462794326208753711608089228037131777056178176)) ∧ ((Valid f 15705062193279281079483164032580966960886826609735123337216 ∧ Valid f 15705014303524379839121791793338210930082980033965521371136) ∧ (Valid f 57896044618658097727490506807137582947091332667056650533453630528094119919616 ∧ Valid f 3347018151736753325681453605640873704185314328446555389952)))) ∧ (((Valid f 3346970261981852085320081366398117673381467752676953423872 ∧ (Valid f 57896044618658097715132462765595055193289622240116557276752118246805551972352 ∧ Valid f 3150858723236670370477036645267476545040257230635020582912)) ∧ ((Valid f 57896044618658097714936351226849873478446577518985916148410907724763619131392 ∧ Valid f 57896044618658097714936303337094972238085205279743160117607061148994017165312) ∧ (Valid f 12554203470773361527671578846415332832241604377075488129024 ∧ Valid f 48422703202077507584))) ∧ (((Valid f 39199894115176153088 ∧ Valid f 680564733841876926965949108970122641408) ∧ (Valid f 680564733841876926965948546028759154688 ∧ Valid f 680564733841876926963643265969498882048)) ∧ ((Valid f 16477583617332645241176242029298518130916635384108363546624 ∧ Valid f 16477392058313040279730753072327494007701249081029955682304) ∧ (Valid f 231584178474632390863619362072765852711608916567201252421183851057544349876224 ∧ Valid f 15692945903332313420358574187804929494336406992862224318464))))
def RootsLRLRR (f : Nat → Bool) : Prop := RootsLRLRRL f ∧ RootsLRLRRR f
def RootsLRLR (f : Nat → Bool) : Prop := RootsLRLRL f ∧ RootsLRLRR f
def RootsLRL (f : Nat → Bool) : Prop := RootsLRLL f ∧ RootsLRLR f
def RootsLRRLLL (f : Nat → Bool) : Prop := (((Valid f 231584178474632390862834915917785125852236737682678687907819008969376618512384 ∧ (Valid f 231584178474632390862834724358765520890791248725707663784603622666298210648064 ∧ Valid f 13388072606947013302725814422563494816741257313786221559808)) ∧ ((Valid f 13339032752562308133920153154102054588298023701188211376128 ∧ Valid f 231584178474632390860481002767015120565798316648975813001780625677702605570048) ∧ (Valid f 231584178474632390860480811207995515604352827692004788878565239374624197705728 ∧ Valid f 12603434892946681481908146581069906180161028922540082331648))) ∧ ((Valid f 231584178474632390859696365053014788744980648807482224365200397286456466341888 ∧ (Valid f 14540413474168359243488546908495015261214855982129086464000 ∧ Valid f 115792089237316195438111398481394765459427628655931894467956156970386283560960)) ∧ ((Valid f 115792089237316195438111302701884962978704884177446382406348463818847079628800 ∧ Valid f 115792089237316195437719079624394599549018794735185100149666042774763213946880) ∧ (Valid f 115792089237316195436542123049009596905799584218333662696646851128926207475712 ∧ Valid f 633825300851984463696733667336)))) ∧ (((Valid f 633825302622871894772850622472 ∧ (Valid f 215679573588289187772803351252310881252771319732125794486844408201216 ∧ Valid f 215679574190890954369924704580546665880707295677951917155391721439232)) ∧ ((Valid f 215679586242926286312351771145262358439426814594474370526337986199552 ∧ Valid f 215682864396536574652513876747930734411135959888581687423722001006592) ∧ (Valid f 200867255532373784442745261542645325315865670033207810064384 ∧ Valid f 38846776983896060233515008))) ∧ (((Valid f 2535301361607215030920049328128 ∧ Valid f 2535340037788709733314349498368) ∧ (Valid f 38837332250930320943087648 ∧ Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282514234456598394401980416)) ∧ ((Valid f 34175792574734561318320347298712833833643272357706444319152665725155515631914006227196897698775056 ∧ Valid f 34175792574734561318320347298712833833643272357706444319152665725156783263171421342764327606681616) ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282438676592872480078561296 ∧ Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282509512090115524756766736))))
def RootsLRRLLR (f : Nat → Bool) : Prop := (((Valid f 13218873219329986380392622916859946213672957102231476712293531648 ∧ (Valid f 862718348185581233767387635654084582698562432591475482233121032634368 ∧ Valid f 54836760760338043152880345436883643841901005150275622087426048)) ∧ ((Valid f 862731509008163714897744324323620856820277089433994563306442150903808 ∧ Valid f 13215659343241468399841549881711005358498743524231348943205695488) ∧ (Valid f 862718344971705145249407084581049433757707258377897482105351944798208 ∧ Valid f 431365756236561936415596052980488309215454475561247384325294601011200))) ∧ ((Valid f 6609562151699700923811593618736307995180216012218346545128407040 ∧ (Valid f 431359174218332651591427433109202597684169560033198843724749497958400 ∧ Valid f 431365730525553228271751644314539349627587850621413477519517527572480)) ∧ ((Valid f 431365754629623892156605777443970734745026888454458384261410057093120 ∧ Valid f 803469022129495137770981046170581301263462680132831240257536) ∧ (Valid f 155358773736687023062777856 ∧ Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130042549366016084157661184)))) ∧ (((Valid f 136703170298938245273281389194851335334573089430825777276610662900622062527641636448410097344839744 ∧ (Valid f 136703170298938245273281389194851335334573089430825777276610662900627133052671296910679816976465984 ∧ Valid f 136703170298938245273281389194851335334573089430825777276610662900627133129740317911112426863984704)) ∧ ((Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130037826999533214512447552 ∧ Valid f 52862637372965873599366199526844021433994974096925395772822781952) ∧ (Valid f 1725463020050108392060773216130037486759838097685152290619231483985920 ∧ Valid f 26433352467445202084250582559195130000916304211626704233593569280))) ∧ (((Valid f 1725436691977191252764098736644894640634698435572958128217051071774720 ∧ Valid f 1725462917206073559485395581466241648408371597925816663396123190231040) ∧ (Valid f 1725463018443170347801782940609853465901615556824605271712071814217728 ∧ Valid f 3213876088517980551083924184682325205053850720531324961030144)) ∧ ((Valid f 2430247851246791168098304 ∧ Valid f 618982415854707670268248064) ∧ (Valid f 40564819219699552865427321257984 ∧ Valid f 12396212017532818686464))))
def RootsLRRLL (f : Nat → Bool) : Prop := RootsLRRLLL f ∧ RootsLRRLLR f
def RootsLRRLRL (f : Nat → Bool) : Prop := (((Valid f 621399677198126569912008704 ∧ (Valid f 40564821636960896284326965018624 ∧ Valid f 2429657555436432462447104)) ∧ ((Valid f 40565438189128899745206065168384 ∧ Valid f 618981825558897311562596864) ∧ (Valid f 40564819219109257055068615606784 ∧ Valid f 621397906310695493795053568))) ∧ ((Valid f 40564821635190008853250848063488 ∧ (Valid f 2427886668005356345491968 ∧ Valid f 40565438187358012314129948213248)) ∧ ((Valid f 618980054671466235445641728 ∧ Valid f 40564819217338369623992498651648) ∧ (Valid f 40565440604619355733029591973888 ∧ Valid f 621397316014885135089402368)))) ∧ (((Valid f 40564821634599713042892142412288 ∧ (Valid f 40565438186767716503771242562048 ∧ Valid f 826970491026782870550782241771070804322988715675469762866970624)) ∧ ((Valid f 210628801549480553245309353017833260189621811583956902339814621184 ∧ Valid f 13803492697799339941049361197851701397297769775961555969004879640264704) ∧ (Valid f 4218212366179849473471875064259072324914030657684896516931584 ∧ Valid f 211451352960885623892602394863850392796787864241399469422384513024))) ∧ (((Valid f 13803493520350751346120008490893547414430376942014213411571962210156544 ∧ Valid f 826769623771250496766513721081391679490966688100251979086823424) ∧ (Valid f 13803703322181809799890383249464323476619762240837081693004539157807104 ∧ Valid f 210628600682225020871525084497143581064789789556381684556034473984)) ∧ ((Valid f 13803492697598472685516987413583180707618644943939528393787095860117504 ∧ Valid f 211450750359119026771249066628065764860811918415276800875071275008) ∧ (Valid f 13803493519748149579522887137565311629802440966068387288903414896918528 ∧ Valid f 826167022004653375413185485296763743515020861977583431773585408))))
def RootsLRRLRR (f : Nat → Bool) : Prop := (((Valid f 13803703321579208033293261896136087691991826264891255570335991844569088 ∧ (Valid f 210627998080458423750171756261358953128813843730259016008721235968 ∧ Valid f 13803492696995870918919866060254944922990708967993702271118548546879488)) ∧ ((Valid f 13803704144130619438363909189177933709124433430943913012903074414460928 ∧ Valid f 211450549491863494397464798107376085735979896387701583091291127808) ∧ (Valid f 13803493519547282323990513353296790940123316134046359713685631116771328 ∧ Valid f 13803703321378340777760888111867567002312701432869227995118208064421888))) ∧ (((Valid f 105727383852114837123469047878934240643905758585280131461241896960 ∧ Valid f 6901746761882747345085181413297220716259433982833571286182731154718720) ∧ (Valid f 6901851662798276571970368792582608747354126632245005426899019628544000 ∧ Valid f 6901852074073982274505692439103531755920430215271334148182560913489920)) ∧ ((Valid f 6901852073772681391207131762439413863606462227298421086848287256870912 ∧ Valid f 842768298939893003949635271100876773868384493307348399230818451456) ∧ (Valid f 55214813336935380527331241264116156676713927039014416585501941690269696 ∧ Valid f 842562610870227853194366596851344559137234824315340222009196937216)))) ∧ (((Valid f 842716876922476716260818625212209310747076955802743370121385869312 ∧ (Valid f 27606985528597911451471714420204558237246616562886314693323853188300800 ∧ Valid f 51422017416287688817342786954917203280861611528501199376482304)) ∧ ((Valid f 2606746298544044157968384 ∧ Valid f 649037107506338408691456555352064) ∧ (Valid f 189484955125144514207744 ∧ Valid f 649037109886411116057757743054848))) ∧ (((Valid f 2569557662491445701910528 ∧ Valid f 9906089281649723286189252608) ∧ (Valid f 649037109885820820247399037411328 ∧ Valid f 649047010988873759870698586636288)) ∧ ((Valid f 9903672020306304386545491968 ∧ Valid f 649037107468559476828499393650688) ∧ (Valid f 887230667686495005883605820233864401917571327942324494190772224 ∧ Valid f 220855883984327841628874819692027889450757243701708422333302420247937024))))
def RootsLRRLR (f : Nat → Bool) : Prop := RootsLRRLRL f ∧ RootsLRRLRR f
def RootsLRRL (f : Nat → Bool) : Prop := RootsLRRLL f ∧ RootsLRRLR f
def RootsLRRRLL (f : Nat → Bool) : Prop := (((Valid f 887029800430962632101950668122138084484948017352182690274607104 ∧ (Valid f 220855883161776430223804172398986043433624636535655764890735337678045184 ∧ Valid f 64478389025891984808908822105005477318895359909615607704715264)) ∧ ((Valid f 220855883161575562968271798617330891321898319103032454300593533761880064 ∧ Valid f 3370867708557162397417056156000948969305740446521563622289459642368) ∧ (Valid f 220855883971673204530335271272134937973570588206846073757262926669938688 ∧ Valid f 874375163332423083682057716644951428990085668776143196696608768))) ∧ ((Valid f 220859253964805731104777230864578070165862147524583615954600215516807168 ∧ (Valid f 3370867507689906865043274500848837242988307823210973480485543477248 ∧ Valid f 220855883971472337274802897490479785861844270774222763167121122753773568)) ∧ ((Valid f 220859253142254319699706583571536224148729540358530958512033132946915328 ∧ Valid f 3370044956278501794395981459002820110381141770553530913402973585408) ∧ (Valid f 220855883148920925869732250197437939844711663608170105724554040183881728 ∧ Valid f 220859253142053452444174209789881072037003222925907647921891329030750208)))) ∧ (((Valid f 110429627014642060065334607835349649560525648475393505540067389016637440 ∧ (Valid f 1685465993039466378514040311038896216068867013303049507524029972480 ∧ Valid f 110427942017975363150347441148300507408516710100213079146327842635120640)) ∧ ((Valid f 110429627014541626437568420944522073504662489759081850244996487058554880 ∧ Valid f 110429626603265920735033097298001150496096186176055521523712945773608960) ∧ (Valid f 110429627008214307888298646734575597766069162011650675956976740269555712 ∧ Valid f 205688069665150755269371147819668813123446446114004797505929216))) ∧ (((Valid f 2596148432292089546543255923982336 ∧ Valid f 3024675732278007759405056) ∧ (Valid f 2596148432289728363301821101408256 ∧ Valid f 2596148429874237907313997574602752)) ∧ ((Valid f 1042099321701955193688962416883243947735648641468141153692942336 ∧ Valid f 1041295852679825698562341808436338678005155399107573938028281856) ∧ (Valid f 13481002577392667780604992170229959851465487682287804119362815655936 ∧ Valid f 883423533418435982139532021856085978058256595353280496578681911656841216))))
def RootsLRRRLR (f : Nat → Bool) : Prop := (((Valid f 1029243817347883271495777092743779958486238876654202991763521536 ∧ (Valid f 13481001773923645651109865549621512946195757189045443552147150995456 ∧ Valid f 883423533417632513117402526729465369611351325622787254218114695992180736)) ∧ ((Valid f 883423532608539207833000922982937083518310643682090187712154322664947712 ∧ Valid f 219347043041352172622628198203834006815048567787675402771628032) ∧ (Valid f 883423532607735738810871427856316475071405373951596945351587107000287232 ∧ Valid f 883437012569017278798826334286144896594918161434123834048132531787661312))) ∧ ((Valid f 13480179825114007177583925836011280441524567082214123653611894341632 ∧ (Valid f 883423532595683703478929000789751759378846654432680422898216160735526912 ∧ Valid f 883437012568213809776696839159524288148012891703630591687565316123000832)) ∧ ((Valid f 441718506805156565739326016418668166215995763934255687009691144531476480 ∧ Valid f 6740610560483343501641238513723558757445500734877047451684584816640) ∧ (Valid f 441711766818489778079377349670471597607960010433533981434732959005409280 ∧ Valid f 441718506804754831228261268855357861992543129069009065829407536699146240)))) ∧ (((Valid f 441718506798728813562290055322075504146263769309550804602722063566766080 ∧ (Valid f 441718506393780426409024505885501056876290793473955650169458269070819328 ∧ Valid f 822752278660603021077484591278675252493785784456019190023716864)) ∧ ((Valid f 3182875009454140874031104 ∧ Valid f 158459498458805163588671504384) ∧ (Valid f 10384593720243085533549394242043904 ∧ Valid f 3173430276488401583734784))) ∧ (((Valid f 158459356787810677499315093504 ∧ Valid f 10384593720101414539063304885633024) ∧ (Valid f 3031759282002312227323904 ∧ Valid f 10384752176416998334772752683106304)) ∧ ((Valid f 158459347343077711760024797184 ∧ Valid f 10384593720091969806097565595336704) ∧ (Valid f 158458903440628322013374578688 ∧ Valid f 10384593719648067356707818945118208))))
def RootsLRRRL (f : Nat → Bool) : Prop := RootsLRRRLL f ∧ RootsLRRRLR f
def RootsLRRRRL (f : Nat → Bool) : Prop := (((Valid f 2578412099646826286809088 ∧ (Valid f 10384752175963651152417266742591488 ∧ Valid f 158458893995895356274084282368)) ∧ ((Valid f 10384593719638622623742079654821888 ∧ Valid f 10384752175821980157931177386180608) ∧ (Valid f 158458752324900870184727871488 ∧ Valid f 10384593719496951629255990298411008))) ∧ ((Valid f 10384752175812535424965438095884288 ∧ (Valid f 139984046386112763159840142535527767382602843577165595931249318810242184324849556791522053118960336896 ∧ Valid f 139984046386112763159840142535527767382602843577165595931249318810236992027991021963893522622631182336)) ∧ ((Valid f 139984046386112763159840142535527767382602843577165595931249318810242184245621394277257715525416452096 ∧ Valid f 139984046386112763159840142535527767382602843577165595931249318810242184324849552069155570249315188736) ∧ (Valid f 139984046386112763159840142535527767382602843577165595931249318810242184324849481233658327204636983296 ∧ Valid f 139984046386112763159840142535527767382602843577165595931249318810242184324849254560067149461666725888)))) ∧ (((Valid f 1083076241830559445715282450237943594099964817809602370993127424 ∧ (Valid f 53920973196667021630799194372565314608543183765492966998992543023104 ∧ Valid f 3533694130636631024908636466650035557708229062646158328065249187907764224)) ∧ ((Valid f 1079862365742041465208800016450322515177991848367333508334485504 ∧ Valid f 53920924988525693861090928113702544373665108099403153515207483981824) ∧ (Valid f 3533694130588422883580866758383776694937994184570492238251765402848722944 ∧ Valid f 1031654224414271756942541153680087637102325758553849723275444224))) ∧ (((Valid f 3533748050478543308771938111862866810014659133654292913409162024398618624 ∧ Valid f 3533694130585209007492348777877294261150373105648519268809496540190081024) ∧ (Valid f 53920770722473444998024476085341679622055265967915750367095295049728 ∧ Valid f 3533694130434156831332003691931748334073242574728360750848617290659790848)) ∧ ((Valid f 877388172165408690490512792815336027260194271150701611086512128 ∧ Valid f 3533748050324277256523075045410838449149907523812161426006013912209686528) ∧ (Valid f 53920767508597356480043969602907892000976343994946308098232636407808 ∧ Valid f 3533694130430942955243485711425265900285621495806387781406348428001148928))))
def RootsLRRRRR (f : Nat → Bool) : Prop := (((Valid f 3533748050276069115195305337144579586379672645736495336192530127150645248 ∧ (Valid f 53920719300456028710335703344045121766098268328856494614447577366528 ∧ Valid f 3533694130382734813915716003159007037515386617730721691592864642942107648)) ∧ ((Valid f 3533748050272855239106787356638097152592051566814522366750261264492003328 ∧ Valid f 1766874025677965740468673401154389056216466957315707874007283456236584960) ∧ (Valid f 26960899581410885375900433771285587513683581624634158325616449945600 ∧ Valid f 1766847065731298589828878734161602781784323943312821051707450714132316160))) ∧ (((Valid f 1766874025676358802424414410901147839322656417854721389286149024907264000 ∧ Valid f 1766874025652254731760529556768018407937538978816888344379407132377743360) ∧ (Valid f 1766874025575121705636098023542004227505163173895822600677833076283277312 ∧ Valid f 911609524755948147353852927136772179760435669561003244295129399296)) ∧ ((Valid f 14134777377180453558335934010837261421556834775993073525701538278314868736 ∧ Valid f 858953378921669554005072319256525208586120407606909875560021753856) ∧ (Valid f 14134777416672562934044879022556521802933246895578734300907454998681485312 ∧ Valid f 898445488297378499016791579637901620705706068382115792280388370432)))) ∧ (((Valid f 14134776574174229585587385439390706295158033329550256842695751856241508352 ∧ (Valid f 14134777364016417099766285673775913922686275721263472346814086263573839872 ∧ Valid f 13164036458569648337239753460458804039900572551296307040379469824)) ∧ ((Valid f 667327642723085663143460864 ∧ Valid f 166153500130770720279144512280854528) ∧ (Valid f 657656236166168629747908608 ∧ Valid f 166153500130770129983334153577299968))) ∧ (((Valid f 166153499511800700636454374833389568 ∧ Valid f 227079829777581966191170189938175912332942864732808243991212457984) ∧ (Valid f 56539106089363544987133112819107527077314532395172480591601419923954335744 ∧ Valid f 16455246440467592796047758417188027635681816916434769050781876224)) ∧ ((Valid f 56539106089363344119877580446036708178405969690376308300951944643041296384 ∧ Valid f 3593782154056769528440237137450515045527620445819112644402466521088) ∧ (Valid f 56539106296697119209605074130633644079540696022997199661432482705879072768 ∧ Valid f 223788820662939554107573875419414191263506535986265831832706613248))))
def RootsLRRRR (f : Nat → Bool) : Prop := RootsLRRRRL f ∧ RootsLRRRRR f
def RootsLRRR (f : Nat → Bool) : Prop := RootsLRRRL f ∧ RootsLRRRR f
def RootsLRR (f : Nat → Bool) : Prop := RootsLRRL f ∧ RootsLRRR f
def RootsLR (f : Nat → Bool) : Prop := RootsLRL f ∧ RootsLRR f
def RootsL (f : Nat → Bool) : Prop := RootsLL f ∧ RootsLR f
def RootsRLLLLL (f : Nat → Bool) : Prop := (((Valid f 56539109456065869266320675068174474589653665589850061677905820335208398848 ∧ (Valid f 3383157570719655155045114705929527160830359398002739169462035939328 ∧ Valid f 56539106086072535872490700735511212558552811325736151845059007765448491008)) ∧ ((Valid f 1805118599814990794431250226561220765258988473730086595302071992320 ∧ Valid f 28269554841572648654695788256244701441829736286335719422345183098201702400) ∧ (Valid f 28269553156576082391408567276448479875733590506676850651246514453778268160 ∧ Valid f 28269554736260457419766367745218895130790075290103281659483183268442931200))) ∧ ((Valid f 28269554839927244531002348400981953631903157104015641194398714659405299712 ∧ (Valid f 52656145834278593348959013841835216159602290205185228161517879296 ∧ Valid f 783386292293521140032208896)) ∧ ((Valid f 40387796142868772903406534656 ∧ Valid f 664613998666172822188507636774731776) ∧ (Valid f 773714885736604106642948096 ∧ Valid f 266572541755057508324242778555336952388504471334136829258892312576)))) ∧ (((Valid f 13743254866215734993573440383700037588197111210873155910084000219136 ∧ (Valid f 226156424554914726827077176335026410216140190178618226242435263297650425856 ∧ Valid f 263281532640415096242787335575634171140655571541768659804960587776)) ∧ ((Valid f 113078219045417205941147974804759815168635596673709383890832659039828049920 ∧ Valid f 113078212305430940887999090885574928904251013555073908806437984462134312960) ∧ (Valid f 113078218940105316007101852854410672975488249645464919041031993483725897728 ∧ Valid f 210624583337114373395836055367340864638409160820740912646071517184))) ∧ (((Valid f 159268723179309705992490450944 ∧ Valid f 2658455992382229896588644925963239424) ∧ (Valid f 812398150781030805436104704 ∧ Valid f 2658456150799869298889651979460542464)) ∧ ((Valid f 159230037553082037858933407744 ∧ Valid f 2658455992343544270360976792406196224) ∧ (Valid f 2658456150683812420206647578688749568 ∧ Valid f 159113980674399033458161614848))))
def RootsRLLLLR (f : Nat → Bool) : Prop := (((Valid f 2658455992227496836410938130891276288 ∧ (Valid f 2658455992227487391677972391634403328 ∧ Valid f 159075304492904331063861444608)) ∧ ((Valid f 2658456150645126793978979445131706368 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615420669938962518977415882573280345849856) ∧ (Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958303888566419897470980980736 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958284550475672546273830895616))) ∧ ((Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958226522036331044073444999168 ∧ (Valid f 54196338099931242204416064996708896232111388470507586379249786814464 ∧ Valid f 276447979506051133062585906593819567162304669832428982628236918784)) ∧ ((Valid f 904625697442977542376610935462409102773306640037416531984703792104387641344 ∧ Valid f 276444765629962615093452804211282563885565913182037378133628289024) ∧ (Valid f 54183177277348761074059376327172622110396731627988505305928668545024 ∧ Valid f 904625751349706840219320876459199523352109183271843490140780115404819267584)))) ∧ (((Valid f 54183174063472672556090243224790085107119992871338113701434059915264 ∧ (Valid f 904625697429813505918041287136587330854495515046020932815231114288660742144 ∧ Valid f 54143685167973052129047657066791245698277145967213299389208301928448)) ∧ ((Valid f 904625751310214730843611931447480262970732771152257829365574198684452651008 ∧ Valid f 54143681954096963611078523964408708695000407210562907784713693298688) ∧ (Valid f 904625697390324610418420860094001172855656106203174028690416802062902755328 ∧ Valid f 904625697390321396542332342124868070473119102926435272040025197568294125568))) ∧ (((Valid f 904625751297053908261130801090791593434458649437600986846493125363334381568 ∧ Valid f 54130521131514482480721835294872434573285750368043826711392575029248) ∧ (Valid f 904625751297050694385042283121658491051921646160862230196101520868725751808 ∧ Valid f 904625697377160573959851211768179400936844981211778429520944124247175856128)) ∧ ((Valid f 452312875786749336945546708086413208052046767137350306136467271202950348800 ∧ Valid f 452312875786747730007502449101846656860778265498980927811271468955646033920) ∧ (Valid f 452312875780167318716261883923502322092641204641652506551730932295086899200 ∧ Valid f 452312875760421264028407411417642691901952998581859676164127973934903590912))))
def RootsRLLLL (f : Nat → Bool) : Prop := RootsRLLLLL f ∧ RootsRLLLLR f
def RootsRLLLRL (f : Nat → Bool) : Prop := (((Valid f 1237940039285380274899124224 ∧ (Valid f 421249166674228746791672110734681729275580381602196445017243910144 ∧ Valid f 10633823968755207061801217032175222784)) ∧ ((Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540679703324797553667104309248 ∧ Valid f 17692465000317607365250228650856632629574376027292250690724244226048) ∧ (Valid f 4215782675856929880001031045711931993765769287753231609899136319488 ∧ Valid f 4212504522246641539838925443043556022056623993645914712515121512448))) ∧ ((Valid f 14325762676038419803001161703344293496379698446205946290312990162944 ∧ (Valid f 14322484522428131462839056100675917524670553152098629392928975355904 ∧ Valid f 3618502802988602773910370672438348885393865816171000600707728630833578246144)) ∧ ((Valid f 14322471666923777390962523691145769511563598125497062974950540836864 ∧ Valid f 845802197967453977589858495531216888861946412559610312103867449344) ∧ (Valid f 3618502789511920449449693187189151280249165180362393861168709550008470339584 ∧ Valid f 845789342463099905713326086001068875754991385958043894125432930304)))) ∧ (((Valid f 3618502789508642295839404847027045677580789208653248567061392652624455532544 ∧ (Valid f 842511188852811565551220483332692904045846091850726996741418123264 ∧ Valid f 1809251403602199152635827312203628096484563627715727608553647173719822434304)) ∧ ((Valid f 58145549037502136705587991034846537444069954548028178051286448472064 ∧ Valid f 58132436423060983344939568624173033557233373371598910461750389243904) ∧ (Valid f 14474011212796909428989940183336739763044826723235163166035307413368800804864 ∧ Valid f 58132385001043567057433438986052441504805553265192644789836651167744))) ∧ (((Valid f 4225707125218273403942778203594231013998946413442834138449957617664 ∧ Valid f 4225655703200857116436648565473638961571126307036568466536219541504) ∧ (Valid f 14474011158877067516706076881691526931792520293164155031449963500532309950464 ∧ Valid f 4212543088759703755788226154800135074734545130607300877000160313344)) ∧ ((Valid f 14474011158877016094688660594185397293671928240736334925043697828618571874304 ∧ Valid f 42244703840613601883080097792) ∧ (Valid f 68295021147059335573599840952860275358803469367256098648420668932096 ∧ Valid f 68242570689294722131006151310166259811457144661539028290276432019456))))
def RootsRLLLRR (f : Nat → Bool) : Prop := (((Valid f 57896044686900462713010549484594835865653432475464303839284616096750078263296 ∧ (Valid f 68242365001225056980981632757683891601745864235913965602621479714816 ∧ Valid f 14375333500827721135021080149968833680342303364158157883696367009792)) ∧ ((Valid f 57896044633033225524543548488609764705456006344349462541903745690170013253632 ∧ Valid f 14375127812758055984996561597486465470631022938533095196041414705152) ∧ (Valid f 57896044632980775066778935046016075062761990797003137836186675332025776340992 ∧ Valid f 14322677354993442542402871954792449923284698232816024837897177792512))) ∧ ((Valid f 57896044632980569378709269895991556510279622587291857410561612644370824036352 ∧ (Valid f 53919893334301279589334030174039261347432745170109673637394308399104 ∧ Valid f 198689376305303534129899372544)) ∧ ((Valid f 680564734000954639826559809446423298048 ∧ Valid f 159077712899810594591476809728) ∧ (Valid f 680564734000952221974920580196663820288 ∧ Valid f 680564734000335669806917119317563670528)))) ∧ (((Valid f 67610491251213713862986377047578223385138020912585095464579512664064 ∧ (Valid f 231584178542033080267297230107064430908680324690626480503199416008516959207424 ∧ Valid f 67400689420155260092611618476802161195752722089716814032002565013504)) ∧ ((Valid f 231584178542032257515018569506966356698750851851781358800699165257897149988864 ∧ Valid f 57501334003310884540084320599875334721369213456632631534785468039168) ∧ (Valid f 57290709419973770169611487819169799693138792931264099351588711170048 ∧ Valid f 231584178528763731517059024583126759420537850218445698482730227990473776037888))) ∧ (((Valid f 54131340669917054568673946988659686723571940069247626013959381843968 ∧ Valid f 231584178528762908764780363983028685210608377379600576780229977239853966819328) ∧ (Valid f 231584178528553106933721910212653926639832315190215277957361695807277019168768 ∧ Valid f 115792089299766795759164727022063837011982190368371601295949615376685376471040)) ∧ ((Valid f 62450600335593742014837430796043108620934722089208314388428179374080 ∧ Valid f 115792089299766384383025396722014799907017453948949040444699490001375471861760) ∧ (Valid f 115792089299661483467496169836827420621629422854256391033265349285086998036480 ∧ Valid f 115792089293026809092377067074858584877558185618166000023030755276065406451712))))
def RootsRLLLR (f : Nat → Bool) : Prop := RootsRLLLRL f ∧ RootsRLLLRR f
def RootsRLLL (f : Nat → Bool) : Prop := RootsRLLLL f ∧ RootsRLLLR f
def RootsRLLRLL (f : Nat → Bool) : Prop := (((Valid f 316912650057057350374175801344 ∧ (Valid f 107839786668602559178668060348078522694548577690162289924414440996864 ∧ Valid f 13310331302396408715715383656448)) ∧ ((Valid f 165428403329783936895319768301568 ∧ Valid f 3169126500718147456331434426368) ∧ (Valid f 3169126500570573503776117751808 ∧ Valid f 173034306931153313304299987533824))) ∧ ((Valid f 41549149898380560978156692611006464 ∧ (Valid f 10775030102087523865311653658624 ∧ Valid f 10775030101939949912756336984064)) ∧ ((Valid f 41701267970407948506336296995651584 ∧ Valid f 162893102129475052044916038303744) ∧ (Valid f 162893102129327478092360721629184 ∧ Valid f 41539008693578882716897308661776384)))) ∧ (((Valid f 36695977855841144185773134324833391052745039826692497979801421430190766038273046079975543094264329192603648 ∧ (Valid f 4529271040081307485504058534619297953171040262986816176825406521868288 ∧ Valid f 56292368641010535891264727501696988846554357554264715340544338200363008)) ∧ ((Valid f 14135854916093760662258166686546828911846816660781853287872093754750926848 ∧ Valid f 1078397866736242405669774049591471542331147108230441742799856686071808) ∧ (Valid f 1078397866686025591798372616579432450291115255563353163401391870312448 ∧ Valid f 58880523521056997311552760950050873391223523418828610298730284784287744))) ∧ (((Valid f 14138443070973807123678454719995182796391485826646417182830279701334851584 ∧ Valid f 3666552746782703825957807497945356087000312972794336700985803269996544) ∧ (Valid f 3666552746732487012086406064933316994960281120127248121587338454237184 ∧ Valid f 14190206168574736352084215388962260487284869143937695081993998633013346304)) ∧ ((Valid f 55429650347711932231718476465023046980383630264072235864704734948491264 ∧ Valid f 55429650347661715417847075032011007888343598411405147285306270132731904) ∧ (Valid f 14134992197800462058598620435510154969980645933491660808396254151499055104 ∧ Valid f 14134992197800411841784749034077142930888605901638993719816855686683295744))))
def RootsRLLRLR (f : Nat → Bool) : Prop := (((Valid f 7097367719807433938191807116478044559388385737505336223639268499635830784 ∧ (Valid f 862718293348820473429344482784628181558923922721754778198308934385664 ∧ Valid f 692771053024727367917948301737984)) ∧ ((Valid f 166197233418822358027327518795628544 ∧ Valid f 43733945708464210161994966237184) ∧ (Valid f 43733945707873914351773699538944 ∧ Valid f 166805705706931908140045936334209024))) ∧ ((Valid f 652206233818014322880412504817664 ∧ (Valid f 652206233817424027070191238119424 ∧ Valid f 166156668599615644982289982998708224)) ∧ ((Valid f 166156668599615054686479761732009984 ∧ Valid f 3169126501160869314237902618624) ∧ (Valid f 235737773657565194364568379920899650610283190830694765774769968019144704 ∧ Valid f 56553987963468565699832176216101427342611332403741049055900967634221400064)))) ∧ (((Valid f 14881890560468020422188566112477581393390349046557671383792041961979904 ∧ (Valid f 14881890560267153166702960380429425025230221635889317066198182698942464 ∧ Valid f 56761040353872282613455218891969738106184865672906160652555843360935378944)) ∧ ((Valid f 221934280964184934045231241980788344966923618211669268038667768675958784 ∧ Valid f 221934280963984066789745636248740188598763490801000913721073909412921344) ∧ (Valid f 56540184470775185439512839078161316036967972831122023558164865434878214144 ∧ Valid f 56540184470774984572257353472429267880599812703711355203847271575615176704))) ∧ (((Valid f 1078397866886892847365822440318119381870649016863819330095983355756544 ∧ Valid f 3450873173395281893717377931138512726235695690887019112793235737542656) ∧ (Valid f 2647488278576657105025864644427776 ∧ Valid f 51339849311604474002051302424576)) ∧ ((Valid f 2606923459371714947419404964462592 ∧ Valid f 10775030104301133154706555666432) ∧ (Valid f 900893577829505779378592976147847978590258818023615770028558240087801856 ∧ Valid f 226173894337073507801249024320869958746594455669665032930533348904896823296))))
def RootsRLLRL (f : Nat → Bool) : Prop := RootsRLLRLL f ∧ RootsRLLRLR f
def RootsRLLRRL (f : Nat → Bool) : Prop := (((Valid f 17470045441117083609073720914159701722687450887067392464646535859142656 ∧ (Valid f 17470045440313614587131297985967076250046941244393975194271098806992896 ∧ Valid f 887090085136728120825852959561064908731527181380536098415124588057853952)) ∧ ((Valid f 887090085135924651803910536632872283258886671737862681144749151005704192 ∧ Valid f 226160090844380730142696284304283175676735724033021953258919915252866875392) ∧ (Valid f 3666552747535956034391281399184006391315304601314303580837446777044992 ∧ Valid f 113530276531531780755919174840199604848404367364196698032007645897278095360))) ∧ ((Valid f 13803492693581127574869511724554050904942782763548076451172942950170624 ∧ (Valid f 10435299741078784433123059809910784 ∧ Valid f 2668881150106118149138488747012128768)) ∧ ((Valid f 2668881150106108704405525206744956928 ∧ Valid f 10425158536286403330876825474695168) ∧ (Valid f 2658496556389048493881429953376944128 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449075639179362865771444507305312256)))) ∧ (((Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449075639179358143404962737171726336 ∧ (Valid f 2348542582773833227889480596789337027375682548908319870707290971532209025119847643394446992867638546536595456 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026443883342320828038142915110487719936)) ∧ ((Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449074371528762637542044110113734656 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449070568576961952853839620004118528) ∧ (Valid f 3550948495426958944723699871692613519470777891386708288618684298815340544 ∧ Valid f 3550948495423745068635930179979843017580215852816014619537182550606741504))) ∧ (((Valid f 904642951532402967032205425250581056591487565297952376930637846958051426304 ∧ Valid f 904642951532399753156117655558868286089597003259381683261556345209842827264) ∧ (Valid f 17254365870190285557853159045089910109930384269821109281535733692104704 ∧ Valid f 3548360340543698607215642146531489133035546686951450724578996604022816768)) ∧ ((Valid f 904640363377519706694697367525419932205052334093517119366598159263258902528 ∧ Valid f 14666210990143824137565125596736025565261218405257214323349787108179968) ∧ (Valid f 908173194788786340409478302874135755110416307537217529653603478098524766208 ∧ Valid f 908173194788783126533390533182422984608525745498646835984521976350316167168))))
def RootsRLLRRR (f : Nat → Bool) : Prop := (((Valid f 3547497622253563662830730782599788429038672623534973832247166874165444608 ∧ (Valid f 904639500659229571750312456161488231501055460030100642474266329533401530368 ∧ Valid f 454095655936473332819710159554137116151114495849134738459155389862306119680)) ∧ ((Valid f 454095655936471725881666274708280730900169214829849391624614638988201820160 ∧ Valid f 1782807353206944446386373508369132810425678392293460548477234250126458880) ∧ (Valid f 452328808871694948490127236197813354346434072095576294869486815579744501760 ∧ Valid f 454095224577326658409473819026314880548170777798141153178448724123273134080))) ∧ (((Valid f 454093930499886635178763675009590703605898443215208871230969631149981171712 ∧ Valid f 55213970774324510299478046898216203619771131054192305804691771800682496) ∧ (Valid f 3408078638713594745923886567653376 ∧ Valid f 811930209446180931667434496065536)) ∧ ((Valid f 2759041531396741292366370619523072 ∧ Valid f 1159709065834151921407396320983236433057175404480005265847152898480275456) ∧ (Valid f 3618779074199576066743209029092108897589830454257309822019835850045119266816 ∧ Valid f 276285533457815260969819492816112871882162756862373410736612140516376576)))) ∧ (((Valid f 276285533444959756618740725965030864319914602579598734410605147681980416 ∧ (Valid f 3619441641848867960866802765654887492033265760718638179129131452370603999232 ∧ Valid f 938853182736853880212477288743625307755221063907955843706207473166712832)) ∧ ((Valid f 3618558218316478768702014110059869286464528499916737772597694904619805704192 ∧ Valid f 55429650360517219774900460576501746580208416290323988595666715202813952) ∧ (Valid f 1809858748011589550858769431815407733140116813213863597419166311101602201600 ∧ Valid f 220855883097298041197912187592864814479084524216769223218767087202729984))) ∧ (((Valid f 42536107161501453999738819003394555904 ∧ Valid f 11036166125738080896882126752841728) ∧ (Valid f 42546329495941845557359905062317457408 ∧ Valid f 42546329495941694441632488418042707968)) ∧ ((Valid f 11033630824537624438114317718519808 ∧ Valid f 42535944902224775902102879254031106048) ∧ (Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107306759232780014474132221398614016 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107306759232704456610423899261239296))))
def RootsRLLRR (f : Nat → Bool) : Prop := RootsRLLRRL f ∧ RootsRLLRRR f
def RootsRLLR (f : Nat → Bool) : Prop := RootsRLLRL f ∧ RootsRLLRR f
def RootsRLL (f : Nat → Bool) : Prop := RootsRLLL f ∧ RootsRLLR f
def RootsRLRLLL (f : Nat → Bool) : Prop := (((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344401839658826674126048013236849099145216 ∧ (Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107305491582179786244748316881453056 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423102114462374245186845619317255438336)) ∧ ((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107225629594365407792454024579514368 ∧ Valid f 14477820918647952819157037111321965399708501095357708558310647714360678416384) ∧ (Valid f 3809763983479813228080272924794260836707929355918763874250762742266855424 ∧ Valid f 3809763983428391210675957857389932806458936738787665168946734770929270784))) ∧ ((Valid f 14474287224518396050497882488941892577433552052150106932184901523357485236224 ∧ (Valid f 276069853923044568925650544721438561758886148317137748504571739073675264 ∧ Valid f 3755412730998837538254224222378829261269876872762922080128857864004435968)) ∧ ((Valid f 3755412730947415520849909154974501231020884255631823374824829892666851328 ∧ Valid f 14477765704677229916664153920963884526291836403689211905714007463537617666048) ∧ (Valid f 14477765704677178494646749605896480198261587411072080807008703435566280081408 ∧ Valid f 3754550012705488717792767499309059389794245070291012572306483947868520448)))) ∧ (((Valid f 221718601442068879099601842306006986320833665161295954382666860811255808 ∧ (Valid f 14474232010547673148004999298583811704016887360481610279588261272534424485888 ∧ Valid f 7239021318624697444018062370271429195969058002218360121237266679911048806400)) ∧ ((Valid f 7239021318624671733009360212737727031953933505909794571884614665925380014080 ∧ Valid f 2015741292435230044881793539141462518036922908899674666416190116174233600) ∧ (Valid f 7239020887265550769607831641909894311033320186317124166483355492952980848640 ∧ Valid f 7237254471559919059688485059081392784831583480614559308174393584409452216320))) ∧ (((Valid f 7238993711639310281762918617558686595245601160075546245586294540513849638912 ∧ Valid f 883423532389192164791648750371459257916338096867076892875068348810919936) ∧ (Valid f 170154164202615568800758770694195511296 ∧ Valid f 12980742146941531981274292898758656)) ∧ ((Valid f 2758407706701090087604878250606592 ∧ Valid f 2606289634673702559425273865961472) ∧ (Valid f 170143779608899103608411517016124424192 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413406757440271754965850029591363584))))
def RootsRLRLLR (f : Nat → Bool) : Prop := (((Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413406757439969523511016741041864704 ∧ (Valid f 150306725297525326584926758194517569752043683130132471725266622178061377607342815027205655889122268540393488384 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413401686837870842048314411522719744)) ∧ ((Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413325627801857148284224609330397184 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692408214460581736927337389902006321152) ∧ (Valid f 4472331632925973403922872554024883641007987427089252470949513179940519936 ∧ Valid f 4472331632720285334305612284407571520012016958564857649733401294590181376))) ∧ ((Valid f 4420568535325044175517111885057805950114604109797974571785794248262025216 ∧ (Valid f 4420568535119356105899851615440493829118633641273579750569682362911686656 ∧ Valid f 4417117662151648893671284992778726464212076899910336540496298583718363136)) ∧ ((Valid f 57896983256161261228460631521626875661123349381985095639462282192848569761792 ∧ Valid f 57896928042190692592019997194335246816067549441926441118353045090137697943552) ∧ (Valid f 28950701912348293136318050371513140704023320143875147583436039950749631774720 ∧ Valid f 28950701912348190292283241741378332047962822158640885386025431894806956605440)))) ∧ (((Valid f 2679603019244280425328064583989770219235826637305797152637991570133483520 ∧ (Valid f 28950700186911706438677127458067001164280368880270203764420395202917359943680 ∧ Valid f 28950674305362905974062924577732517625434922188611558125470813343451520696320)) ∧ ((Valid f 28948935065283514751988491019255223815020904509150571188058912387347123273728 ∧ Valid f 3533694129556768659166595001485837031665352387468307571500273395243679744) ∧ (Valid f 13670344072861225865740447366774784 ∧ Valid f 680578363621130580849274107416400625664))) ∧ (((Valid f 13629779256071774164121811213615104 ∧ Valid f 13629779253653922525455502817624064) ∧ (Valid f 680577755148842471299161388998862045184 ∧ Valid f 13021306967962224051403393675034624)) ∧ ((Valid f 13021306965544372412737085279043584 ∧ Valid f 680577714584025681847459770362708885504) ∧ (Valid f 680577714584023263995821104054312894464 ∧ Valid f 12980742148754920711118449125883904))))
def RootsRLRLL (f : Nat → Bool) : Prop := RootsRLRLLL f ∧ RootsRLRLLR f
def RootsRLRLRL (f : Nat → Bool) : Prop := (((Valid f 680575808037520520738800690062738587648 ∧ (Valid f 11074195646011663690704457551577088 ∧ Valid f 11074195643593812052038149155586048)) ∧ ((Valid f 680575767472703731287099071426585427968 ∧ Valid f 680575767472701313435460405118189436928) ∧ (Valid f 11033630826804360350419513002426368 ∧ Valid f 680575159000415621736986353009046847488))) ∧ ((Valid f 680575159000413203885347686700650856448 ∧ (Valid f 10425158538694810237701095463845888 ∧ Valid f 680575118435596414433646068064497696768)) ∧ ((Valid f 4651777037736839992731025451174715154952047447242840538179541326840725504 ∧ Valid f 231588816448177434106007126173315265867644016476510426578680237232104652406784) ∧ (Valid f 4637973545866011143816758960527645695325820481789867697886006210067431424 ∧ Valid f 4637973545043258865347717882058397211341938607692288413021558668666077184)))) ∧ (((Valid f 231588609395787030389093503130639397556880442943241261467083582356377938427904 ∧ (Valid f 4430921155462294230193716284659334931752287212624756101231130483353452544 ∧ Valid f 4430921154639541951724675206190086447768405338527176816366682941952098304)) ∧ ((Valid f 231588595592295159560244588864148750487420816716275808494243288821261165133824 ∧ Valid f 231588595592294336807966119823070281238936832834401710914958424373719763779584) ∧ (Valid f 4417117662768713102810408715543016988142178373074203976073147825178804224 ∧ Valid f 231587946828137738494969909394076618962437007636779933109974286754052453695488))) ∧ (((Valid f 3768353506170400106599979721880740488316980751296398991935528157868720128 ∧ Valid f 3768353505347647828130938643411492004333098877198819707071080616467365888) ∧ (Valid f 231587933024645867666120995127585971892977381409814480137133993218935680401408 ∧ Valid f 231587933024645044913842526086507502644493397527940382557849128771394279047168)) ∧ ((Valid f 3754550013476818979216672152764422544706871911745846866777545499694071808 ∧ Valid f 231587725972255463949207372084910103582213807876545315025537338343208966422528) ∧ (Valid f 231587725972254641196928903043831634333729823994671217446252473895667565068288 ∧ Valid f 3547497623073102065593629476896111781133338642580735270122669772980092928))))
def RootsRLRLRR (f : Nat → Bool) : Prop := (((Valid f 231587712168762770368079988777340987264270197767705764473412180360550791774208 ∧ (Valid f 115796181972900253604036264120424776871658927510887306762651203779743679774720 ∧ Valid f 4092735584058180465374892708173136442590241935939617517595943025686609920)) ∧ ((Valid f 115796175071153906813472572466640218712687122456467531486588624788414592450560 ∧ Valid f 115796071544958704955015760945302284557305335689832948930790297350551235461120) ∧ (Valid f 115795740261134059007953964077020895260083618036602284752235649549388493094912 ∧ Valid f 14134776518227074636666380005943348126661409549873230286001093580974718976))) ∧ (((Valid f 2404907604760405225358828131112281116032698930082119547604265954848982041723132880213523338372208648239399829504 ∧ Valid f 296830522562341904575112337460931006816062683772259365289009690646042116096) ∧ (Valid f 3689176886936839817375043538887334557204831765773447764882493597127872086016 ∧ Valid f 70674098273999719503092669450147375155259445982145610380711256607284002816)) ∧ ((Valid f 70674098270708710389216505136270381219323918485755293241253466441678585856 ∧ Valid f 1964733936035208879054331150753496830997309030587458594592764360481287700480) ∧ (Valid f 56539106072908298546665520023773392506645638199492921144004374323898875904 ∧ Valid f 45401443731028532783870659902700519424)))) ∧ (((Valid f 2866147865949910477176502107320090624 ∧ (Valid f 2866147865911224850957841172984233984 ∧ Valid f 42742987739497386664290713915730427904)) ∧ ((Valid f 42742987739458701038072052981394571264 ∧ Valid f 45359905356198939789070084065657356288) ∧ (Valid f 45359905356160254162851423131321499648 ∧ Valid f 2824609491081631856157265335941070848))) ∧ (((Valid f 42701449364629108043271477144351408128 ∧ Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892219984310231864059347661074921947136) ∧ (Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892219984310212521246238330607754018816 ∧ Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892219983042581263831122763177846112256)) ∧ ((Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166870952336377673210092891251710063804416 ∧ Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166890890756314446948186448357614268973056) ∧ (Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892199215122797724748838042689232437248 ∧ Valid f 15449310734422192577876353346496079502395519194280412169815324624102667321344))))
def RootsRLRLR (f : Nat → Bool) : Prop := RootsRLRLRL f ∧ RootsRLRLRR f
def RootsRLRL (f : Nat → Bool) : Prop := RootsRLRLL f ∧ RootsRLRLR f
def RootsRLRRLL (f : Nat → Bool) : Prop := (((Valid f 975299579770832186388549868747330774197229915115203551808195262020314988544 ∧ (Valid f 14544685037255659801132770017197437000008564133134395881624299727285213200384 ∧ Valid f 70673882604299409644966539448688271810274853969187263617170365202860867584)) ∧ ((Valid f 15435175957917129539698256614827375907729358127145269105075420413399115235328 ∧ Valid f 15435175957903965503242751957571867931985616017159707836517589252736693567488) ∧ (Valid f 961164803252605111754948479823119203787326737994499218510459890654341234688 ∧ Valid f 14530550260750596762954673285528733405342403065999252816884395516581661114368))) ∧ ((Valid f 7752925351613279130851030972100787716495319519704457692349302028383174000640 ∧ (Valid f 7752925351606697112623278643473033728623448464711677058070386448051963166720 ∧ Valid f 7752924920254132456442326752969412213039587088537297240883761069847593615360)) ∧ ((Valid f 515919774281016916879376904598659364524303825129072749066821767010787000320 ∧ Valid f 7300612503030012742479239307451466465301841989131449548253789579974446940160) ∧ (Valid f 7745857963354165593534230277638681931290367931144105525700434342700187123712 ∧ Valid f 170847335833229968289203480013677002752)))) ∧ (((Valid f 1144916897976393045582236744808338309123076341392603558331750731415086432256 ∧ (Valid f 59026826740116263682731062869146348887631448803037880626395569885761310294016 ∧ Valid f 1130785572331339366227464082180326099509182695772084691860055463066857373696)) ∧ ((Valid f 1130782121510822116779848958151353974838291686377046154367052437431900962816 ∧ Valid f 58136335819467957980621080928771917955654396919012568671502280360309829926912) ∧ (Valid f 240291200862516414669867017776923042861239802351734199473762911980420595712 ∧ Valid f 58122201043002387051818693142114933621369612263997011267537582066326644457472))) ∧ (((Valid f 226159875217462735315094355148910833247346156731215333002067643632191537152 ∧ Valid f 904625697166532776746648320380374280106330211191886738304069989182382014464) ∧ (Valid f 683389383897739080460010652761134727168 ∧ Valid f 683389343333538843176312495004081717248)) ∧ ((Valid f 2824650056481123552904128035047866368 ∧ Valid f 683223230398884935995540367016049246208) ∧ (Valid f 1187335031023767850607550790010965796686974080918360280630829692317088088064 ∧ Valid f 232714974399583250399202855287363008110720463927499468552886106309701983535104))))
def RootsRLRRLR (f : Nat → Bool) : Prop := (((Valid f 1130795925161484135397999643383028459547835460856130664772036516384346210304 ∧ (Valid f 232545357081364525503562858727291687933201025473399409132906432114377892036608 ∧ Valid f 232545343278082456505772398231175799434517461435819254982934420011838066393088)) ∧ ((Valid f 961178606942759239758003083311708282028397006756071244792362321060254711808 ∧ Valid f 961178606732134656469928567223580670128523246987090947867063750461508026368) ∧ (Valid f 232488817975502241788353307580663750596061886853337179517047638938445150158848 ∧ Valid f 116838069601411345737272604492537432113399041136134307579990029867557521981440))) ∧ ((Valid f 116838062699770311238377374244479487864057259117344230505004023816287609159680 ∧ (Valid f 1045980364200462605370176670547442287812726902812638635932994970898703319040 ∧ Valid f 116809800048480203879667828919223463444829471826103192772060633279591151042560)) ∧ ((Valid f 116724991389370841431847830639187803356069752599053163062070796181929105293312 ∧ Valid f 53169119833872514995299503713315454976) ∧ (Valid f 615656346818663737691860001564743965704370926101022604186692084441339402679760908717294055383309825957058706407424 ∧ Valid f 75988558562831251580066916405534783750177790895377780914098432395227479146496)))) ∧ (((Valid f 18106648720691380942918090281196773171669418433732503846034613240881255284736 ∧ (Valid f 18092569158143928192791723379237728039746418171429276257462081691464704720896 ∧ Valid f 18092513944173153868477583330421663597412666982032738469872838998910415405056)) ∧ ((Valid f 61528682184684954226757209659454738616645662683347715360831207243848678899712 ∧ Valid f 61514602622137501476630842757495693484722662421044487772258675694432128335872) ∧ (Valid f 61514547408166727152316702708679629042388911231647949984669433001877839020032 ∧ Valid f 3632637566026856515167876584341618463880538770002672916605613847531615158272))) ∧ (((Valid f 3618558003479403765041509682382573331957538507699445328033082298115064594432 ∧ Valid f 14474011154664524427946373126085988481701283379070187812865119826918112231424) ∧ (Valid f 723266832243574666197237582987083644928 ∧ Valid f 723266183206467349346089859684256186368)) ∧ ((Valid f 723100678744101551715430450113762295808 ∧ Valid f 42702098401697739272794211132760915968) ∧ (Valid f 249733231524035954680621601945007074701119883919987486016740306915504049618944 ∧ Valid f 249676913273846143680116134337170894173427882870774575662450180717837847363584))))
def RootsRLRRL (f : Nat → Bool) : Prop := RootsRLRRLL f ∧ RootsRLRRLR f
def RootsRLRRRL (f : Nat → Bool) : Prop := (((Valid f 18149273905286661131520829839818851859394393024193467390194904100452951916544 ∧ (Valid f 18149053049403563834264269644554594090059388266607316239837933330235794653184 ∧ Valid f 18092734799213752833758802036718413562367387217394405885547807132569592397824)) ∧ ((Valid f 246114949591252920871676206575673170445519675334673327842877022616031925895168 ∧ Valid f 246114728738739816907028838637818954466582650733390861443324828975394715598848) ∧ (Valid f 246114728735369823574419646380408912676184670577087176692520051845814768631808 ∧ Valid f 246058410488550005906523371029982773938890649684177951089034702777728513343488))) ∧ ((Valid f 246058410485180012573914178772572732148492669527874266338229925648148566376448 ∧ (Valid f 14530771119990523357928066532630731624857159837596842816779426160343617896448 ∧ Valid f 14530771116620530025318874275220689834459179681293158065974649030763670929408)) ∧ ((Valid f 14474232013917615060166038729530293327830154030797781312132329192460258377728 ∧ Valid f 132103731768976784870001501478807016466735282136442154513429920838703151841280) ∧ (Valid f 132103621341035236221373221381174887582067779757649078938251435453594573209600 ∧ Valid f 16311642531660589446822835328580776161205034309752069624978734046069024358400)))) ∧ (((Valid f 130294480374643719316900523696507935454267675464991999851319793303858511347712 ∧ (Valid f 57896044618658097711785492504343953926805133516280751251460479307672448925696 ∧ Valid f 293098725881956619669052606670934607135507543396506510932928187242262126657536)) ∧ ((Valid f 289707262941114510945278916250565234662458793344849927134762586416648925741056 ∧ Valid f 289481106530302851084667574067803648635942690742868420119393307063435275534336) ∧ (Valid f 289481106516822877754230805038163481474350770117653681116174198545115487666176 ∧ Valid f 175610905180959356548813160966882096626509144017645024495997357080702290493440))) ∧ (((Valid f 175610905174219369883594776452062013045713183705037654994387802821542396559360 ∧ Valid f 175610463469193161954300040576353581087839134502472722195283415540267975966720) ∧ (Valid f 175497826968813539953289105360681220032455132404046901486703163144935571456000 ∧ Valid f 173801653786626290996889139759968018257260747863046307286906421191694656471040)) ∧ ((Valid f 59818815943643161126811451392040858964198106707806377060565361933905169481728 ∧ Valid f 231584178474632390847141970017375815707220534065123005005841917230689795702784) ∧ (Valid f 895899669159033298337165958628952244224 ∧ Valid f 893251597761180536246615405501049995264))))
def RootsRLRRRR (f : Nat → Bool) : Prop := (((Valid f 893241213325919791619887019695479455744 ∧ (Valid f 893241213167463466628251832655810658304 ∧ Valid f 853374757887633060059501193692639657984)) ∧ ((Valid f 853364373452372315432772807887069118464 ∧ Valid f 853364373293915990441137620847400321024) ∧ (Valid f 850716302054519553342222254759166869504 ∧ Valid f 850716301896063228350587067719498072064))) ∧ (((Valid f 850705917460802483723858681913927532544 ∧ Valid f 725768870292281136260735715905726578688) ∧ (Valid f 725758485857020391634007330100156039168 ∧ Valid f 725758485698564066642372143060487241728)) ∧ ((Valid f 723110414459167629543456776972253790208 ∧ Valid f 723100029865450559925093204127014453248) ∧ (Valid f 683233574585620153356342565163843452928 ∧ Valid f 683233574427163828364707378124174655488)))) ∧ (((Valid f 683223189991903083737978992318604115968 ∧ (Valid f 680575118594050321647428439190701867008 ∧ Valid f 39402006196394479212279040100143613805079739270465446667948293404245721771497998843615845938160080309475041488142336)) ∧ ((Valid f 39402006196394479212279040100143613805079739270465446667948293404245721771497913778216412562079042094353679875309568 ∧ Valid f 304858859945121545763620483968186132394937381502506797510134420395833786630144) ∧ (Valid f 303954234301874906321175115237139788288872971094580769448657302982979185803264 ∧ Valid f 303954234247955012999428039118579119642505288593721813435780868909700034330624))) ∧ (((Valid f 290384848844376914669975390431434174087317894766576015850283367357051865923584 ∧ Valid f 290384848790457021348228314312873505440950212265717059837406933283772714450944) ∧ (Valid f 289483756841339938661887908706055285644245877979169450181641348194392629837824 ∧ Valid f 289480223147210381905782945581827161334885801857791031775929815870918113624064)) ∧ ((Valid f 246966349020593004820494158058843664305334044137480266728321871604279807049728 ∧ Valid f 246962815380383341386136271053176208642341650516960804335486773354084442308608) ∧ (Valid f 246962815326463448064389194934615539995973968016101848322610339280805290835968 ∧ Valid f 246061723323426472056301713209236651552901951228695282653968320118146054750208))))
def RootsRLRRR (f : Nat → Bool) : Prop := RootsRLRRRL f ∧ RootsRLRRRR f
def RootsRLRR (f : Nat → Bool) : Prop := RootsRLRRL f ∧ RootsRLRRR f
def RootsRLR (f : Nat → Bool) : Prop := RootsRLRL f ∧ RootsRLRR f
def RootsRL (f : Nat → Bool) : Prop := RootsRLL f ∧ RootsRLR f
def RootsRRLLLL (f : Nat → Bool) : Prop := (((Valid f 246058189683216808621943826203569195889909557608175820261133221867950690009088 ∧ (Valid f 232492337919848373726849064522091705997714557401549485068470818565497886343168 ∧ Valid f 232492337865928480405101988403531037351346874900690529055594384492218734870528)) ∧ ((Valid f 232488804225718816970744101397863581688354481280171066662759286242023370129408 ∧ Valid f 231587712222681840962656619672484693245282464492764500994117267079364134043648) ∧ (Valid f 268223286083901693356861450084948732056274133574427982836023488293134925824000 ∧ Valid f 268221519236836914978808968522834669901594095513738773633167722131397667717120))) ∧ ((Valid f 267770973235318426974765227660145225680058087120035490798846712550068049674240 ∧ (Valid f 260986280506569431149165365257292418579280548956033113999659744737104389734400 ∧ Valid f 239275263774572644507245805568163435856792426831225508242261447735620677926912)) ∧ ((Valid f 157608024785577916849116160400574455221245293795760316235181741497052390348815002322982189531855323235289816998346752 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640) ∧ (Valid f 2521728396569246669585858566409191283526029650023687116312079345751795696638647639007838164824950261683687496416755712 ∧ Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240)))) ∧ (((Valid f 40347654345107946713373737062547060536402579349670515917542441013827688597275969825965533769514469276858050367111299072 ∧ (Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840 ∧ Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440)) ∧ ((Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040 ∧ Valid f 1652639921975621497379788270081927599571011707410703048211621988186014478090778364562973026099288212118978030062558395760640) ∧ (Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440))) ∧ (((Valid f 108307409926594330452281804068089207165485823256867834967596858617758644836157250899999000238442952269429344178179827024569303040 ∧ Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240) ∧ (Valid f 630432099142311667396464641602297820940561378016953038744041038792379757164829601931436228866360933264957570220556288 ∧ Valid f 10086913586276986678343434265636765134159698802928660239051631455811352982324160148670860130038740687058548287894192128)) ∧ ((Valid f 40347654345107946713373737062547060536460938562646123280035920790272067302834017898237016613790355899198038584449826816 ∧ Valid f 645562469521727147413979793000752968582485733756995384099721707479486353713031172889560146288822660141987844515562520576) ∧ (Valid f 10328999512347634358623676688012047497318882456866583557214694294506914936276185652750730221089339528026624739413365620736 ∧ Valid f 165263992197562149737978827008192759957101230026619994327054255686945772257286657330529451417897609414180815057778215223296))))
def RootsRRLLLR (f : Nat → Bool) : Prop := (((Valid f 630432099142311667396464641602297821829844623359541419597066203659102889477943084163555760689395178445730405855264768 ∧ (Valid f 2521728396569246669585858566409191284473672108341882859658584287062897534509809193511440540923871129204448549389991936 ∧ Valid f 161390617380431786853494948250188242146555180846858563824826103292981647717186562378733762080619850992936772606307074048)) ∧ ((Valid f 645562469521727147413979793000752968583375017002337972480574732644353076845344286371792265820645694387168617351197229056 ∧ Valid f 10328999512347634358623676688012047497319771740111926145595547319671781659408498766232962340621162562271805512249000329216) ∧ (Valid f 165263992197562149737978827008192759957102119309865336915435108712110638980418970444011683537429432448425995830613849931776 ∧ Valid f 157608024785577916849116160400574459014594137210238878311367210381668251621939699969367067464485775334523944002650112))) ∧ ((Valid f 10086913586276986678343434265636765137894688433367531438634337148251590138039236774045762163695484516817794197559967744 ∧ (Valid f 161390617380431786853494948250188242149400887231954846643555783820555161740588525521876544582453560577515245680338141184 ∧ Valid f 10328999512347634358623676688012047497322617446497022428414277000199355173431900729376105123122996271856383985323031396352)) ∧ ((Valid f 10576895500643977583230644928524336637254490104529220022062747282686639718522439677006457461875454337345910477590101898559488 ∧ Valid f 42307582002575910332922579714097346549017960418116880088250989130746558874089758708025829847501817349383641910360407594237952) ∧ (Valid f 676921312041214565326761275425557544784286456063826850601513832594176118460948650700207471869628490803071205454382831566323712 ∧ Valid f 630432099142311667396464641602298063714887356543581011619911047407794878644810251300068416554709867615941698495971328)))) ∧ (((Valid f 2521728396569246669585858566409191526358714841525922451681429130811589523676676360647953196789185818374659842030698496 ∧ (Valid f 40347654345107946713373737062547060779235264541172751252911790798887482424313998547605648801478704833549022712725241856 ∧ Valid f 2582249878086908589655919172003011874572539404357439646695592094893587485347142049511162793436614382653266207623398555648)) ∧ ((Valid f 10328999512347634358623676688012047497561656782845110185187570164515530351397665633400098853277027876960975723541641035776 ∧ Valid f 169230328010303641331690318856389386196320260457060885457947782714321292976545932606647111731287344909429930026912246413656064) ∧ (Valid f 43322963970637732180912721627235682866194577964365338880359821138227531344882950588074998769235901139760184251020437076515487744 ∧ Valid f 630432099142311667396464641603292467354095401611757911183466336148132460645550065217509188031944969246931114595975168))) ∧ (((Valid f 10086913586276986678343434265637759780573232826523465111491056753167105685804880611956933089204324723040521832269611008 ∧ Valid f 161390617380431786853494948250189236792079431625110780316412503425470677288354169359787715507962400783737973315047784448) ∧ (Valid f 2582249878086908589655919172003012868976178612402507823595155650182327822929142789325080234208091617754897197039498559488 ∧ Valid f 630432099142311667396464641618212164446389000876419378627870961351146145169470496740723107338739754157307115861966848)) ∧ ((Valid f 2521728396569246669585858566425105627090216485858760818689389044754940790201336606088607887573215704916025259396694016 ∧ Valid f 40347654345107946713373737062562974879966766185505589619919750712830833690838658793046303492262734720090388130091237376) ∧ (Valid f 645562469521727147413979793000768882925991561379854850439605537402045120101035813784369433167295038962880194061203931136 ∧ Valid f 41315998049390537434494706752048205903618857798440125177522490402917245166866284629201283747329465884078355152631976951808))))
def RootsRRLLL (f : Nat → Bool) : Prop := RootsRRLLLL f ∧ RootsRRLLLR f
def RootsRRLLRL (f : Nat → Bool) : Prop := (((Valid f 165263992197562149737978827008192775871444735854242853793394139516868331023674661971424260704776081793001707407323856633856 ∧ (Valid f 10576895500643977583230644928524336891883971969239260292110091775562762791214530741445058696553000726859121862817462005792768 ∧ Valid f 157608024785577916849116161419092443387562000216084630876482254142717083918956967763727289696730312444894865052925952)) ∧ ((Valid f 2521728396569246669585858567427709271692346356444011430953379858397460390208789604448583264989825250893292544471334912 ∧ Valid f 161390617380431786853494948251206760133773855094960692396120898864316210572885542789670904804685805114625616601388417024) ∧ (Valid f 41315998049390537434494706752049208507263459928310710428134754393730887686466292082199643722706882493624332419917051592704 ∧ Valid f 165263992197562149737978827008193778475089337984113439044006403507681973543274669424422620680153498402547684674608931274752))) ∧ ((Valid f 10830740992659433045228180406808920732844870136362672186907251369050889772027472239327390028933418821777984815924676351924109312 ∧ (Valid f 630432099142311667396464706787449063584830588917709175787273848114920145653915390139122639418360242679680645713625088 ∧ Valid f 10086913586276986678343434330821916376803968013829416376094864265133893370813245936878546540590739996473271363387260928)) ∧ ((Valid f 161390617380431786853494948315373393388310166812416731581016310937437464973362534684709328959348816057170722846165434368 ∧ Valid f 645562469521727147413979793065938119825130002967896140236764940288808894101520258677767832699374659451402567591055589376) ∧ (Valid f 41315998049390537434494706752113375140517996240028166467319649805804008940866769074094682146861545504566877526161828610048 ∧ Valid f 165263992197562149737978827008257945108343874295830895083191298919755094797675146416317659104308161413490229780853708292096)))) ∧ (((Valid f 169230328010303641331690318856393558045751131866360669913639953996721715963765932368689740688207390693885265591980243323715584 ∧ (Valid f 2644223875160994395807661232197833754186147171931969305456393684678957681268890782361601892003305505821009865288310998433792 ∧ Valid f 2521728396569246669586125564788681397285402691023059780763016115937020774972064859331490817778357181080377061640503296)) ∧ ((Valid f 161390617380431786853495215248567732259366911429539740745930535121855770957648818044553812357474337044812701118557585408 ∧ Valid f 2582249878086908589655919439001391364443466092206936784024673681878712916598437438009846331057603554015971924843008360448) ∧ (Valid f 41315998049390537434494707019046569479389052984645289476484564029988427246851055357454526630259671025554519504434220761088 ∧ Valid f 630432099142311667464816226751766943517916522924872814354459239183344436982260701232939291303139147853640834626879488))) ∧ (((Valid f 2521728396569246669654210151558660406161744007907214254415977322587139082014126810580824071537615098612358978161606656 ∧ Valid f 40347654345107946713442088647696529659038293707554043055646338990663031982651448997538519676227134113786721848856150016) ∧ (Valid f 645562469521727147414048144585902437705063088901903303875332125679877318392848603988861649351259438356576527779968843776 ∧ Valid f 10328999512347634358623745039597196966441459812011491476990304712707305900956003083850031724151776306241213422677771943936)) ∧ ((Valid f 661055968790248598951915376384356189297527319604975816710316462560950506649199984130520660750746509828088812759810140274688 ∧ Valid f 157608024785577917122522500998450945766881735471564457340939352478634441639210168246901189919461652966165659089108992) ∧ (Valid f 10086913586276986678616840606234641624646976031628857017663909290348556328056507242323296286150460394449435912646426624 ∧ Valid f 40347654345107946713647143403144937026948215791346320058648198624809270648566364991889452769902075606588926209202061312))))
def RootsRRLLRR (f : Nat → Bool) : Prop := (((Valid f 10328999512347634358623950094352645373809369734095283753993306572341452139621917999844382657245451247734015627038117855232 ∧ (Valid f 661055968790248598951915581439111637704895229527059608987319464420584652887865899046515011683840184769581614964170486185984 ∧ Valid f 630432099142311947364557413827824140561560899382981911892859848799123410842592990256612157598276822862592706795798528)) ∧ ((Valid f 10086913586276986958311527037862291453780698324294689112200450265818096636001923536996036058770656576656183424469434368 ∧ Valid f 161390617380431787133463041022413768465286897122882004317121896938121668238551212284826818477528732637353634907247607808) ∧ (Valid f 645562469521727147693947885772978494902106733278361412972870526289493097366708936277885322217554576031585479652137762816 ∧ Valid f 10328999512347634358903644780784273023638503456387949586087843113316921679929863416139055397018071443916222374549940862976))) ∧ ((Valid f 630432099142383339228214331337035659034254018544347039343084203253048347995186211122506025228410838332690739272613888 ∧ (Valid f 10086913586277058350175183955371502972253391443456054239650674620272021573154516757861929926400790592126281456946249728 ∧ Valid f 40347654345108018385205486752281798374554631203173517280634963954732735893664374507428086410152405804265771753501884416)) ∧ ((Valid f 2582249878086908661327750921692746612167858771019440412723315268049432738816492425470985231045288083623982956664175198208 ∧ Valid f 42307582002575910333209267041096105487969252321626758901817093521208005779591124737735474827652838831254589888740260642291712) ∧ (Valid f 2707685248164858261307331789029228938076096934033608635057521036067612156044398471104898371320584867336742356773634441325051904 ∧ Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040)))) ∧ (((Valid f 157608024858969872560798448772120723869985739187351866325178169576585729946370374480488578877780256262750533930975232 ∧ (Valid f 2521728396642638625297540854780737552174770095415278666402075773831329036236203011165344554170875194711148213349384192 ∧ Valid f 40347654345181338669085419350918606805051319795062107467632437441907221936873525198123040158860394209885511084043927552)) ∧ ((Valid f 630432103839396832944131097381259014459949883078812244503812435882513491408373420011845147005556647022443453908779008 ∧ Valid f 10086913590974071843891100721415726327679087307990519444811402852901486716567703966751269048177936400816034171582414848) ∧ (Valid f 40347654349805031878921403518326021729980327067707982485795692187362201037077561716317425531929551612955524468138049536 ∧ Valid f 645562469526424232579527459456531929776005122262057243305481478876576487447274716707640555206961855855745330399250743296))) ∧ (((Valid f 41315998049395234519660254418503968950468871359322327570388366344391776534212523532124554869369132700971220288970023763968 ∧ Valid f 661055968790253296037080855699226818789598261638335970649746611914147205818254410243239439656602212245587981562429422174208) ∧ (Valid f 630432174295674316159127934065676918140060704349288711753408557101242637374644173450098450916526598565504544866828288 ∧ Valid f 2521728471722609318348521858872570380783888189331630151814926640505037282406510282797983231151002549324222688401555456)) ∧ ((Valid f 161390617455585149502257611542651621242865396927848311116982445646423787465083263468020304770846982413056546745318637568 ∧ Valid f 645562469596880510062742456293216347679685233083327719772731074997795216593240987461078808510872825807288391490208792576) ∧ (Valid f 41315998049465690797143469415340653368372551470143598046855615940512995263358489802877993122673043670922763350060981813248 ∧ Valid f 661055968790323752314564070696063503207501941749157241126213861510268424547400376513992877909906123215539524623520380223488))))
def RootsRRLLR (f : Nat → Bool) : Prop := RootsRRLLRL f ∧ RootsRRLLRR f
def RootsRRLL (f : Nat → Bool) : Prop := RootsRRLLL f ∧ RootsRRLLR f
def RootsRRLRLL (f : Nat → Bool) : Prop := (((Valid f 157608325399028511899769330254090844255458461169228046936736624150227243208744057115537828373011455813620500048904192 ∧ (Valid f 10086913886890437273394087435490281523135552757326520607259706562020149129626041131191932924604010197296890753606221824 ∧ Valid f 161390617681045237448545601420041758534641751555913835812181153234323720732175329879022715343362086257994342236384395264)) ∧ ((Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440 ∧ Valid f 661055968790549212402510358685940893344793718103785306650909060217856324480667468580403880320478638319384462419011445981184) ∧ (Valid f 2644223875165804211017182042581801815575843294089190274998759420192831696854943347384191559851074794939056854403902836047872 ∧ Valid f 42307582002580720148132100524548064205280124271946063432077687136657179171033624096895544186233991885794529575905304334303232))) ∧ ((Valid f 676921312041219375141970796236008262440548619917656033945340530600086738757892516089077186208360665339482093119927728306388992 ∧ (Valid f 630451338403149750638267512227346719130204089918887803643553528595570340200289108654997114700353418278121285456232448 ∧ Valid f 2521747635830084752827661437034240181774031574901229243705071611999364985232155218002881894934829369036839428990959616)) ∧ ((Valid f 40347673584368784796615539933172109434650581274548058044935433280075257885869477404960577499624348384211202299685502976 ∧ Valid f 2582249897326169427739160974873636923227954721090814953487615737374775260808697528368517722134760026203928387210358816768) ∧ (Valid f 41315998068629798272577948554918815038173541613529167645947506085484489591061315447813198021336827497742475966801571217408 ∧ Valid f 661055968809487859789998549835641664877302931892542810725305751655239918875103202158928082808569907042359237240260969627648)))) ∧ (((Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840 ∧ (Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640)) ∧ ((Valid f 2522959709262883997061242286412320771456512055161990631957064162040608872181180766962119736133099754625399398504333312 ∧ Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240) ∧ (Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240))) ∧ (((Valid f 10165717598669775636767992345837052361710572731780085240330659698295396217046280337744880693760308235328110021499158528 ∧ Valid f 374144441457456345590766458711234299633969425088512) ∧ (Valid f 5986310728808123551492916216341613521176687747858432 ∧ Valid f 5998002741906770774838545695003343785333900848463872)) ∧ ((Valid f 5986310728808123551492916216341761095129243064532992 ∧ Valid f 50216819869404174918809866878577547670432364732365664223232) ∧ (Valid f 23956934861428905833725424919421029530918776494686208 ∧ Valid f 50216837828336294440944925765456772088118110317241310445568))))
def RootsRRLRLR (f : Nat → Bool) : Prop := (((Valid f 6277101747078716163228211299460286613569338994146710454272 ∧ (Valid f 56493915618480149175267303339492139280657918392611526213632 ∧ Valid f 1606938044258990297842707290871785744062643632914058346299392)) ∧ ((Valid f 1606938044270682310941354514217415222724373897071271446904832 ∧ Valid f 1606938044258990297842707290871785744062791206866613662973952) ∧ (Valid f 1657154858142083743953393606257447075391462476469736262664192 ∧ Valid f 25711008708143844430972138675989224781966524036898995554025472))) ∧ ((Valid f 25711008708155536444070785899334854260628254301056208654630912 ∧ (Valid f 25761225522026937877082824991374886113295342880454673470390272 ∧ Valid f 102844034832587069670084966331710659181920671593808007719354368)) ∧ ((Valid f 6582018229284824168642177475427932643091822141494754471372193792 ∧ Valid f 26959946667150639806359050486412052549968992782503373624306120589312) ∧ (Valid f 26959946717367453677760483498451144590000845449591953022770936348672 ∧ Valid f 1766847064778384329583297500765219261031206816875689504022785093487624192)))) ∧ (((Valid f 1766847064778384329583309192778317908254552446354351234286942306588229632 ∧ (Valid f 1766847064778384329583297500765219261031206816875689651596737648804298752 ∧ Valid f 1766847064778434546397180594211329947346592478207018322866340771403988992)) ∧ ((Valid f 56493915618571470726855286241256728046984413432978784387072 ∧ Valid f 6372147138762736723368065870642993965718557585047552) ∧ (Valid f 6360455125664089500022436391981411275513899801116672 ∧ Valid f 24331079258284871782254945095060679711303433231269888))) ∧ (((Valid f 1532869685285045569505407170467484699650228329730015232 ∧ Valid f 1606938044644826707797320462746935398364024077455928183488512) ∧ (Valid f 29931553532536891764811465374029476242641493770108928 ∧ Valid f 29943245545635538988157094852691206506798706870714368)) ∧ ((Valid f 29931553532536891764811465374029623816594049086783488 ∧ Valid f 50216843814646978647578080197126705358295086197171686473728) ∧ (Valid f 1538481851572396236711309320225115226445723603369459712 ∧ Valid f 6277107721697387271214142385500741222163624669419302551552))))
def RootsRRLRL (f : Nat → Bool) : Prop := RootsRRLRLL f ∧ RootsRRLRLR f
def RootsRRLRRL (f : Nat → Bool) : Prop := (((Valid f 1606938050245300982049340445303455677332820608793988722327552 ∧ (Valid f 1606938050256992995147987668649085155994550872951201822932992 ∧ Valid f 1606938050245300982049340445303455677332968182746544039002112)) ∧ ((Valid f 1657154864128394428160026760689117008661639452349666638692352 ∧ Valid f 25711008714130155115178771830420894715236701012778925930053632) ∧ (Valid f 25711008714141847128277419053766524193898431276936139030659072 ∧ Valid f 25711008714130155115178771830420894715236848586731481246728192))) ∧ ((Valid f 102844034838561688341192952262796699636529118305530724994777088 ∧ (Valid f 1766847064778384329589283811449425894185638486808959680998665023863652352 ∧ Valid f 1766847064778384329589295503462524541408984116287621411262822236964257792)) ∧ ((Valid f 1766847064778384329589283811449425894185638486808959828572617579180326912 ∧ Valid f 1766847064778434546403166904895536580501024148140288499842220701780017152) ∧ (Valid f 1766847064778384329607254435582046676467870995512039097008407112610480128 ∧ Valid f 1663431959877470402416484197150031600271865006009912500682752)))) ∧ (((Valid f 27317946752402834684213355569799764242957731124516296528494592 ∧ (Valid f 27317946752402834684213355569799764242957878698468851845169152 ∧ Valid f 27368163566285928130324041885185425574286549968071974444859392)) ∧ ((Valid f 104501189690717461356338222317561230495578967260823773509582848 ∧ Valid f 6583675384142966252341529378637128843884142019851974894946353152) ∧ (Valid f 1766847064779991267627556491018460477925017356336680711110402394462093312 ∧ Valid f 1766847064779991267627568183031559125148362985815342441374559607562698752))) ∧ (((Valid f 1766847064779991267627556491018460477925017356336680858684354949778767872 ∧ Valid f 1766847064780041484441439584464571164240403017668009529953958072378458112) ∧ (Valid f 452312848583268045528182302273908792701572832419877224896238815965947625472 ∧ Valid f 1766847064804095338291453037164688556533480424853246321778544544770424832)) ∧ ((Valid f 1766847064804145555105324438597700595625520456705913410357943009586184192 ∧ Valid f 1766847071360402558868121669362795246062078213684440061398290252171313152) ∧ (Valid f 1766874024725051480223103859771104182686695539585400570851112642236383232 ∧ Valid f 374150150448227169430290691854964523661925296439296))))
def RootsRRLRRR (f : Nat → Bool) : Prop := (((Valid f 5986316437798894375332440449485491319157198935883776 ∧ (Valid f 23945248557321029434219319673903177064742074582106112 ∧ Valid f 1606938044258996006833478114711309977206521430894569534324736)) ∧ ((Valid f 25711008708143850139962909499828749015110401834879506742050816 ∧ Valid f 26959946667150639794672746378535653043863747264650907447604208009216) ∧ (Valid f 1766847064778384329583297506474210031855046341108833381820765604675649536 ∧ Valid f 452312848583266388373324160195918431569187475743318048748105623498244816896))) ∧ (((Valid f 374235785309789527023154189013131493370108512894976 ∧ Valid f 5986402072660456732925303946643658288865382152339456) ∧ (Valid f 23945334192182591791812183171061344034450257798561792 ∧ Valid f 1532495632232041936738310038022146946663579812081238016)) ∧ ((Valid f 6277101735478046916914169386218538253883842525628014329856 ∧ Valid f 1606938044259081641695040472304173474364688400602752750780416) ∧ (Valid f 102844034832575469000838652289797417433560986097339489023229952 ∧ Valid f 6582018229284824259986029808609365030822124038688490610460000256)))) ∧ (((Valid f 26959946667150639794758381240098010636727244422817877155787424464896 ∧ (Valid f 1766847064778384329583297592109071594212639204605991548790473787892105216 ∧ Valid f 452312848583266388373324160281553293131545068606815206915075331681461272576)) ∧ ((Valid f 7237005577332262213973186563134360393929021652545965744195600250549326381056 ∧ Valid f 7237005577332262213973186563408391950928565949709156650329903316735619039232) ∧ (Valid f 6360455147964834698553059533516981974209671630749696 ∧ Valid f 24319387267486969757439938757934667719794547276972032))) ∧ (((Valid f 98080088759858344391279800504078498838613215575650926592 ∧ Valid f 1606938044633134716999418437931929061238012085947042229190656) ∧ (Valid f 25711008708517988850128849823049368099141892489931979436916736 ∧ Valid f 6582018229285198313061334186574992786408997362373834899938410496)) ∧ ((Valid f 26959946667150640168811456544475976264482831296141562500076902875136 ∧ Valid f 1766847064778384329583671645184375972178266960192864872475818077370515456) ∧ (Valid f 7237005577332262213973186937187435698306987280301552617519285594838804791296 ∧ Valid f 29931553554837636963342088515565194515289820916416512))))
def RootsRRLRR (f : Nat → Bool) : Prop := RootsRRLRRL f ∧ RootsRRLRRR f
def RootsRRLR (f : Nat → Bool) : Prop := RootsRRLRL f ∧ RootsRRLRR f
def RootsRRL (f : Nat → Bool) : Prop := RootsRRLL f ∧ RootsRRLR f
def RootsRRRLLL (f : Nat → Bool) : Prop := (((Valid f 1538481851594696981909839943366650797144419375199092736 ∧ (Valid f 6277107721697409571959340916123882757734323365191132184576 ∧ Valid f 1606938050245301004350085643834078818868538881442315868635136)) ∧ ((Valid f 25711008714130155137479517028951517856772419285427253076361216 ∧ Valid f 102844034838561688363493697461327322778064836578179052141084672) ∧ (Valid f 6582018229290810479348684853780894936166627889169330173577854976 ∧ Valid f 26959946667150645780977743895143182166632588926668357995350542319616))) ∧ ((Valid f 1766847064778384329589283811471726639384169109950495399271313351009959936 ∧ (Valid f 452312848583266388373330146500915948176716598512159710765556171244579127296 ∧ Valid f 7237005577332262213973192549353723048974193182451310248046081090112444235776)) ∧ ((Valid f 28948022309329048855892752238482705771526118251056591967343760830489612582912 ∧ Valid f 6277125680629529094094399803003107175420068950066778406912) ∧ (Valid f 1606938068204233123872220702720958043286224627027191514857472 ∧ Valid f 25711008732089087257001652087838397081190105031012128722583552)))) ∧ (((Valid f 102844034856520620483015832520214202002482522323763927787307008 ∧ (Valid f 6582018229308769411468206988839781815391045574914915049224077312 ∧ Valid f 26959946667150663739909863417278241053511813344354103580226188541952)) ∧ ((Valid f 1766847064778384329607242743591248774443055989174913085016898226656182272 ∧ Valid f 452312848583266388373348105433035470311775485391384128451301756120225349632) ∧ (Valid f 7237005577332262213973210508285842571109252069330534665731826674988090458112 ∧ Valid f 28948022309329048855892770197414825293661177137935816385029506415365258805248))) ∧ (((Valid f 6278634230927568953439346300857958261022698079621061083136 ∧ Valid f 1606939576754531163731565649218812894371827256156745797533696) ∧ (Valid f 25711010240639385296860997034336251932275707660141683005259776 ∧ Valid f 6582018230817319709508066333786279670242131177544044603506753536)) ∧ ((Valid f 1766847064778384331115793041631108119389553844025998687646027780938858496 ∧ Valid f 7237005577332262213974719058583882430454198567185385751334455804542373134336) ∧ (Valid f 1607036123973605714729642225081523363850395520448219888812032 ∧ Valid f 25711106787858459847859073610198962401754275924433157096538112))))
def RootsRRRLLR (f : Nat → Bool) : Prop := (((Valid f 1766847064778384427663012116182106195965416554495477255910319255030136832 ∧ (Valid f 1613215145994376978606543080294993410478764435102561730625536 ∧ Valid f 25717285809879231111735974465412432448382644839087498938351616)) ∧ ((Valid f 1766847064778390606685032887445983096820630024542105624824973596871950336 ∧ Valid f 452312848583266394650425895576890204634153059426751320991109831490441117696) ∧ (Valid f 7237005577332262220250288298429697305431629643365901858271634750358306226176 ∧ Valid f 27317946752402834706514100768330387384493449397164623674802176))) ∧ ((Valid f 104450972876834367932528281200706192305785866689916422739525632 ∧ (Valid f 6583625167329083158917719437520273805694348919281067544176295936 ∧ Valid f 26959948274088684053657312929726921545502116647698469732721140760576)) ∧ ((Valid f 1766847064779991267627556491040761223123547979478216429383050721608400896 ∧ Valid f 452312848583267995311368419180484982760455977381687431795667908615177568256) ∧ (Valid f 7237005577332263820911230822033292083557932561320837969076192827483042676736 ∧ Valid f 28948022309329050462830790511162274806109857629926119688373872567860211023872)))) ∧ (((Valid f 6607729237992968013050848868905391244732252799685052481384022016 ∧ (Valid f 26959972378159347938511446059158306662941154551578873717658348486656 ∧ Valid f 1766847064804095338291441345173890654508665418516120309787035658816126976)) ∧ ((Valid f 452312848583292099382032304034618112191841094820725335676071893552385294336 ∧ Valid f 7237005577332287924981894706887425212989317678759875872956596812420250402816) ∧ (Valid f 28948022309329074566901454396016407935541242747365157592254276552797418749952 ∧ Valid f 26960049511185472370044672073338739038746075843996166469457413210112))) ∧ (((Valid f 1766847064881228364415872878399904834941041223437412727079787457880850432 ∧ Valid f 26966528685379924618835657264495058606359464407048757620578849980416) ∧ (Valid f 1766847071360402558868121669385095991260608836825975779670938579317620736 ∧ Valid f 452312848589848406602608984358829317528593038239035191145955796472886788096)) ∧ ((Valid f 1766847091106457246722594175244726181948814896676834606615399139886825472 ∧ Valid f 1766874024725051480223092167780306280661880533248274558859603756282085376) ∧ (Valid f 452312875543213055523963954857224527817994309935457489925144461649851252736 ∧ Valid f 7237005604292208881123826357710031628615470893874608027205669380517716361216))))
def RootsRRRLL (f : Nat → Bool) : Prop := RootsRRRLLL f ∧ RootsRRRLLR f
def RootsRRRLRL (f : Nat → Bool) : Prop := (((Valid f 454079695648044772702907457690952359314196312412819058656057779650318893056 ∧ (Valid f 7238772424397040598302769860543759460111672896351969595936582698518184001536 ∧ Valid f 28949789156393827240222329549672742182663597964957251315234262438895352348672)) ∧ ((Valid f 7689318425915528602346510723233203681649005325754178811302867556411753168896 ∧ Valid f 5986407759350482358234205038251817814197566194057216) ∧ (Valid f 1606938044259087328385066097613074565972847925934936792498176 ∧ Valid f 5986681790907481902531368229157952117263752486715392))) ∧ ((Valid f 1766847064778384329583297871827318619382245268888505842618872158226481152 ∧ (Valid f 452312848583266388373324160561271540156714674671097721208903730051795648512 ∧ Valid f 6360460834654860323861960625125141499541855672467456)) ∧ ((Valid f 6582018229285198318748024212200301687500605521899167083980128256 ∧ Valid f 1766847064778384329583671650871065997803575861284473032001150261412233216) ∧ (Valid f 29931559241527662588650989607173354040622004958134272 ∧ Valid f 1606938050245306691040111269142979910476698406774499910352896)))) ∧ (((Valid f 25711008714130160824169542654260418948380578810759437118078976 ∧ (Valid f 6582018229290810485035374879406203837258236048694662357619572736 ∧ Valid f 26959946667150645780983430585168807475533680534827883327534584037376)) ∧ ((Valid f 1766847064778384329589283817158416665009478011042103558796645535051677696 ∧ Valid f 1766847064778384329607242749277938800068364890266521244542230410697900032) ∧ (Valid f 1766847064778384331115793047317798145014862745117606847171359964980576256 ∧ Valid f 1613215145994382665296568705603894502086923960434745772343296))) ∧ (((Valid f 6582024506386559561009631336842664751849846274248322603481563136 ∧ Valid f 27317946752402840393204126393639288476101608922496807716519936) ∧ (Valid f 1766847064779991267627556496727451248748856880569824588908382905650118656 ∧ Valid f 7237005577332263820911230822038978773583557870221929577235718159667084394496)) ∧ ((Valid f 1766847064804095338291441350860580680133974319607728469312367842857844736 ∧ Valid f 7237005577338844232202471387217323108351694931079277336586006047524793614336) ∧ (Valid f 1766874024725051480223092173466996306287189434339882718384935940323803136 ∧ Valid f 454079695648044772702907457696639049339821621313910666815583111834360610816))))
def RootsRRRLRR (f : Nat → Bool) : Prop := (((Valid f 7237005577332262213973186563499713502516548851473745416656398357102877212672 ∧ (Valid f 6360546469516422681454824122283308469250038888923136 ∧ Valid f 1606938044633226038551006420833693650004338580987409487364096)) ∧ ((Valid f 26959946667150640168902778096063959166247420062468057540444161048576 ∧ Valid f 1766847064778384329583671736505927560161168724781631198970858444628688896) ∧ (Valid f 7237005577332262213973186937278757249894970182066141383845780635206062964736 ∧ Valid f 29931644876389224946243853104331521010330188174589952))) ∧ (((Valid f 1606938050245392325901673626735843407634865376482683126808576 ∧ Valid f 102844034838561779685045285444229087366831163073219419399258112) ∧ (Valid f 6582018229290810570670236441763796700755394215664370540836028416 ∧ Valid f 1766847064778384329589283902793278227367070874539261725766353718268133376)) ∧ ((Valid f 7237005577332262213973192549445044600562176084215899014372576130479702409216 ∧ Valid f 1606938068204324445423808685622722632052551122067558773030912) ∧ (Valid f 25711008732089178578553240070740161669956431526052495980756992 ∧ Valid f 6582018230817319800829617921769181434830897504039084970764926976)))) ∧ (((Valid f 26959946667152172290299224828211170453131253196283227750147729391616 ∧ (Valid f 452312848583266388374856655822396881244704885010823980380425926041766199296 ∧ Valid f 1766847064778384427663012207503657783948318319084243582405359622288310272)) ∧ ((Valid f 1613215145994468300158131063196757999245090930142928988798976 ∧ Valid f 6582024506386559646644492899200257615347004441218030786698018816) ∧ (Valid f 1766847064778390606685032978767534684803531789130871951320013964130123776 ∧ Valid f 104450972876834459254079869183607956894552193184956789997699072))) ∧ (((Valid f 1766847064779991267627556582362312811106449744066982755878091088866574336 ∧ Valid f 128555043540719313387209300568725395932456073588941727205425152) ∧ (Valid f 1766847064804095338291441436495442242491567183104886636282076026074300416 ∧ Valid f 28948022309329074566901454396107729487129225649129746358580771593164676923392)) ∧ ((Valid f 1766847064881228364415872969721456422923942988026179053574827825139023872 ∧ Valid f 452312848589848406602608984450150869116575940003623957472450836840144961536) ∧ (Valid f 7237005577338844232202471387302957969914052523942774494752975755708010070016 ∧ Valid f 1766874024725051480223092259101857868644782297837040885354644123540258816))))
def RootsRRRLR (f : Nat → Bool) : Prop := RootsRRRLRL f ∧ RootsRRRLRR f
def RootsRRRL (f : Nat → Bool) : Prop := RootsRRRLL f ∧ RootsRRRLR f
def RootsRRRRLL (f : Nat → Bool) : Prop := (((Valid f 28948022336288995523043386046930335902755378864244478512829844161262142881792 ∧ (Valid f 7238772424397040598302769860635081011699655798116558362263077738885442174976 ∧ Valid f 1606938044633500070108005965130856840910472884053595780022272)) ∧ ((Valid f 29931918907946224490541016295237655313396374467248128 ∧ Valid f 1606938050245666357458673171033006598540999679548869419466752) ∧ (Valid f 26959946667150645781343097003730709365560368599129156101904093151232 ∧ Valid f 1766847064778384329589284176824835226911368037730167860069419904560791552))) ∧ ((Valid f 1766847064778384329607243108944357361970254916954585545815004780207013888 ∧ (Valid f 1766847064779991267627556856393869810650746907257888890181157275159232512 ∧ Valid f 452312875543213055523963955222577636405521508863237162385942568203402084352)) ∧ ((Valid f 30305697951693602911871608691204844695674477653000192 ∧ Valid f 1606938050619445401206051592363598994508189061826972605218816) ∧ (Valid f 1766847064778384329589657955868582605332698630126135049451698007746543616 ∧ Valid f 6277126054773925950060348332523282815070249334723514990592)))) ∧ (((Valid f 1613215146368521375462509028824513586118414615487218467209216 ∧ (Valid f 27317946752776979103370066716859907560133099577549280411385856 ∧ Valid f 104450972877208512329384247149235712481425516870301079476109312)) ∧ ((Valid f 26959948274088684427801709785692870075022292287348650117377877344256 ∧ Valid f 1766847064779991267627930635437617189072077499653856079563435378344984576) ∧ (Valid f 452312848583267995311368793324881838726404506901863071445848293271914151936 ∧ Valid f 7237005577332263820911231196177688939523881090841013608726373212139779260416))) ∧ (((Valid f 28948022309329050462830790885306671662075806159446295328024052952516947607552 ∧ Valid f 1766847064881228364416247022796760800889570743613052377260172114617434112) ∧ (Valid f 7238772424397040598302770234688156316077621425872145235586763083174920585216 ∧ Valid f 1562427094398425750123158492524338659865884181221343232)) ∧ ((Valid f 6277131666940213300727554234673040445597044829997154435072 ∧ Valid f 1606938074190543808078853857152627976556401602907121890885632) ∧ (Valid f 25711008738075397941208285242270067014460282006892059098611712 ∧ Valid f 102844034862506931167222465674645871935752699299643858163335168))))
def RootsRRRRLR (f : Nat → Bool) : Prop := (((Valid f 6582018229314755722152413621994213485324315751890794979600105472 ∧ (Valid f 26328072917169228228012043812682419545175174578835255540169310208 ∧ Valid f 26959946667150669726220547623911395485181746614531079460156564570112)) ∧ ((Valid f 1766847064778384329613229054275455407597487659108183261992778157032210432 ∧ Valid f 452312848583266388373354091743719676944929917061317398628277636050601377792) ∧ (Valid f 7237005577332262213973216494596526777742406501000467935908802554918466486272 ∧ Valid f 1613215151980687662813176234726663343748941410982492106653696))) ∧ ((Valid f 25717285815865541795942607619844102381652821814967429314379776 ∧ (Valid f 102850311940297075021956788052219907302945239107719228379103232 ∧ Valid f 1766847064778390606691019198130189729975061694475375801800853527247978496)) ∧ ((Valid f 27317946758389145390720733922762057317763626373044554050830336 ∧ Valid f 104450972882820678616734914355137862239056043665796353115553792) ∧ (Valid f 6583625167335069469601926070674705475627619096256947474552324096 ∧ Valid f 26959948274088690039967997136360075977172049917875445612651516788736)))) ∧ (((Valid f 1766847064779991267633542801724967856277979649411486606358930651984429056 ∧ (Valid f 452312848583267995311374405491169189393610409051620701972643788545553596416 ∧ Valid f 7237005577332263820911236808343976290191086992990771239253168707413418704896)) ∧ ((Valid f 28948022309329050462830796497472959012743012061596052958550848447790587052032 ∧ Valid f 6607729237998954323735055502059822914665522976660932411760050176) ∧ (Valid f 1766847064804095338297427655858097287663097088449390486762915589192155136 ∧ Valid f 7237005577332287924981900693198109419622472110429809143133572692350626430976))) ∧ (((Valid f 26430916951977858362820699873180404779437674220898144771393978368 ∧ Valid f 26960049511185478356355356279971893470416009114173142349387789238272) ∧ (Valid f 1766847064881228364421859189084111468095472893370682904055667388256878592 ∧ Valid f 452312848583369232408162721878528333005427902295579898270340525281826045952)) ∧ ((Valid f 26966528685379930605146341471128213038029397677225733500509226008576 ∧ Valid f 1766847071360402558874107980069302624415040506759245956646818509693648896) ∧ (Valid f 452312848589848406602614970669513524161747469908968461322931676403262816256 ∧ Valid f 7237005577338844232202477373522320624959224053848118998603456595271127924736))))
def RootsRRRRL (f : Nat → Bool) : Prop := RootsRRRRLL f ∧ RootsRRRRLR f
def RootsRRRRRL (f : Nat → Bool) : Prop := (((Valid f 28948022309335630874122037062651303347511149122453400717901136335648296271872 ∧ (Valid f 1766874024725051480229078478464512913816312203181544735835483686658113536 ∧ Valid f 28948022336288995523043392033149698557800550394149823016680325000825260736512)) ∧ ((Valid f 454079695648044772702913444001636565947350744082752328833033659580694921216 ∧ Valid f 1766847064778390606708978130249711865033948573699793487546438402894200832) ∧ (Valid f 1766847064779991267651501733844489991336866528635904292104515527630651392 ∧ Valid f 1766847064804095338315386587977619422721983967673808172508500464838377472))) ∧ ((Valid f 1766874024725051480247037410584035048875199082405962421581068562304335872 ∧ (Valid f 454079695648044772702931402933756088082409630961976746518779244456341143552 ∧ Valid f 1766847064778390608217528428289571209980446428550879090175567957176877056)) ∧ ((Valid f 104450974409329908776116394360522596314559332040510783044452352 ∧ Valid f 1766847064779991269160052031884349336283364383486989894733645081913327616) ∧ (Valid f 452312848583267995312900914721328570873615793785696205261018502975482494976 ∧ Valid f 7237005577332263820912763317574135671671092377724846742541543421843347603456)))) ∧ (((Valid f 1766847064881228365948368419243492948100857627446186192430381818185777152 ∧ (Valid f 1766847071360402560400617210228684104420425240834749245021532939622547456 ∧ Valid f 452312875543213055525496450398068115931154126339466263390495056010156179456)) ∧ ((Valid f 26959946673525821244669112737790354306661658788927526541430800515072 ∧ Valid f 1766847064778390704764747502840569286556309139020357658439859431268155392) ∧ (Valid f 1766847064779991365707271106435347412859227093956468462997936556004605952 ∧ Valid f 1766847064779997544729291877699224313714440564003096831912590897846419456))) ∧ (((Valid f 7237005577332263827188332557419950546648523453905362849478722367659280695296 ∧ Valid f 1766847064804101615393176731832353745099558003041000712316575835054145536) ∧ (Valid f 1766847071360408835969857056043559081851501421350856182200478755555639296 ∧ Valid f 452312848589848412879710719745487780619183930823560071548485336649124806656)) ∧ ((Valid f 1766874024725057757324827554438769371252773117773154961389143932520103936 ∧ Valid f 7238772424397040604579871595930417923202263788936494476339112238694422020096) ∧ (Valid f 130161981584978212318898929479634170804680954181518660921720832 ∧ Valid f 26959973985097392197501699300375200473480615542785961334959322955776))))
def RootsRRRRRR (f : Nat → Bool) : Prop := (((Valid f 1766847064805702276335700335427131871402475957977111516874652959790596096 ∧ (Valid f 1766847064882835302460131868653146051834851762898403934167404758855319552 ∧ Valid f 1766847071362009496912380659638337208154419376286966986758555880292089856)) ∧ ((Valid f 7237005577338845839140515646201889659542963432717646719633568332641726365696 ∧ Valid f 1766874024726658418267351158033547497555691072709265765947221057256554496) ∧ (Valid f 454079695648046379640951716681205600531090122952280049863145396951293362176 ∧ Valid f 7238772424397042205240814119534012701328566706891430587143670315819158470656))) ∧ (((Valid f 28949789156393828847160373808662995423880491775496712306441350056196326817792 ∧ Valid f 7689318425915530209284554982223456922865899136293639802509955173712727638016) ∧ (Valid f 1766874031307069709507916336377882265692751930057025116235108914965774336 ∧ Valid f 454079695654626790932192281859549935299227183809627809213433284809002582016)) ∧ ((Valid f 28949789156400409258451614373841339758648628836354060065791637944054036037632 ∧ Valid f 87112285931760246646623899502532662132992) ∧ (Valid f 1393796574908163946345982392040522594127872 ∧ Valid f 5575186299632655785383929568162090376511488)))) ∧ (((Valid f 356811923176489970264571492362373784096735232 ∧ (Valid f 1461501637330902918203684832716283019660227510272 ∧ Valid f 23384026197294446691258957323460528314563640164352)) ∧ ((Valid f 1496577676626844588240573268701473812132072970518528 ∧ Valid f 95780971304118053647396689196894323976452670113185792) ∧ (Valid f 392318858461667547739736838950479151007550136783609004032 ∧ Valid f 100433627766186892221372630771322662657932835016603905032192))) ∧ (((Valid f 401734511064747568885490523085290650631731340066415620128768 ∧ Valid f 411376139330301510538742295639337626246892892228009595011858432) ∧ (Valid f 105312291668557186697918027683670432319204580410370456323035758592 ∧ Valid f 6901746346790563787434755862277025452471391381774038225586471475085312)) ∧ ((Valid f 110427941548649020598956093796432407239542262108384611609383543601364992 ∧ Valid f 441711766194596082395824375185729628958169048433538446437534174405459968) ∧ (Valid f 28269553036454149273332760011886696253322819099746460572002187161949437952 ∧ Valid f 115792089237316195423570985008687907853610267032561502502920958615344897851392))))
def RootsRRRRR (f : Nat → Bool) : Prop := RootsRRRRRL f ∧ RootsRRRRRR f
def RootsRRRR (f : Nat → Bool) : Prop := RootsRRRRL f ∧ RootsRRRRR f
def RootsRRR (f : Nat → Bool) : Prop := RootsRRRL f ∧ RootsRRRR f
def RootsRR (f : Nat → Bool) : Prop := RootsRRL f ∧ RootsRRR f
def RootsR (f : Nat → Bool) : Prop := RootsRL f ∧ RootsRR f
def Roots (f : Nat → Bool) : Prop := RootsL f ∧ RootsR f
end Cert012356
namespace Cert012356
open Q7.Orbit012356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,44,48]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,15,17,20,23,29,33,34,39,43,51,53,54,57,63]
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
end Cert012356
namespace Q7.Orbit012356
open Cert012356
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
end Q7.Orbit012356
namespace Q7.Orbit012356
open Cert012356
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
end Q7.Orbit012356
namespace Q7.Orbit012356
open Cert012356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 44 48 = [0,1,2,3,5,6] := by decide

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
end Q7.Orbit012356
namespace Cert012356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩, ⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), ⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 7, 11] (by decide)), ⟨(m.upC 3 0 [2, 7, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), ⟨(m.upC 3 0 [7, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [5, 6, 0] (by decide)), ⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [6, 0, 20] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [5, 6, 0] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 20] (by decide)), (m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [4, 7, 37] (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)), ⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [4, 7, 13] (by decide)), (m.upC 5 1 [4, 7, 37] (by decide))⟩, ⟨(m.upC 5 1 [4, 13, 21] (by decide)), (m.upC 5 1 [4, 13, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [4, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 37] (by decide)), (m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 4, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)), (m.upC 6 0 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 4, 14] (by decide)), (m.upC 6 1 [7, 4, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 4, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 7 0 [6, 5, 3] (by decide)), ⟨(m.upC 7 0 [6, 5, 15] (by decide)), (m.upC 7 0 [6, 5, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 5, 39] (by decide)), (m.upC 7 0 [6, 3, 15] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 23] (by decide)), (m.upC 7 0 [6, 3, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [6, 15, 23] (by decide)), ⟨(m.upC 7 0 [6, 15, 39] (by decide)), (m.upC 7 0 [6, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [5, 3, 15] (by decide)), (m.upC 7 0 [5, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [5, 3, 39] (by decide)), (m.upC 7 0 [5, 15, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)), ⟨(m.upC 7 0 [5, 23, 39] (by decide)), (m.upC 7 0 [3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [3, 15, 39] (by decide)), (m.upC 7 0 [3, 23, 39] (by decide))⟩, ⟨(m.upC 7 0 [15, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)), ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 15] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 23] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [5, 15, 23] (by decide)), (m.upC 7 1 [5, 15, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.upC 7 1 [3, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩, ⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩, ⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.upC 9 0 [8, 11, 13] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)), (m.upC 9 0 [8, 11, 41] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 25] (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), (m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)), ⟨(m.upC 9 1 [8, 13, 25] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)), (m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), ⟨(m.upC 11 1 [10, 15, 3] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)), ⟨(m.upC 12 0 [13, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)), (m.upC 12 1 [13, 4, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)), ⟨(m.upC 12 1 [8, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)), (m.upC 13 0 [15, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [15, 5, 29] (by decide)), (m.upC 13 0 [9, 5, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)), ⟨(m.upC 13 1 [12, 15, 5] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 29] (by decide)), (m.upC 13 1 [15, 5, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)), (m.upC 13 1 [9, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 6] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [15, 6, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)), (m.upC 14 1 [15, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 13, 11] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)), ⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)), ⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 7, 47] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)), ⟨(m.upC 19 0 [23, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), ⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.upC 19 1 [17, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)), (m.upC 19 1 [17, 23, 51] (by decide))⟩, ⟨(m.upC 19 1 [17, 27, 3] (by decide)), (m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)), ⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.upC 19 1 [23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [22, 28, 4] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)), (m.upC 21 0 [20, 23, 29] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 5] (by decide)), (m.upC 21 0 [20, 23, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 29, 5] (by decide)), (m.upC 21 0 [20, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 5, 53] (by decide)), (m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [23, 17, 5] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 29, 5] (by decide)), (m.upC 21 0 [23, 29, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 5, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 0 [29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 23, 17] (by decide)), (m.upC 21 1 [20, 23, 29] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [23, 17, 29] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 5] (by decide)), (m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 29, 5] (by decide)), ⟨(m.upC 21 1 [23, 29, 53] (by decide)), (m.upC 21 1 [23, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.upC 22 0 [23, 20, 6] (by decide)), (m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 22 0 [23, 6, 54] (by decide)), ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 30] (by decide)), (m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)), ⟨(m.upC 22 1 [23, 30, 6] (by decide)), (m.upC 22 1 [23, 30, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 55] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)), (m.upC 23 0 [22, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 7, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)), ⟨(m.upC 23 0 [19, 7, 55] (by decide)), (m.upC 23 0 [31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), ⟨(m.lowC 23 0 [21, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 19] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)), (m.upC 23 1 [22, 21, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 55] (by decide)), (m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)), (m.upC 23 1 [22, 19, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)), (m.upC 23 1 [21, 19, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩, ⟨(m.upC 24 0 [25, 26, 28] (by decide)), (m.upC 24 1 [25, 26, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 24 1 [25, 26, 8] (by decide)), ⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [26, 28, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [29, 17, 57] (by decide)), (m.upC 25 0 [29, 9, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 25 1 [24, 9, 57] (by decide)), ⟨(m.upC 25 1 [27, 29, 17] (by decide)), (m.upC 25 1 [27, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 17, 57] (by decide)), (m.upC 25 1 [27, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)), ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 26 0 (by decide)), ⟨(m.pinC 26 1 (by decide)), (m.upC 26 0 [10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [27, 30] (by decide))⟩, ⟨(m.upC 26 1 [27, 18] (by decide)), (m.upC 26 1 [27, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 30] (by decide)), (m.upC 26 1 [24, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 58] (by decide)), (m.upC 26 1 [30, 18] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [30, 10] (by decide)), (m.upC 26 1 [30, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10] (by decide)), (m.upC 26 1 [18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 26 1 [10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 25, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 24, 20] (by decide)), (m.upC 28 0 [29, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 20, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 24, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [29, 20, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 25] (by decide)), (m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)), ⟨(m.upC 29 0 [28, 31, 61] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 13, 61] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)), (m.upC 29 0 [21, 13, 61] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 29 0 [31, 25, 21, 13, 61] (by decide)), ⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.upC 29 1 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)), ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)), (m.upC 30 0 [28, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [26, 22, 14] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)), ⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩, ⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 15, 63] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)), (m.upC 31 1 [30, 29, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 23, 15] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)), ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)), ⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 37, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩, ⟨(m.upC 33 1 [37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 51] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)), ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.upC 35 0 [33, 43, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [39, 43, 51] (by decide)), (m.upC 35 0 [39, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.upC 35 0 [43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 39] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 43, 51] (by decide)), (m.upC 35 1 [34, 43, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)), (m.upC 35 1 [33, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 51] (by decide)), (m.upC 35 1 [33, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 35 1 [33, 43, 51] (by decide)), ⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [33, 51, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 43, 3] (by decide))⟩, ⟨(m.upC 35 1 [39, 51, 3] (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.upC 36 1 [37, 38, 44] (by decide))⟩, ⟨(m.upC 36 1 [37, 44, 52] (by decide)), (m.upC 36 1 [37, 44, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 36 1 [38, 44, 4] (by decide)), ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 53, 5] (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [33, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 33] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)), ⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.upC 37 1 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 1 [39, 33, 53] (by decide)), (m.upC 37 1 [39, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [39, 45, 53] (by decide)), ⟨(m.upC 37 1 [39, 45, 5] (by decide)), (m.upC 37 1 [39, 53, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [33, 45, 53] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩, ⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.upC 37 1 [45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 34, 54] (by decide)), (m.upC 38 0 [39, 34, 6] (by decide))⟩, ⟨(m.upC 38 0 [39, 54, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)), (m.upC 38 1 [39, 36, 6] (by decide))⟩, ⟨(m.upC 38 1 [39, 34, 46] (by decide)), (m.upC 38 1 [39, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 38 1 [39, 34, 6] (by decide)), ⟨(m.upC 38 1 [39, 46, 6] (by decide)), (m.upC 38 1 [39, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 0 [38, 37, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 55] (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 35, 47] (by decide)), (m.upC 39 0 [38, 35, 55] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 0 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), ⟨(m.upC 39 0 [37, 47, 55] (by decide)), (m.upC 39 0 [37, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 37, 35] (by decide)), ⟨(m.upC 39 1 [38, 37, 47] (by decide)), (m.upC 39 1 [38, 37, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 37, 7] (by decide)), (m.upC 39 1 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 55] (by decide)), (m.upC 39 1 [38, 35, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)), (m.upC 40 1 [41, 42, 44] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 44, 8] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 56] (by decide)), (m.upC 40 1 [42, 44, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)), ⟨(m.upC 40 1 [44, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)), (m.upC 41 0 [43, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [43, 33, 9] (by decide)), (m.upC 41 0 [43, 57, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 57] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 33] (by decide))⟩, ⟨(m.upC 41 1 [43, 33, 57] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 41 1 [45, 33, 57] (by decide)), ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)), (m.upC 42 0 [43, 34, 58] (by decide))⟩, ⟨(m.upC 42 0 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.pinC 44 0 (by decide)), ⟨(m.pinC 44 1 (by decide)), (m.upC 44 0 [60, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide)), (m.upC 44 1 [45, 46] (by decide))⟩, ⟨(m.upC 44 1 [45, 40] (by decide)), (m.upC 44 1 [45, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 40] (by decide)), ⟨(m.upC 44 1 [46, 36] (by decide)), (m.upC 44 1 [46, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 12] (by decide)), (m.upC 44 1 [40, 36] (by decide))⟩, ⟨(m.upC 44 1 [40, 60] (by decide)), (m.upC 44 1 [40, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [36, 60] (by decide)), ⟨(m.upC 44 1 [36, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 37] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 61] (by decide)), (m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [44, 41, 37] (by decide)), (m.upC 45 1 [44, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 61] (by decide)), (m.upC 45 1 [44, 37, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 46 0 [44, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)), ⟨(m.upC 46 1 [47, 44, 14] (by decide)), (m.upC 46 1 [44, 42, 38] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 38, 62] (by decide)), (m.upC 46 1 [44, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 43, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [43, 39, 63] (by decide)), (m.upC 47 0 [43, 39, 15] (by decide))⟩, ⟨(m.upC 47 0 [43, 63, 15] (by decide)), (m.upC 47 0 [39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)), ⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.upC 47 1 [43, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [39, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩, ⟨(m.upC 48 0 [49, 16] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [52, 32] (by decide))⟩, ⟨(m.upC 48 0 [52, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩, ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 33] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 55, 19] (by decide)), (m.upC 51 0 [55, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 54, 48] (by decide)), (m.upC 52 0 [53, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 1 [53, 54, 48] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [53, 48, 20] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩, ⟨(m.lowC 52 1 [53, 54, 60, 36, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 61, 37] (by decide)), (m.upC 53 0 [55, 61, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 37] (by decide)), (m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)), ⟨(m.upC 53 1 [52, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 37] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)), ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 22] (by decide)), (m.upC 54 0 [55, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 38, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 51] (by decide)), (m.upC 55 0 [54, 53, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 63] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 63, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 63, 23] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 55 0 [53, 51, 63] (by decide)), ⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 0 [53, 63, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 39, 23] (by decide)), (m.upC 55 0 [51, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [51, 63, 23] (by decide)), ⟨(m.upC 55 0 [51, 39, 23] (by decide)), (m.upC 55 0 [63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 23] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 39] (by decide)), (m.upC 55 1 [53, 63, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 40, 24] (by decide)), (m.upC 56 1 [57, 58, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [57, 48, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 48, 24] (by decide)), (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)), ⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 41] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)), ⟨(m.upC 57 1 [56, 61, 25] (by decide)), (m.upC 57 1 [56, 41, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), (m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.upC 59 0 [57, 63, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.upC 59 0 [63, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 63, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), ⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.upC 60 0 [61, 44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 28] (by decide)), (m.upC 60 1 [61, 62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)), ⟨(m.upC 60 1 [61, 52, 44] (by decide)), (m.upC 60 1 [61, 44, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 52, 44] (by decide))⟩, ⟨(m.upC 60 1 [62, 44, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [63, 57, 53] (by decide)), (m.upC 61 0 [63, 57, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 53, 29] (by decide)), (m.upC 61 0 [57, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 63, 57] (by decide)), (m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), ⟨(m.upC 61 1 [57, 53, 45] (by decide)), (m.upC 61 1 [57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)), ⟨(m.upC 63 0 [62, 61, 31] (by decide)), (m.upC 63 0 [62, 59, 55] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [59, 55, 47] (by decide)), (m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)), ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))⟩⟩, ⟨⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 47] (by decide)), (m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 47] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.conC 5 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 9 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨⟨(m.bitC 3 2 (by decide)), (m.bitC 3 3 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), (m.bitC 3 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.bitC 5 0 (by decide)), ⟨(m.bitC 5 1 (by decide)), (m.bitC 5 2 (by decide))⟩⟩, ⟨⟨(m.bitC 5 3 (by decide)), (m.bitC 5 4 (by decide))⟩, ⟨(m.bitC 5 5 (by decide)), (m.bitC 6 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 (by decide)), ⟨(m.bitC 6 2 (by decide)), (m.bitC 6 4 (by decide))⟩⟩, ⟨⟨(m.bitC 7 0 (by decide)), (m.bitC 8 1 (by decide))⟩, ⟨(m.bitC 8 2 (by decide)), (m.bitC 9 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 (by decide)), ⟨(m.bitC 9 2 (by decide)), (m.bitC 9 3 (by decide))⟩⟩, ⟨⟨(m.bitC 9 4 (by decide)), (m.bitC 14 1 (by decide))⟩, ⟨(m.bitC 14 3 (by decide)), (m.bitC 15 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 15 1 (by decide)), (m.bitC 15 2 (by decide))⟩, ⟨(m.bitC 15 3 (by decide)), (m.bitC 17 0 (by decide))⟩⟩, ⟨⟨(m.bitC 17 1 (by decide)), (m.bitC 17 2 (by decide))⟩, ⟨(m.bitC 17 3 (by decide)), (m.bitC 17 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.bitC 17 5 (by decide)), ⟨(m.bitC 19 0 (by decide)), (m.bitC 20 0 (by decide))⟩⟩, ⟨⟨(m.bitC 20 1 (by decide)), (m.bitC 20 2 (by decide))⟩, ⟨(m.bitC 20 4 (by decide)), (m.bitC 20 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 3 (by decide)), ⟨(m.bitC 23 0 (by decide)), (m.bitC 23 1 (by decide))⟩⟩, ⟨⟨(m.bitC 23 2 (by decide)), (m.bitC 23 3 (by decide))⟩, ⟨(m.bitC 23 4 (by decide)), (m.bitC 23 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 1 (by decide)), ⟨(m.bitC 28 0 (by decide)), (m.bitC 29 1 (by decide))⟩⟩, ⟨⟨(m.bitC 29 2 (by decide)), (m.bitC 29 3 (by decide))⟩, ⟨(m.bitC 29 4 (by decide)), (m.bitC 33 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 (by decide)), (m.bitC 33 2 (by decide))⟩, ⟨(m.bitC 33 3 (by decide)), (m.bitC 33 4 (by decide))⟩⟩, ⟨⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.bitC 34 4 (by decide)), ⟨(m.bitC 34 5 (by decide)), (m.bitC 39 0 (by decide))⟩⟩, ⟨⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩, ⟨(m.bitC 39 3 (by decide)), (m.bitC 39 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 0 (by decide)), ⟨(m.bitC 43 1 (by decide)), (m.bitC 43 2 (by decide))⟩⟩, ⟨⟨(m.bitC 43 3 (by decide)), (m.bitC 44 1 (by decide))⟩, ⟨(m.bitC 44 2 (by decide)), (m.conC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 (by decide)), ⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩⟩, ⟨⟨(m.bitC 51 0 (by decide)), (m.bitC 51 1 (by decide))⟩, ⟨(m.bitC 51 2 (by decide)), (m.bitC 51 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 51 4 (by decide)), (m.bitC 51 5 (by decide))⟩, ⟨(m.bitC 53 0 (by decide)), (m.bitC 53 1 (by decide))⟩⟩, ⟨⟨(m.bitC 53 2 (by decide)), (m.bitC 53 3 (by decide))⟩, ⟨(m.bitC 53 4 (by decide)), (m.bitC 53 5 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 54 0 (by decide)), ⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 54 5 (by decide))⟩, ⟨(m.bitC 56 0 (by decide)), (m.bitC 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 56 2 (by decide)), ⟨(m.bitC 57 0 (by decide)), (m.bitC 57 1 (by decide))⟩⟩, ⟨⟨(m.bitC 57 2 (by decide)), (m.bitC 57 3 (by decide))⟩, ⟨(m.bitC 57 4 (by decide)), (m.bitC 57 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.bitC 60 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.conC 6 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 63 1 (by decide)), (m.poolC true [7, 19] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21] [16] 0 0 (by decide)), (m.poolC true [7, 21] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 21] [32] 0 0 (by decide)), (m.poolC true [7, 21] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [7, 22] [16] 1 0 (by decide)), (m.poolC true [7, 22] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 31] [16] 1 0 (by decide)), ⟨(m.poolC true [7, 31] [32] 0 1 (by decide)), (m.poolC true [7, 35] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 35] [16] 1 0 (by decide)), (m.poolC true [7, 35] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 35] [32] 0 1 (by decide)), (m.poolC true [7, 37] [16] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 37] [16] 1 0 (by decide)), ⟨(m.poolC true [7, 37] [32] 0 1 (by decide)), (m.poolC true [7, 38] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 41] [32] 0 0 (by decide)), (m.poolC true [7, 47] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [7, 47] [32] 0 1 (by decide)), (m.poolC true [7, 55] [16] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 55] [16] 1 0 (by decide)), ⟨(m.poolC true [7, 55] [32] 0 0 (by decide)), (m.poolC true [7, 55] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 31] [32] 0 1 (by decide)), (m.poolC true [19, 21] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [19, 21] [32] 0 0 (by decide)), (m.poolC true [19, 22] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [19, 25] [32] 0 0 (by decide)), (m.poolC true [19, 35] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [21, 22] [16] 0 0 (by decide)), (m.poolC true [21, 22] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 22] [32] 0 0 (by decide)), (m.poolC true [21, 22] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [21, 25] [32] 0 0 (by decide)), (m.poolC true [21, 31] [32] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.poolC true [21, 35] [16] 0 0 (by decide)), ⟨(m.poolC true [21, 35] [16] 1 0 (by decide)), (m.poolC true [21, 35] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 35] [32] 0 1 (by decide)), (m.poolC true [21, 37] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 37] [16] 1 0 (by decide)), (m.poolC true [21, 37] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 38] [16] 0 0 (by decide)), ⟨(m.poolC true [21, 55] [16] 0 0 (by decide)), (m.poolC true [21, 55] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 55] [32] 0 0 (by decide)), (m.poolC true [21, 55] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [22, 55] [16] 1 0 (by decide)), (m.poolC true [31, 35] [32] 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 37] [16] 0 0 (by decide)), ⟨(m.poolC true [35, 37] [32] 0 0 (by decide)), (m.poolC true [35, 37] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 38] [32] 0 1 (by decide)), (m.poolC true [35, 41] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [35, 55] [16] 0 0 (by decide)), (m.poolC true [35, 55] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 55] [32] 0 0 (by decide)), (m.poolC true [35, 55] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [35, 59] [32] 0 1 (by decide)), (m.poolC true [37, 55] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [37, 55] [32] 0 1 (by decide)), (m.poolC true [41, 55] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [47, 55] [16] 1 0 (by decide)), (m.poolC true [7, 11, 19] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 11, 21] [] 0 0 (by decide)), ⟨(m.poolC true [7, 11, 22] [] 0 0 (by decide)), (m.poolC true [7, 11, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 11, 37] [] 0 0 (by decide)), (m.poolC true [7, 11, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 11, 55] [] 0 0 (by decide)), (m.poolC true [7, 11, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 13, 19] [] 0 0 (by decide)), (m.poolC true [7, 13, 21] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 13, 22] [] 0 0 (by decide)), (m.poolC true [7, 13, 25] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 13, 31] [] 0 0 (by decide)), (m.poolC true [7, 13, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 13, 38] [] 0 0 (by decide)), (m.poolC true [7, 13, 41] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 13, 47] [] 0 0 (by decide)), ⟨(m.poolC true [7, 13, 55] [] 0 0 (by decide)), (m.poolC true [7, 13, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 13, 61] [] 0 0 (by decide)), (m.poolC true [7, 14, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 19, 21] [] 0 0 (by decide)), (m.poolC true [7, 19, 22] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 19, 28] [] 0 0 (by decide)), (m.poolC true [7, 19, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 19, 37] [] 0 0 (by decide)), (m.poolC true [7, 19, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 19, 47] [] 0 0 (by decide)), (m.poolC true [7, 19, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 19, 61] [] 0 0 (by decide)), (m.poolC true [7, 21, 22] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.poolC true [7, 21, 25] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 31] [] 0 0 (by decide)), (m.poolC true [7, 21, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 21, 37] [] 0 0 (by decide)), (m.poolC true [7, 21, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 41] [] 0 0 (by decide)), (m.poolC true [7, 21, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 21, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 59] [] 0 0 (by decide)), (m.poolC true [7, 21, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 21, 62] [] 0 0 (by decide)), (m.poolC true [7, 22, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 35] [] 0 0 (by decide)), (m.poolC true [7, 22, 37] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 22, 38] [] 0 0 (by decide)), ⟨(m.poolC true [7, 22, 41] [] 0 0 (by decide)), (m.poolC true [7, 22, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 22, 55] [] 0 0 (by decide)), (m.poolC true [7, 22, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 61] [] 0 0 (by decide)), (m.poolC true [7, 22, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 25, 31] [] 0 0 (by decide)), (m.poolC true [7, 25, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 25, 37] [] 0 0 (by decide)), (m.poolC true [7, 25, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 25, 55] [] 0 0 (by decide)), (m.poolC true [7, 25, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 28, 35] [] 0 0 (by decide)), (m.poolC true [7, 28, 37] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 28, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 35] [] 0 0 (by decide)), (m.poolC true [7, 31, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 31, 55] [] 0 0 (by decide)), (m.poolC true [7, 31, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 61] [] 0 0 (by decide)), (m.poolC true [7, 35, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 35, 38] [] 0 0 (by decide)), ⟨(m.poolC true [7, 35, 41] [] 0 0 (by decide)), (m.poolC true [7, 35, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 35, 55] [] 0 0 (by decide)), (m.poolC true [7, 35, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 35, 61] [] 0 0 (by decide)), (m.poolC true [7, 35, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 37, 41] [] 0 0 (by decide)), ⟨(m.poolC true [7, 37, 47] [] 0 0 (by decide)), (m.poolC true [7, 37, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 37, 59] [] 0 0 (by decide)), (m.poolC true [7, 37, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 37, 62] [] 0 0 (by decide)), (m.poolC true [7, 38, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 38, 55] [] 0 0 (by decide)), (m.poolC true [7, 41, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 41, 55] [] 0 0 (by decide)), (m.poolC true [7, 41, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 42, 55] [] 0 0 (by decide)), (m.poolC true [7, 47, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 47, 59] [] 0 0 (by decide)), (m.poolC true [7, 47, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 55, 59] [] 0 0 (by decide)), ⟨(m.poolC true [7, 55, 61] [] 0 0 (by decide)), (m.poolC true [7, 55, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 59, 61] [] 0 0 (by decide)), (m.poolC true [11, 13, 21] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 13, 35] [] 0 0 (by decide)), (m.poolC true [11, 14, 21] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 14, 55] [] 0 0 (by decide)), ⟨(m.poolC true [11, 14, 59] [] 0 0 (by decide)), (m.poolC true [11, 19, 21] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 19, 41] [] 0 0 (by decide)), (m.poolC true [11, 19, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 21, 22] [] 0 0 (by decide)), (m.poolC true [11, 21, 35] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 21, 37] [] 0 0 (by decide)), ⟨(m.poolC true [11, 21, 41] [] 0 0 (by decide)), (m.poolC true [11, 21, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 21, 55] [] 0 0 (by decide)), (m.poolC true [11, 22, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 25, 55] [] 0 0 (by decide)), (m.poolC true [11, 31, 35] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 31, 41] [] 0 0 (by decide)), (m.poolC true [11, 35, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 35, 55] [] 0 0 (by decide)), (m.poolC true [11, 35, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 37, 55] [] 0 0 (by decide)), (m.poolC true [11, 41, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 47, 55] [] 0 0 (by decide)), (m.poolC true [11, 55, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [13, 14, 61] [] 0 0 (by decide)), ⟨(m.poolC true [13, 19, 21] [] 0 0 (by decide)), (m.poolC true [13, 19, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 19, 47] [] 0 0 (by decide)), (m.poolC true [13, 19, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 19, 61] [] 0 0 (by decide)), (m.poolC true [13, 21, 22] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 21, 35] [] 0 0 (by decide)), (m.poolC true [13, 21, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 21, 41] [] 0 0 (by decide)), (m.poolC true [13, 21, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 21, 61] [] 0 0 (by decide)), (m.poolC true [13, 22, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 22, 37] [] 0 0 (by decide)), (m.poolC true [13, 25, 41] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 25, 47] [] 0 0 (by decide)), ⟨(m.poolC true [13, 25, 59] [] 0 0 (by decide)), (m.poolC true [13, 28, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 31, 35] [] 0 0 (by decide)), (m.poolC true [13, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 31, 55] [] 0 0 (by decide)), (m.poolC true [13, 35, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 35, 55] [] 0 0 (by decide)), (m.poolC true [13, 37, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 37, 55] [] 0 0 (by decide)), (m.poolC true [13, 37, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 38, 55] [] 0 0 (by decide)), (m.poolC true [13, 41, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 41, 61] [] 0 0 (by decide)), (m.poolC true [13, 47, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.poolC true [13, 47, 62] [] 0 0 (by decide)), ⟨(m.poolC true [13, 55, 61] [] 0 0 (by decide)), (m.poolC true [14, 19, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 21, 22] [] 0 0 (by decide)), (m.poolC true [14, 21, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 21, 47] [] 0 0 (by decide)), (m.poolC true [14, 21, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 22, 55] [] 0 0 (by decide)), ⟨(m.poolC true [14, 35, 55] [] 0 0 (by decide)), (m.poolC true [14, 47, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 21, 22] [] 0 0 (by decide)), (m.poolC true [19, 21, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 21, 55] [] 0 0 (by decide)), (m.poolC true [19, 22, 31] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [19, 31, 35] [] 0 0 (by decide)), ⟨(m.poolC true [19, 35, 37] [] 0 0 (by decide)), (m.poolC true [19, 35, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 35, 47] [] 0 0 (by decide)), (m.poolC true [19, 35, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 35, 59] [] 0 0 (by decide)), (m.poolC true [19, 35, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [19, 35, 62] [] 0 0 (by decide)), (m.poolC true [19, 38, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 55, 61] [] 0 0 (by decide)), (m.poolC true [21, 22, 25] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 22, 31] [] 0 0 (by decide)), (m.poolC true [21, 22, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 37] [] 0 0 (by decide)), (m.poolC true [21, 22, 38] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [21, 22, 41] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 42] [] 0 0 (by decide)), (m.poolC true [21, 22, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 22, 55] [] 0 0 (by decide)), (m.poolC true [21, 22, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 61] [] 0 0 (by decide)), (m.poolC true [21, 31, 35] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 31, 37] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 38] [] 0 0 (by decide)), (m.poolC true [21, 31, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 35, 37] [] 0 0 (by decide)), (m.poolC true [21, 35, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 35, 41] [] 0 0 (by decide)), (m.poolC true [21, 35, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 35, 55] [] 0 0 (by decide)), ⟨(m.poolC true [21, 35, 59] [] 0 0 (by decide)), (m.poolC true [21, 35, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 35, 62] [] 0 0 (by decide)), (m.poolC true [21, 37, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 37, 55] [] 0 0 (by decide)), (m.poolC true [21, 37, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 38, 42] [] 0 0 (by decide)), (m.poolC true [21, 38, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 38, 55] [] 0 0 (by decide)), (m.poolC true [21, 38, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 41, 47] [] 0 0 (by decide)), (m.poolC true [21, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 41, 59] [] 0 0 (by decide)), (m.poolC true [21, 41, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [21, 41, 62] [] 0 0 (by decide)), ⟨(m.poolC true [21, 47, 55] [] 0 0 (by decide)), (m.poolC true [21, 47, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 55, 59] [] 0 0 (by decide)), (m.poolC true [22, 31, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 35, 55] [] 0 0 (by decide)), (m.poolC true [22, 37, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [22, 55, 59] [] 0 0 (by decide)), (m.poolC true [25, 31, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 35, 38] [] 0 0 (by decide)), (m.poolC true [25, 35, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 35, 59] [] 0 0 (by decide)), (m.poolC true [25, 35, 61] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 38, 55] [] 0 0 (by decide)), ⟨(m.poolC true [25, 41, 55] [] 0 0 (by decide)), (m.poolC true [25, 47, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 31, 47] [] 0 0 (by decide)), (m.poolC true [28, 31, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 35, 55] [] 0 0 (by decide)), (m.poolC true [31, 35, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 35, 61] [] 0 0 (by decide)), (m.poolC true [31, 37, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 41, 55] [] 0 0 (by decide)), (m.poolC true [31, 41, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 47, 55] [] 0 0 (by decide)), (m.poolC true [31, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 37, 38] [] 0 0 (by decide)), (m.poolC true [35, 37, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [35, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [35, 38, 55] [] 0 0 (by decide)), (m.poolC true [35, 41, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 41, 61] [] 0 0 (by decide)), (m.poolC true [35, 47, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 55, 59] [] 0 0 (by decide)), (m.poolC true [35, 55, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 55, 62] [] 0 0 (by decide)), (m.poolC true [35, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [41, 47, 55] [] 0 0 (by decide)), (m.poolC true [41, 55, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [41, 55, 62] [] 0 0 (by decide)), (m.poolC false [3] [] 0 0 (by decide))⟩, ⟨(m.poolC false [5] [] 0 0 (by decide)), (m.poolC false [6] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [9] [] 0 0 (by decide)), ⟨(m.poolC false [15] [] 0 0 (by decide)), (m.poolC false [17] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [20] [] 0 0 (by decide)), (m.poolC false [23] [] 0 0 (by decide))⟩, ⟨(m.poolC false [29] [] 0 0 (by decide)), (m.poolC false [33] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC false [34] [] 0 0 (by decide)), (m.poolC false [39] [] 0 0 (by decide))⟩, ⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [51] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [53] [] 0 0 (by decide)), (m.poolC false [54] [] 0 0 (by decide))⟩, ⟨(m.poolC false [57] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
end Cert012356
namespace Q7.Orbit012356
open Cert012356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 26, 44, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012356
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
namespace Packed012356
open Replay
def leaf (v : Nat) : Store := .tip (readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738238467) (leaf 1275109379)) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 78624276406403) (leaf 83022322917507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 92919001325703) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789)))))) (.fork (.fork (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 6198790635083801870468) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)) (.fork (leaf 7379454317793767399556) (leaf 1138699))))) (.fork (.fork (.fork (leaf 8247209713667) (.fork (leaf 23640372502531) (leaf 23640506720259))) (.fork (.fork (leaf 78624544874627) (leaf 85221614641283)) (.fork (leaf 94017707663491) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94017841881219)) (.fork (leaf 111610027925635) (leaf 94018647187587))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 42332338626571) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 81000834017453136398098436))) (.fork (.fork (leaf 86321394720907) (leaf 112709673787531)) (.fork (leaf 95118293049483) (leaf 112710479093899))))) (.fork (.fork (.fork (leaf 112711552835723) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))))) (.fork (.fork (.fork (.fork (leaf 7527046286980976582788) (.fork (leaf 1171471) (leaf 43431850270731))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044590043142)) (.fork (leaf 87420906365067) (leaf 96216999387275))))) (.fork (.fork (.fork (leaf 113809185431691) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 6420178585566483398790)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574581174410) (leaf 7600842271574581174406)) (.fork (leaf 7600842271574514024582) (leaf 1187857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 26939175854093))) (.fork (.fork (leaf 44531361898509) (leaf 18143082831881)) (.fork (leaf 26939175854089) (leaf 44531361898505)))) (.fork (.fork (leaf 26940249612303) (.fork (leaf 44532435656719) (leaf 44533509398543))) (.fork (.fork (leaf 18143082815497) (leaf 26939175837705)) (.fork (leaf 44531361882121) (leaf 26940249612301))))) (.fork (.fork (.fork (leaf 44532435656717) (.fork (leaf 44533509398541) (leaf 26940249612297))) (.fork (.fork (leaf 44532435656713) (leaf 44533509398537)) (.fork (leaf 44533509529617) (leaf 82209907429028706310520840)))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (.fork (leaf 88520417992841) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 97317584773263)))))) (.fork (.fork (.fork (.fork (leaf 114909770817679) (.fork (leaf 114910844559503) (leaf 88520417976457))) (.fork (.fork (leaf 97316510998665) (leaf 114908697043081)) (.fork (leaf 97317584773261) (leaf 114909770817677)))) (.fork (.fork (.fork (leaf 114910844559501) (leaf 97317584773257)) (.fork (leaf 114909770817673) (leaf 114910844559497))) (.fork (.fork (leaf 114910844690577) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 7748434236364146507923) (leaf 15944596496403))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 29139004465171) (leaf 46731190509587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801122323) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 83418980840616371656237060)) (.fork (leaf 86321931657363) (leaf 99516071190675))))) (.fork (.fork (.fork (leaf 117108257235091) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 117110136283283) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074))) (.fork (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 100615582834835)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 100615985488007) (leaf 118209782210711)))) (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 18143619751945))) (.fork (.fork (leaf 48930482233365) (leaf 48929945329673)) (.fork (leaf 48930482233353) (leaf 88520954929301))))) (.fork (.fork (.fork (leaf 84122774184073) (.fork (leaf 88520954929289) (leaf 119307280507017))) (.fork (.fork (leaf 88520954912905) (leaf 101715094446217)) (.fork (leaf 119307280490633) (leaf 101715631349897)))) (.fork (.fork (.fork (leaf 119307817394313) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))))) (.fork (.fork (.fork (.fork (.fork (leaf 50029859676187) (.fork (leaf 50031738724379) (leaf 120407194837147))) (.fork (.fork (leaf 120407060603027) (leaf 120407060603019)) (.fork (leaf 120409073885339) (leaf 120407194820755)))) (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 1286173))) (.fork (.fork (leaf 18143888187405) (leaf 33537319477269)) (.fork (leaf 33537319477261) (leaf 33537050976269))))) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186381) (leaf 88521223348365)) (.fork (leaf 103914654638229) (leaf 103914654638221)))) (.fork (.fork (.fork (leaf 121506840682637) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730829))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454287))) (.fork (.fork (leaf 18144022421519) (leaf 34636831121423)) (.fork (leaf 52229017165839) (leaf 86441664369572614550798358)))) (.fork (.fork (.fork (leaf 88521357582479) (leaf 105014166282383)) (.fork (leaf 122606352326799) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 53328528793625)))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 53330676293661) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87045020344130017658339344) (.fork (leaf 87046200935750735069642768) (leaf 87046201075363972919820312))) (.fork (.fork (leaf 87046201075363972785569808) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 106113677910173)))) (.fork (.fork (leaf 123705863954589) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201))))) (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 7084274890716363292816)))) (.fork (.fork (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008))) (.fork (.fork (leaf 8265006124671490523280) (leaf 54428308889603)) (.fork (leaf 54428711542787) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (.fork (leaf 29140078370853) (leaf 88253503491431971867082756)) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 88255274414894044227608580))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)) (.fork (leaf 30239724216359) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 8486285992611741450374) (leaf 1384489))) (.fork (.fork (leaf 57727112241189) (leaf 26940786647049)) (.fork (leaf 57727649128485) (leaf 57728185999397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112224777) (.fork (leaf 57727649128457) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 97318121824421) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 97318121824393)))) (.fork (.fork (leaf 128104984289447) (.fork (leaf 128104447402121) (leaf 101716705222821))) (.fork (.fork (leaf 97318121808009) (leaf 128104984289445)) (.fork (leaf 101716168319113) (leaf 128105521160357))))) (.fork (.fork (.fork (leaf 128104447385737) (.fork (leaf 101716705222793) (leaf 128105521225897))) (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 90067113590792198824411146) (leaf 90068884532267570048622626)))))) (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 90068884532266470469812234) (leaf 102816082665643))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649227)) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810658)))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 26941055131685) (leaf 33538393350187)) (.fork (leaf 26941055131661) (leaf 59926672416811))))) (.fork (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403964941) (leaf 33538393350181)))) (.fork (.fork (.fork (leaf 26941055082509) (leaf 59926672416805)) (.fork (leaf 33538393350157) (leaf 59927477755949))) (.fork (.fork (leaf 59926672416781) (leaf 33538124849165)) (.fork (leaf 59927477723173) (leaf 59926403915789)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59927477723149) (.fork (leaf 97318390292645) (leaf 103915728511147))) (.fork (.fork (leaf 97318390292621) (leaf 130304007577771)) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (.fork (leaf 130303739125901) (leaf 103915728511141)) (.fork (leaf 97318390243469) (leaf 130304007577765))))) (.fork (.fork (.fork (leaf 103915728511117) (.fork (leaf 130304812916909) (leaf 130304007577741))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109)))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349391) (leaf 61026184060971)))))) (.fork (.fork (.fork (.fork (leaf 61026184060943) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 97318524510375)) (.fork (leaf 105015240155307) (leaf 97318524510351)))) (.fork (.fork (leaf 131403519221931) (.fork (leaf 105015240155279) (leaf 131404458762415))) (.fork (.fork (leaf 131403519221903) (leaf 96218744414351)) (.fork (leaf 105015105904783) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 131403384938639) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416622121))) (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62126769446959) (leaf 62125695688721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 35737416572945)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929))) (.fork (.fork (leaf 91880723694654925561987088) (leaf 91882494649641645491191848)) (.fork (leaf 91882494582086001678942224) (leaf 91882494649641645491191824))))) (.fork (.fork (.fork (leaf 91882494649641645491159056) (.fork (leaf 91882494649641645356941328) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751783081)))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 106114751783057) (leaf 132503030849681))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 7084346957107568115856)))) (.fork (.fork (leaf 8855301943827497320616) (.fork (leaf 8855234388183685070992) (leaf 8855301943827497320592))) (.fork (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096)) (.fork (leaf 32439284441139) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 100617462112403) (.fork (leaf 133602945179827) (leaf 102816619585683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163411)) (.fork (leaf 8929061900174174208146) (leaf 1482805)))) (.fork (.fork (.fork (leaf 33538661834789) (leaf 33538661720085)) (.fork (leaf 64325524299813) (leaf 64325524299797))) (.fork (.fork (leaf 64324987297813) (leaf 103915996995749)) (.fork (leaf 99517816152213) (leaf 134702322573477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573461) (.fork (leaf 103916265447589) (leaf 101716973625493))) (.fork (.fork (leaf 134702591025317) (leaf 134702591025301)) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268))))) (.fork (.fork (.fork (leaf 54) (.fork (leaf 182) (leaf 7986405399))) (.fork (.fork (leaf 767558489956262898957153517590) (leaf 12819308727)) (.fork (leaf 12416639143) (leaf 12416639127)))) (.fork (.fork (.fork (leaf 12819292339) (leaf 12282388647)) (.fork (leaf 16577388723) (leaf 12819292327))) (.fork (.fork (leaf 12819292311) (leaf 16577454263)) (.fork (leaf 12282290327) (leaf 16577388711)))))) (.fork (.fork (.fork (.fork (leaf 16577388695) (.fork (leaf 74355948497810652570894486) (leaf 31339772813353))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 33539064487979) (leaf 33539064422427))) (.fork (.fork (leaf 67624059232299) (leaf 94905178124558541550665754)) (.fork (leaf 105016045559979) (leaf 103916399648939)))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 138001394393259)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 35738222026805) (leaf 35738222026797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738222026781) (.fork (leaf 68723839311931) (leaf 33539064504349))) (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860061) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311901))) (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724))))) (.fork (.fork (.fork (leaf 95509714830349899516968988) (.fork (leaf 106115557187765) (leaf 106115557187741))) (.fork (.fork (leaf 139101174472891) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (.fork (leaf 139100906021021) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 103915996946589)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 139100905971869) (leaf 139100905906333))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)))) (.fork (.fork (.fork (leaf 9298023808193998979228) (leaf 34638576148527)) (.fork (leaf 34638307647519) (leaf 106115691405495))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 105015911309487))))) (.fork (.fork (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 1581121) (leaf 35738356260897)))) (.fork (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 70922862567457) (leaf 70922862469153))) (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 141300197744829) (leaf 106115691323553))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141300197744817) (.fork (leaf 141300197744801) (leaf 106115557171377))) (.fork (.fork (leaf 106115557105825) (leaf 141300197728433)) (.fork (leaf 141300197728417) (leaf 106115288670369)))) (.fork (.fork (leaf 141300197630113) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 97926681115943860034904130))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 8412670172896167502018)))) (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))) (.fork (.fork (leaf 8412670172895966150788) (leaf 1630279)) (.fork (leaf 47834058006599) (leaf 98531217821735768226848834))))) (.fork (.fork (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393151111)) (.fork (leaf 8486466157489772093634) (leaf 7896134315035445444742)))) (.fork (.fork (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422)) (.fork (leaf 8486466157489704943750) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 40136939708425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 48933703852101)))) (.fork (.fork (leaf 57729796874309) (.fork (leaf 44535120437257) (leaf 57730333745221))) (.fork (.fork (leaf 48933166948361) (leaf 57729259970569)) (.fork (leaf 57730333810761) (leaf 48933703852041))))) (.fork (.fork (.fork (leaf 57729796874249) (.fork (leaf 57730333745161) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 119311039013061)) (.fork (leaf 128107132035269) (leaf 114912455598217)))))) (.fork (.fork (.fork (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128106595131529))) (.fork (.fork (leaf 128107668971721) (leaf 119311039013001)) (.fork (leaf 128107132035209) (leaf 128107668906121)))) (.fork (.fork (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320)) (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480))) (.fork (.fork (leaf 8560262142083443753096) (leaf 120410416455883)) (.fork (leaf 129207314784459) (leaf 120410282221707))))) (.fork (.fork (.fork (leaf 120410416439435) (.fork (leaf 8634004080183119200394) (leaf 1679437))) (.fork (.fork (leaf 44535388921869) (leaf 59928551710789)) (.fork (leaf 42336231399437) (leaf 59928820162629)))) (.fork (.fork (.fork (leaf 44535388872717) (leaf 51132727140365)) (.fork (leaf 59928820162573) (leaf 59929625468997))) (.fork (.fork (leaf 51132458639373) (leaf 59928551661581)) (.fork (leaf 114912724082885) (leaf 130306155323595)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724082829) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130305886871693) (leaf 121510062301381)) (.fork (leaf 130306155323589) (leaf 114912724033677)))) (.fork (.fork (leaf 130306960662733) (.fork (leaf 121510062301325) (leaf 130306155323533))) (.fork (.fork (leaf 130306960629957) (leaf 121509793800333)) (.fork (leaf 130305886822541) (leaf 130306960629901))))) (.fork (.fork (.fork (leaf 8707854109071898132676) (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260))) (.fork (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212)) (.fork (leaf 8707854109071898083468) (leaf 1695823)))) (.fork (.fork (.fork (leaf 61028331806791) (leaf 44535523106831)) (.fork (leaf 61028331806735) (leaf 61028197523471))) (.fork (.fork (leaf 114912858300615) (leaf 114912858300559)) (.fork (leaf 122609573945543) (leaf 131405666967751)))))) (.fork (.fork (.fork (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 131405666967695))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131405532717199) (leaf 131406606491847)))) (.fork (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791))) (.fork (.fork (leaf 8781650092566125297862) (leaf 8191291231262545068174)) (.fork (leaf 8781587041621250719886) (leaf 8781650092566125297806))))) (.fork (.fork (.fork (leaf 8781650092566125265038) (.fork (leaf 8781650092016033906830) (leaf 1712209))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298487312)) (.fork (leaf 101553901350691461298454544) (leaf 101553901350691461164236816))))) (.fork (.fork (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)))) (.fork (.fork (.fork (leaf 8855446076609906966672) (leaf 8855446076609906933904)) (.fork (leaf 8855446076609772716176) (leaf 120410953392339))) (.fork (.fork (leaf 133605361361107) (leaf 120410819158163)) (.fork (leaf 133605361377491) (leaf 120410953375891))))) (.fork (.fork (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 1744981))) (.fork (.fork (leaf 48933972369477) (leaf 64327403610181)) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 119311307530437)) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (.fork (leaf 134704470319253) (leaf 121510599237829)) (.fork (leaf 134704738771141) (leaf 119311307415701))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 134704470204565))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 48934106587207))) (.fork (.fork (leaf 52232775721031) (leaf 65426915254343)) (.fork (leaf 48934106488855) (leaf 119311441748167))))) (.fork (.fork (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798001593970114710) (leaf 1777753)))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)))) (.fork (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90) (.fork (leaf 218) (leaf 8255135771))) (.fork (.fork (leaf 856691382891383663476418887706) (leaf 14967087323)) (.fork (leaf 14832853203) (leaf 14832853195)))) (.fork (.fork (leaf 14967070931) (.fork (leaf 14967070923) (leaf 16846151899))) (.fork (.fork (leaf 14967070875) (leaf 14698569931)) (.fork (leaf 16846119123) (leaf 14698569883))))) (.fork (.fork (.fork (leaf 16846119115) (.fork (leaf 14698504347) (leaf 75566055071195379099320474))) (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (.fork (leaf 121510733455565) (leaf 121510733455517)) (.fork (leaf 139103053766861) (leaf 121510733389981))) (.fork (.fork (leaf 139103053766813) (leaf 52232909938719)) (.fork (leaf 123710025195735) (leaf 123710025195727)))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 122610245099727))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612367) (leaf 122610245034143)))) (.fork (.fork (leaf 140202699612319) (.fork (leaf 1843297) (leaf 53332690018337))) (.fork (.fork (leaf 70925010280529) (leaf 53332287299617)) (.fork (leaf 70925010280481) (leaf 70925010214945))))) (.fork (.fork (.fork (leaf 123710025179297) (.fork (leaf 141302345490641) (leaf 123710025113761))) (.fork (.fork (leaf 141302345490593) (leaf 123709890961617)) (.fork (leaf 123709890896033) (leaf 141302345441489)))) (.fork (.fork (.fork (leaf 123709622460577) (leaf 141302345441441)) (.fork (leaf 141302345375905) (leaf 9445746397716005191888))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746396616225063072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (.fork (leaf 7181475939) (leaf 6778806339)) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 73148646198864834995962018) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (.fork (leaf 61029808365639) (leaf 56631493189671)) (.fork (leaf 131407277777123) (leaf 135805324288227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 127008828350631) (leaf 9076870068535266164902)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243881) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))) (.fork (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751456828358694338600))) (.fork (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)))) (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084387) (leaf 59930565173291))) (.fork (.fork (leaf 61030076801067) (leaf 131407546245347)) (.fork (leaf 138004616012003) (leaf 130307900334283))))) (.fork (.fork (.fork (leaf 130307900334251) (.fork (leaf 138004750229731) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728683) (leaf 129207851638955)) (.fork (leaf 9224444023324234301610) (leaf 1941613)))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623630434348) (leaf 110016824868412175078228012))) (.fork (.fork (leaf 110016824881924623227781164) (leaf 139104396091627)) (.fork (leaf 132507057873101) (leaf 132507057873069)))) (.fork (.fork (leaf 139104127639725) (.fork (leaf 130307900154029) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062))) (.fork (.fork (leaf 110621361578709332299202606) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 140203773485231) (leaf 140203773255855)) (.fork (leaf 9372026984762366017742) (leaf 9372026984762366017710))))) (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 70926084202605)))) (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 70926084202601) (leaf 62129856913489))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202577)) (.fork (leaf 70926084202545) (leaf 62129856716849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 62129722695729))) (.fork (.fork (leaf 70926084186193) (leaf 70926084186161)) (.fork (leaf 62129722499121) (leaf 70926084153425)))) (.fork (.fork (leaf 70926084153393) (.fork (leaf 62129454063665) (leaf 70926083956785))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 132507192107217) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 132507191877809) (leaf 141303419347177)))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 132507057856689)) (.fork (leaf 141303419347153) (leaf 141303419347121))) (.fork (.fork (leaf 132507057660081) (leaf 141303419314385)) (.fork (leaf 141303419314353) (leaf 132506789224625)))))) (.fork (.fork (.fork (.fork (leaf 141303419117745) (.fork (leaf 9445818464107210014928) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 1990771)))) (.fork (.fork (.fork (leaf 111830139851395719213236274) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 134706483716307))) (.fork (.fork (leaf 134706483716275) (leaf 9224480056519836713138)) (.fork (leaf 2007157) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528305913909)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228))) (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 112434676557187076642734132) (leaf 139104933028083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (leaf 9298276040563618513108) (.fork (leaf 9298276040563618513076) (leaf 9298276040563618382004))) (.fork (.fork (leaf 9150688575524852891828) (leaf 9298262528114529304756)) (.fork (leaf 9298276040562678857908) (leaf 69826975260727))))) (.fork (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 140204310421687)) (.fork (leaf 135805995245751) (leaf 140204310192311)))) (.fork (.fork (.fork (leaf 135805189939383) (leaf 2039929)) (.fork (leaf 70926621122665) (leaf 70926621122649))) (.fork (.fork (leaf 66528306077785) (leaf 70926621024345)) (.fork (leaf 136905775554793) (leaf 141303956300009)))))) (.fork (.fork (.fork (.fork (leaf 136905775456473) (.fork (leaf 141303956283625) (leaf 141303956283609))) (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 141303956185305) (leaf 9445854497302812360888)))) (.fork (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 68727731871803)) (.fork (leaf 114248139091603013227069498) (leaf 140204713140443))))) (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067163867) (leaf 139105067032763))) (.fork (.fork (leaf 140204578857179) (leaf 140204578791643)) (.fork (leaf 140204578660539) (leaf 138005018534075)))) (.fork (.fork (.fork (leaf 138004481663163) (leaf 2072701)) (.fork (leaf 70926889558125) (leaf 70926889558077))) (.fork (.fork (leaf 70926889492541) (leaf 68727329366077)) (.fork (leaf 141304224768245) (leaf 141304224768237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067180221))) (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (leaf 141304224653533)))) (.fork (.fork (leaf 141304224653501) (.fork (leaf 139104664527069) (leaf 139104664527037))) (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345000124) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 141304358985919))) (.fork (.fork (leaf 141304358953199) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 9445881521099734106334)))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841393)))))) (.fork (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 116061638510497148659564608))) (.fork (.fork (leaf 116061638501487749844697152) (leaf 141304359002361)) (.fork (leaf 141304359002337) (leaf 141304359002305)))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (leaf 141304358772929))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686273)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 9482770506747171700960) (leaf 9482770506747171569856)))) (.fork (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3285391))) (.fork (.fork (leaf 3318163) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3211529))) (.fork (.fork (leaf 3227913) (leaf 3260681)) (.fork (leaf 3293449) (leaf 3326217)))))) (.fork (.fork (.fork (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3244301))) (.fork (.fork (leaf 3260685) (leaf 3293453)) (.fork (leaf 3326221) (leaf 3162383)))) (.fork (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3293455))) (.fork (.fork (leaf 3375377) (leaf 3391763)) (.fork (leaf 3424531) (leaf 3178773))))) (.fork (.fork (.fork (leaf 3195157) (.fork (leaf 3227925) (leaf 3277077))) (.fork (.fork (leaf 3293461) (leaf 3408159)) (.fork (leaf 3473695) (leaf 3178785)))) (.fork (.fork (.fork (leaf 3211553) (leaf 3244321)) (.fork (leaf 3277089) (leaf 3178789))) (.fork (.fork (leaf 3195173) (leaf 3227941)) (.fork (leaf 3260709) (leaf 3309861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3326245) (.fork (leaf 3375401) (leaf 3162411))) (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3309867) (leaf 3326251)))) (.fork (.fork (leaf 3457327) (.fork (leaf 3178801) (leaf 3211569))) (.fork (.fork (leaf 3244337) (leaf 3260721)) (.fork (leaf 3309873) (leaf 3326257))))) (.fork (.fork (.fork (leaf 3408183) (.fork (leaf 3359035) (leaf 3195197))) (.fork (.fork (leaf 3244349) (leaf 3277117)) (.fork (leaf 3309885) (leaf 3178821)))) (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (leaf 3293509))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))))) (.fork (.fork (.fork (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3178833))) (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3260753) (leaf 3293521)))) (.fork (.fork (leaf 3178841) (.fork (leaf 3211609) (leaf 3227993))) (.fork (.fork (leaf 3277145) (leaf 3391835)) (.fork (leaf 3440987) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3162467) (.fork (leaf 3195235) (leaf 3228003))) (.fork (.fork (leaf 3178857) (leaf 3211625)) (.fork (leaf 3228009) (leaf 3260777)))) (.fork (.fork (.fork (leaf 3309929) (leaf 3342697)) (.fork (leaf 3178861) (leaf 3195245))) (.fork (.fork (leaf 3244397) (leaf 3260781)) (.fork (leaf 3309933) (leaf 3342701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3162479) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3359091) (leaf 3391859)))) (.fork (.fork (leaf 3424627) (.fork (leaf 3178869) (leaf 3195253))) (.fork (.fork (leaf 3228021) (leaf 3277173)) (.fork (leaf 3309941) (leaf 3342709))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3449251) (leaf 3187075))) (.fork (.fork (leaf 3195259) (leaf 3219847)) (.fork (leaf 3416479) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3211649) (leaf 756683906732064784)) (.fork (leaf 774698303698001936) (leaf 774708755769425936))) (.fork (.fork (leaf 774698305241579536) (leaf 878296495001272336)) (.fork (leaf 783715955024183312) (leaf 878297594512916496)))))) (.fork (.fork (.fork (.fork (leaf 864780748316999696) (.fork (leaf 878307490117713936) (leaf 900799095143424016))) (.fork (.fork (leaf 900809545336029200) (leaf 900799095143686160)) (.fork (leaf 900827137522073616) (leaf 918813493921341456)))) (.fork (.fork (leaf 918823943845543952) (.fork (leaf 918841536031588368) (leaf 927831143100301328))) (.fork (.fork (leaf 954842291477438480) (leaf 1008895936393117712)) (.fork (leaf 1008913528579162128) (leaf 1080943082922598416))))) (.fork (.fork (.fork (leaf 1080953530431176720) (.fork (leaf 1080943082922860560) (leaf 1080971122617221136))) (.fork (.fork (leaf 878307490923020316) (leaf 774711505823563816)) (.fork (leaf 774711499381112872) (leaf 783718705078321192)))) (.fork (.fork (.fork (leaf 810740296400142376) (leaf 900812295390167080)) (.fork (leaf 783720896249823267) (leaf 783720904101576748))) (.fork (.fork (leaf 783720897659125804) (leaf 878297596391964716)) (.fork (leaf 810742495423397932) (leaf 864785690951942188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 900814488306286627) (.fork (leaf 900814494413422636) (leaf 900814488306475052))) (.fork (.fork (leaf 900827139401121836) (leaf 918828887084204067)) (.fork (leaf 918828892922937388) (leaf 918828887084392492)))) (.fork (.fork (leaf 927836086473162787) (.fork (leaf 1080958476085461027) (leaf 1080958479508570156))) (.fork (.fork (leaf 1080958476085649452) (leaf 1080971124496269356)) (.fork (leaf 1080959579020197934) (leaf 900827140743299136))))) (.fork (.fork (.fork (leaf 918844280247222307) (.fork (leaf 918844280247222339) (leaf 918844288233209928))) (.fork (.fork (leaf 927851487487967304) (leaf 954873085252239432)) (.fork (leaf 1080973869248479267) (leaf 1080973872671359048)))) (.fork (.fork (.fork (leaf 1080973869248479299) (leaf 1080973874818842696)) (.fork (leaf 1117002671837872200) (leaf 1080976071694614604))) (.fork (.fork (leaf 1080976073842098252) (leaf 1080980466318344227)) (.fork (leaf 1080987066810892384) (leaf 6198790635077291409424)))))) (.fork (.fork (.fork (.fork (leaf 6346364587667236257808) (.fork (leaf 6420151563962208682000) (leaf 7379382255796850196496))) (.fork (.fork (leaf 7526956208386795044880) (leaf 8264825971336519286800)) (.fork (leaf 8855121781696298680336) (leaf 9150269686876188377104)))) (.fork (.fork (.fork (leaf 6198808649475800924176) (leaf 6346382602065745772560)) (.fork (leaf 6420169578360718196752) (leaf 6641530507245635469328))) (.fork (.fork (leaf 7084252365015470014480) (leaf 7379400270195359711248)) (.fork (leaf 7600761199080276983824) (leaf 7822122127965194256400))))) (.fork (.fork (.fork (leaf 8264843985735028801552) (.fork (leaf 8855139796094808195088) (leaf 9150287701274697891856))) (.fork (.fork (leaf 9297861653864642740240) (leaf 9297870661063897497616)) (.fork (leaf 6346436645261274316816) (leaf 6420223621556246741008)))) (.fork (.fork (.fork (leaf 6862945479326081286160) (leaf 7379454313390888255504)) (.fork (leaf 7527028265980833103888) (leaf 7822176171160722800656))) (.fork (.fork (leaf 8264898028930557345808) (leaf 8855193839290336739344)) (.fork (leaf 9297915697060171284496) (leaf 6420241635954756255760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6641602564839673528336) (.fork (leaf 7084324422609508073488) (leaf 7379472327789397770256))) (.fork (.fork (leaf 7527046280379342618640) (leaf 7600833256674315042832)) (.fork (leaf 7822194185559232315408) (leaf 8264916043329066860560)))) (.fork (.fork (leaf 8855211853688846254096) (.fork (leaf 9150359758868735950864) (leaf 9297933711458680799248))) (.fork (.fork (leaf 9371720687753653223440) (leaf 7084333429808762830864)) (.fork (leaf 7379481334988652527632) (leaf 7527055287578597376016))))) (.fork (.fork (.fork (leaf 7600842263873569800208) (.fork (leaf 7822203192758487072784) (leaf 8264925050528321617936))) (.fork (.fork (leaf 8855220860888101011472) (leaf 9150368766067990708240)) (.fork (leaf 9297942718657935556624) (leaf 9371729694952907980816)))) (.fork (.fork (.fork (leaf 7084360451406527102992) (leaf 7379508356586416799760)) (.fork (leaf 7527082309176361648144) (leaf 7822230214356251344912))) (.fork (.fork (leaf 8855247882485865283600) (leaf 9297969740255699828752)) (.fork (leaf 7379535378184181071888) (leaf 7527109330774125920272)))))) (.fork (.fork (.fork (.fork (leaf 8855274904083629555728) (.fork (leaf 7379562399781945344016) (leaf 7527136352371890192400))) (.fork (.fork (leaf 8855301925681393827856) (leaf 9150449830861283524624)) (.fork (leaf 9298023783451228373008) (leaf 7527172381168909221904)))) (.fork (.fork (leaf 7600959357463881646096) (.fork (leaf 7822320286348798918672) (leaf 8265042144118633463824))) (.fork (.fork (leaf 8855337954478412857360) (leaf 9150485859658302554128)) (.fork (leaf 9298059812248247402512) (leaf 9371846788543219826704))))) (.fork (.fork (.fork (leaf 7822338300747308433424) (.fork (leaf 8265060158517142978576) (leaf 8855355968876922372112))) (.fork (.fork (leaf 9150503874056812068880) (leaf 9298077826646756917264)) (.fork (leaf 9371864802941729341456) (leaf 8265069165716397735952)))) (.fork (.fork (.fork (leaf 8855364976076177129488) (leaf 8265096187314162008080)) (.fork (leaf 8855391997673941401616) (leaf 9150539902853831098384))) (.fork (.fork (leaf 8855401004873196158992) (leaf 8855446040869469945872)) (.fork (leaf 9150593946049359642640) (leaf 9298167898639304491024))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9150666003643397701648) (.fork (leaf 9298239956233342550032) (leaf 9372026932528314974224))) (.fork (.fork (leaf 9298275985030361579536) (leaf 6346382606463792283672)) (.fork (leaf 7379400274593406222360) (leaf 6346391613663047041048)))) (.fork (.fork (leaf 8855148807692109463576) (.fork (leaf 9150296712871999160344) (leaf 6346436649659320827928))) (.fork (.fork (leaf 7822176175558769311768) (leaf 8855193843688383250456)) (.fork (leaf 6420241640352802766872) (leaf 7379472332187444281368))))) (.fork (.fork (.fork (leaf 7527046284777389129752) (.fork (leaf 7822194189957278826520) (leaf 8264916047727113371672))) (.fork (.fork (leaf 8855211858086892765208) (leaf 8855220865286147522584)) (.fork (leaf 8855247886883911794712) (leaf 7379562404179991855128)))) (.fork (.fork (.fork (leaf 7822284261949826400280) (leaf 7527172385566955733016)) (.fork (leaf 8855337958876459368472) (leaf 9298059816646293913624))) (.fork (.fork (leaf 8855355973274968883224) (leaf 9298113859841822457880)) (.fork (leaf 8855446045267516456984) (leaf 9150666008041444212760)))))) (.fork (.fork (.fork (.fork (leaf 9297870667660967264284) (.fork (leaf 6346436651858344083484) (leaf 7379454319987958022172))) (.fork (.fork (leaf 8264898035527627112476) (leaf 8855193845887406506012)) (.fork (leaf 9297915703657241051164) (leaf 6420241642551826022428)))) (.fork (.fork (.fork (leaf 7379472334386467536924) (leaf 7600833263271384809500)) (.fork (leaf 7822194192156302082076) (leaf 8855211860285916020764))) (.fork (.fork (leaf 9297933718055750565916) (leaf 7379481341585722294300)) (.fork (leaf 7527055294175667142684) (leaf 7822230220953321111580))))) (.fork (.fork (.fork (leaf 8264952078723155656732) (.fork (leaf 9150395794262824747036) (leaf 8855274910680699322396))) (.fork (.fork (leaf 7379562406379015110684) (leaf 7822284264148849655836)) (.fork (leaf 8855301932278463594524) (leaf 7600959364060951412764)))) (.fork (.fork (.fork (leaf 8855337961075482624028) (leaf 7600977378459460927516)) (.fork (leaf 8855355975473992138780) (leaf 9371864809538799108124))) (.fork (.fork (leaf 8855364982673246896156) (leaf 9150539909450900865052)) (.fork (leaf 9298113862040845713436) (leaf 8855446047466539712540)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9371954881531346681884) (.fork (leaf 9298239962830412316700) (leaf 7379454321087469649950))) (.fork (.fork (leaf 6420241643651337650206) (leaf 7379472335485979164702)) (.fork (leaf 8264916051025648255006) (leaf 8855211861385427648542)))) (.fork (.fork (leaf 8855220868584682405918) (.fork (leaf 8855337962174994251806) (leaf 9150593953745941037086))) (.fork (.fork (leaf 6420241649148895789096) (leaf 7379472340983537303592)) (.fork (leaf 8855211866882985787432) (leaf 7084333443002902364200))))) (.fork (.fork (.fork (leaf 7379562412976084877352) (.fork (leaf 7527172394363048755240) (leaf 7600959370658021179432))) (.fork (.fork (leaf 8265042157312772997160) (leaf 8855337967672552390696)) (.fork (leaf 9150485872852442087464) (leaf 9298059825442386935848)))) (.fork (.fork (.fork (leaf 9371846801737359360040) (leaf 8855364989270316662824)) (.fork (leaf 9298239969427482083368) (leaf 6641611587432091074604))) (.fork (.fork (leaf 7084333445201925619756) (leaf 7379481350381815316524)) (.fork (leaf 7527055302971760164908) (leaf 7600842279266732589100)))))) (.fork (.fork (.fork (.fork (leaf 7822203208151649861676) (.fork (leaf 7895990184446622285868) (leaf 8264925065921484406828))) (.fork (.fork (leaf 8855220876281263800364) (leaf 9150368781461153497132)) (.fork (leaf 9297942734051098345516) (leaf 7379562415175108132908)))) (.fork (.fork (leaf 7527136367765052981292) (.fork (leaf 7600923344060025405484) (leaf 8855301941074556616748))) (.fork (.fork (leaf 7527172396562072010796) (leaf 7600959372857044434988)) (.fork (leaf 7822320301741961707564) (leaf 8265042159511796252716))))) (.fork (.fork (.fork (leaf 8855337969871575646252) (.fork (leaf 9150485875051465343020) (leaf 9298059827641410191404))) (.fork (.fork (leaf 9371846803936382615596) (leaf 7822338316140471222316)) (.fork (leaf 8855355984270085161004) (leaf 9298077842039919706156)))) (.fork (.fork (.fork (leaf 7896134299634698403884) (leaf 8265069181109560524844)) (.fork (leaf 8855364991469339918380) (leaf 9150512896649229615148))) (.fork (.fork (leaf 8265096202707324796972) (leaf 8855392013067104190508)) (.fork (leaf 9150539918246993887276) (leaf 9298113870836938735660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9371900847131911159852) (.fork (leaf 8855446056262632734764) (leaf 9371954890327439704108))) (.fork (.fork (leaf 9150666019036560490540) (leaf 8855301942174068244526)) (.fork (leaf 8855337970971087274030) (leaf 8855355985369596788782)))) (.fork (.fork (leaf 8855446057362144362542) (.fork (leaf 9150666020136072118318) (leaf 8855301945472603127860))) (.fork (.fork (leaf 7600959377255090946100) (leaf 8855337974269622157364)) (.fork (leaf 9150485879449511854132) (leaf 9298059832039456702516))))) (.fork (.fork (.fork (leaf 8855364995867386429492) (.fork (leaf 8855392017465150701620) (leaf 9150593965840568942644))) (.fork (.fork (leaf 8265006138411358617658) (leaf 8855301948771138011194)) (.fork (leaf 8855337977568157040698) (leaf 8855337980866691924032)))) (.fork (.fork (.fork (leaf 9298059838636526469184) (leaf 8855355995265201438784)) (.fork (leaf 8855392024062220468288) (leaf 9150539929242110165056))) (.fork (.fork (leaf 8855446067257749012544) (leaf 9298239982621621616704)) (.fork (leaf 7600977402648716738632) (leaf 8265060189303468556360)))))) (.fork (.fork (.fork (.fork (leaf 8855355999663247949896) (.fork (leaf 8855365006862502707272) (leaf 8855392028460266979400))) (.fork (.fork (leaf 9298113886230101524552) (leaf 8855446071655795523656)) (.fork (leaf 9150666034429723279432) (leaf 9298239987019668127816)))) (.fork (.fork (.fork (leaf 9372026963314640552008) (leaf 9298276015816687157320)) (.fork (leaf 8855446078252865290324) (leaf 9150666041026793046100))) (.fork (.fork (leaf 9372026969911710318676) (leaf 1114120)) (.fork (leaf 1146892) (leaf 1163278))))) (.fork (.fork (.fork (leaf 1212436) (.fork (leaf 1310752) (leaf 1343524))) (.fork (.fork (leaf 1392682) (leaf 1441840)) (.fork (leaf 1540156) (leaf 1605700)))) (.fork (.fork (.fork (leaf 1622086) (leaf 1704016)) (.fork (leaf 1769560) (leaf 1900648))) (.fork (.fork (leaf 1933420) (leaf 1949806)) (.fork (leaf 1998964) (leaf 2097280))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem exactSeed (f : Nat → Bool) : Claims f s0 ↔ Cert012356.Roots f := Iff.rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem start {f : Nat → Bool} (c : Cert012356.Roots f) : Good f s0 := init ((exactSeed f).mpr c)
def a0 : List Nat := [2953021440,5100636162,2555188035206958122131335022595,36243146756,43759405061,28589718407174,46182978193415,81367350282248,362875617183753,433244361361418,433251877554188,32987764983821,156133067294734,156134677907471,314497105627152,332089291671569,437642407938066,437644018550803,437646166034452,32988838856725,94561490012182,94562026883095,49666033691,297423793991231611945551900,406867894634525,424462765623326,424462765230111,560802744469536,560802207074337,59868022819,494840100653092,27652163621,28725970982,30873585703,3505984024444309669313946650665,63089838123,63089903660,62013933613,292594584795459331124430894,239721723889711,257313909934128,230924555028529,257314983675954,239720648050739,512433896720436,512433895671861,538822175787063,538822174738488,503629212715065,244119770466362,230925093013563,244119232546876,525629111109693,543221297154110,512434433656895,512434432608320,525628573190209,244120844339266,239722258860099,525629646014532,552017925081157,560817778690118,560818315429959,30846649476156476262475,29532416551224214639123383739385933,37929982834164783024209,2377133841759148853413146003538,29207779150485870515506556558411860,411260035106901,9933260886,11543873623,44297193560,45907806298,371679763335259,411265941473372,19061114975,52888176736,472847183612001,238183772210709203681151075,360275980634750868793919590,4630248036276766823,290177471080036218296338536,2258231143874613454391483697258,2070083604552857867840276302136,2258264998077729777039077148985,512434429430074,3605016810473496725788160297280,3605015601252367023609241536833,360284983780770343467419970,198075580677243617804356307992025827654,3116867019410901319,2951538021607996132594238687564,1459282334736201306716905331183875088582999,290177471025944636470823257,3765460141134448986,3141209003748402361399537914455649207878315898419682688228838814648811,11954636934002307681764010492329305320408386047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 2048 (Replay.Compact.unpack 512 2048 31314327763906053352752863115108144864013796173783395920314327842957454478295201738442516557307248589311729539066050121943781580547762319098503085194753262879643272517848542068642435388564121639925371894231447873103814339766905320383380304046087983014490515386332240334617352446053577557128960853975534216239101511704661069336969106333517558358278946985976631414588252351842963486801660354400878438752749965766804151911773956445352861351832344210381258837809940007867196621249220489862669682453106522653445908879468812258396660084835706072744573030042912157006536419960364986915981121749335917923603052239799033946062583281099056421655880563019735829401071074943241493838232091297364370392849369211218965351178523259116153179832700964972391785765874545333714569776625148599733437481971978775312569019659330579135117564357029694505501736258581266085048745146282275708908960854296046506372604202336509347571462257955338655449509919226050181628460579108200616680246801258765236327369993879108001722658369860095523906200478784452468826065622966541239759729134878004324387104511348661151710860650771468848303554431397166782715957193608203444121999769973748069290391275167172490734145936706285208756584079069841588635793113346570729383518187525781671094535429291861777460363725677266003222437459118025252538066934860571358805364611276943192655315024687771914684042903961062839563197891547434489273721150998120538495658088805935981317735660632527331569600279004029649288968898388293843248987506825029301998692229805010757303901195288793947400468995263251010609015812846226767435368747829081654305637207081715826097902879693972486800763373426346071400718508304194860197736711740288580668772972467061658419687921833729707395886439546313767677335746065158701169740712699814488081211643432895254176814869276853042010405238428543808113044814546348325398567370418588355290461973167969018263550939660836207896730571214219710448235282153702453806054640348774941211493202660569265211103282583256420472085370716654209510879607477984591603834664854613268014144051461125993008865150637790116252657116733775700844438707123780019250301567615723490930335961565358157252730917114509088239193586876869709445830490020495507846103052383020316156882298588701843647853039139315762953057824051710417916234051791212710596807947385698433241334791728674624011578011748229385239237832030395342557383880901627119073358024479334336690402645371939106206899617528747968500005621242098213658747129653544554863425539385095404342561207623167389539338946968345692595290135530883928185238543498658858258187861489206187605104127202662944532717049797801366436062744956537071832134389977048715945860392121766033771292198686986042122288385613231519713102313719729678017008535675839223399252371617310813241649636476090174997613827993763823210529436994962427675216904637835823600926313334337246890293326939952668493936746040282468417817322069905374360023031114899033167392230888584298234608819913054109870228486852360679192934823607408471555976884740384351486442842868014733439614618613272899884630403304786524425503369333680445119889398204380186399993317826413553191511587908523094127643226972892904879554562)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1089637904504237685565360257402606894617374829943327275,133012707188948064381921225756601452671742519839415,31436800810681922521787,353021835385215140317235943,544499642851450074303362353627180610751219,97987758837,2892109636429084710927310392056,4486097659534248697,2070083604552857874461774711547,435231005953420813896256253,3228670944401937943948547295998,353021835475295928957668095,8519364788126740022000163261549318,4395926686243654408,1982043775074386009169991424529208330947338,4395788143482014475,275667114023160361093565196,2468269492127632142,2892041936583186168546345487122,2426638144113368499175456639763,275667114023160356526492436,281713365930238463176739606,78660406039,2664141267544758375147842505498,29533575384004193203292433884252957,239277997385915107455406881988757719844,2951463059354436366609009773352,117650876730022799994509782513038265135,104970095408,23691924500669702093370673185557301,16236211230737615620363618750129148799005100869,247256610803742176822771813971853445961,29533575413023135240526403722414923,309522645611331891792644940,30846649476146811538254,1312283678865821662066612808451111407192934,88065866934489912929396312024436757948776591952786,34240327906621554690964,9087599114307558493797093818370969,1312283678866772546314519496419620745022438,3477168182668561383,297428516934256610371111912,87788194794,2901866867273830913316759014379,30846649484993370426349,16958124888500996654710353018653684,241933532294522728089475642206343039996,18499667211481156030732368334687229,31804175204031572541659836560182271]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 2560 (Replay.Compact.unpack 512 2560 229223302849633003178910276562937228376519244045178822752466290204314495822649267845679089080069477044483810784992151763716744505505195899933322196639153497305423671773179629673867221390281090717982755814640635918800589116616975414699361397415068208118880835466973162380758963708943938257936731752091988384434668662624611878635862678009850982649699661403085271475418186210034126046203492071049328433446331655558558284702443525428664372702417859925314357120018913314243713480403629711474797394750373540385195287954541119701852314624260416110703238607780703048406289920179289481720614046701252804719179344183261378552248942199872754156806749755205828450838103973649976108246262347118319740215220538244112915623700260547056723432387331653980148493595171173232649772094171632275071404399446497287998265413444686669822324652843868958747957882502955617320529885819928597980235812540462666535426539362485289951199990568760770059668901947676331488989646493885105186391018333326465560529529980793573893319232805236113879992684695935755764510130038189233632186490141337709086568247964832451795507774440403263223055774662114753985835625164749260713804400914335390736855686769737237230228390635817133491468645776026447380981194566993437380102422103681663552361567609091529157192526201257003731900349706440620982672660854762364171081164056446258772358431184171062917517555265269918777155415898580064327012812126995229690545099511389928901968482031658321198806127063602657108524662826605865617717741395287092211858951206687917145599227676121467028815565286866512743100777586999038818286231433555375203416680332363036122259113046912738570754202415383999669823423481103852282638610193580989886014141114011967592748646799370409435256185209567130812928825346929514656416432530380732306760258331189128362638623356762202360365666677910005541596426608944833122359287949461046508656381150018965230970703529859170607904611801573842264898324731794411855334314435789573786819272655934781983213673634053341202193684243340661233988493670363938871570097713489671298920428499175581966711489666881282441456042461811856966491279371633264159321248835186907656966658290372151546660793478241177155301887387582429075128386805619269331960401230110136864571795020041167953348178551261490371276902472636803923196998446760334064443198409695746692356919434327693405599033040727005716284383256786059675208787833069790553230937681995294321759699005353385135209557704524012034957485237202361654539314185644055260093004429657401434361508107345816102014130201006743225002700574634119381083392694527362370450349129355285863283154856107941741800437243683232651045691399693608963444072728019136036975985662156997627154857405371156439388488699795343440541175409508194306270228524335004076883385484330408163908340502929388335345160240180237302268631308258131207165135756911588704748655889224299518971187204796525265100938426840917642387799034653568395250791606642692615469786470872)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30181384333899163259317073774808100,301302425259049,72217824303,3549214783470472241,19148664749451729738080666988481588,16958124888497011707590875863485494,288959394576357365578533946,625644379576260955846382815263317681078088164259957824,625644379576260955846382815265739664805993343385504835,625644379576260955845408932718467460679881900431707205,2367155360369357356422626905159,28484961462121037990987,2377133837036205848211030019148,625644379576260955845408932724512680073765405010889806,625644379576260955846382854877399528019665365842168915,26123688388410828229722,5125278757488729750285590301516603777362733772958849109087,5125278757488729750293568347205203554051073601081500142690,625644379576260955845408972353101047041327347286838381,194084245509486215636164770272019385454,76372604928742792461716657090411753288250311216239,11954337466909251244208345295127564665653365873,11954337466909251244208345295127591053932432498,11954337466909251244208345294839334289501654131,13024773236438721155002063314133724937344584820,11954337466909251244208345295127591054737837173,4907292860694052945698701784959292587195077192854772717719967595924598,11508322562938638781377629453754931950915882103,11775931505321006259076058958578509819788070008,11775931505321006259076054235923796573991144569,11775931505321006259076058958578527411974114426,11775931505321006259076058958290279443636358267,12311149390085741214472917968225700746468428924,625644379576391650863167062882693755721432923977976957,13024773236438721392727662157744546349067701374,1589938139213711078491462896955488757517439,1589938139213711078491462896966484947537024,13024773236438721155002063313989600953175706753,721435581927341366717614588076381069987105737944763522,100138257539,1982043774830957473796743302229574863293701,1167406960373867521620108836522794282498422763755572529,159521721104175361240851527068252671317,1306833843840388149617552636249463492775318,3386990627340586391,256549847327322080793165523217937829292,360295167608761821234073011,2070083605144090462131084037566,290177471025951191123463619,394968504143164111057931141860423269214321897351828386994476027348,2432051555483422168,2882616027383238106,625644379576342635580092327367779582604913342620896734,65689698739763464635527178656263114717219056543523634649664998,3228800318502955617833036484071,3684259481425906142826570845672,26505887628830853704381517196074572240750363946016420609595201525021674999,15118215565420858883125231000490799076951634321944180542170271468336246792010131967487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 3072 (Replay.Compact.unpack 512 3072 597770754152257513463265234507345212375999034251092708025315108897589875921614588819443858104670893306454615957065096249713194344425730272940068505816977245941302622642229370396858671789843435646616452332240205253475248080477851819168872697359499348256937620422394307456604369933126369062512471062928454429636706577936887412951247008454755984780586609398984181757029656816927733754796255390894733252358849171156561210434457080964454930070830526699405911682586294212000451212778806588267017031212501784043845255181686074689350438641015015003689606900479433843201676470454466894078177968640478913747993559340205767420765057249289041027697432821918140094461924748107351726155442993676545909674071921933198458645708057506953536001616758472770707137857573932757413735176394027034688127850451568864527184443804650236524200763120936960480752715513452247556566392291835917586326444800540058775458680893068110322376216343350831981332626405561768615924576336758968695014189293835908491510264450242133508165467609614089417060807396177774896571006415072556188221727740390973732069254233691170131370548329324952261071093540584665902353991020752310044451584220215700348697958442699902472997522950681172273384981479724451002178438698568850183111765859177137869121946349759055526827264530931863740917636209200205828633768355543787106313953327133591832072346477093212533430247488448078536407358483892356612485668033562743858810152547251527298283842983909395334348724523097100940578767409002917118718704287580946620783274239130526933696821987875528968700508562910432514561801165785657451861855061660393005765780182667185352931258368996578700549202335750293592217180470842940169977199953475880268353571413535341789269979574316816239182338990392332277645888701228690185601568975404641143906323070700325278037463704831373007530896186632678080054165472440279056884160859399589044149981930939145525944876690931185150792547192786817636867351264598312511118044512196964273479383291072888803957936455596238556000534821564417344950289281133142889642553510881316413916277090421745293729525199624509713795077633091774400048278404634185921093330490346613679931801022400954570639209818776996723559333965312633301331570926422567963062279417971966631403428577632036970195078007303455464016630913867529780025589372755619613247845411916502320049547439090014746673111771168287065703368959398665041073014524364843056810919986907815506546601044715112107034258560071904969160887867011348262356318076010911915894413346689679630348716460573072928015618797377944559821897165481998802984558953758134296994044712503090059062948452940953090104299179546179289258601979892610709090496072991042162679595823005337062830917396787984339065025547399048233563053539529350589990084422093121166892560955381806911793080876043703489096584185597248764361745809832469148297903282601469433028858652396929594355965992196697844190093248989481660901564189818835756327987177273976857581508185458726194541737807626681904487560852239055192626115329292503417192344542755872132342941563259188813324)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [440065381012262829052792529,37488107939041946046163,301302427094862,1981964693878845630729393752078815280402408,138920959086601371750085184146861756399,1845469011827028367084640769653370826600106795858782041174095591290472056431742975]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 3584 (Replay.Compact.unpack 512 3584 17654397737709922106934102160999809339377358840459095068527888483580592449311995717658944665033065303339107341735381123143904664480485917167648598900194612877350082491439298608152313546350028597542248782189659969324677306602172001774426814964002961942666718781743337040841038806944842448174699009308524187160423825516334325335459141486921652926825173567125482376470285050361729731927306856760002141651667215515608552387999529494380190701941134093462286886514097842856001919634570453020293106137282963593893609064651136742333521896583581673562994375823559733567940800580799372486748151283572905201742024854146150639365804084205746334759382466262601424617518365961281787679748897891861095105906468622907512788107823629827201341424177121317998120524393325106849930060695215583103787213195908600480719475707781348375086850567643350099902407741662625115096616430733684788024774452796717675920823568911308585163766802384863232896407610066104023710911717151748276054168989609596448594162934095518743521649530168876937443710552288002263172649275394397363716302402228025302335296199188199162226366171905649042699544725447423558104047525015074958387734259129502551936454000924625311281560376439223883111759718099592791588604610297338582099635953419872616391876961855599754433027661205248492972753857962976777374948581949371530385176421708892441782986488624881012289659642913246545302105342669995293588291925552600878204330474181336561445981315918655248169641719250334707228305710139924402675425474504723938472997185490523101818219866280560089031933888216396179960357830227997175484623346944338223564222991570300265198254936503336006644535219070247855312136695158309218440472945997063631166564160064566924086857476140390766307460577631518098493105807008328344745110528802859866173968079950409827962479982785378908569461702331889668294307949451086412952385082709259384902345277058569691505288630435857702018577292426921461178228900223363409244066022308222921996545954814442728759906101531258486324509116018502552989738629166715235286970327073678195718233183594793472117735351790453098035451381540360710689356416838855398090577147175347814946950588974696818351123585478786818637975906214610941330866159468629713035175629615234621549058279218020085653869170013165865297205553224061903199144561154023563606175429554244463464830779792167430039627421954152145552653149284229418733574936319696819359304423105318312429963452642815276948994149545489409707907441678286147212862137447428605182639943484411339171410674970526198142600525007049128942487182101208005779797688313032292740279397756449963600690548866927034174619617947800952630188977559050309832643295241697712343029831102442940159601833699159667836086176649896649259323461395525320721740214746)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [625644379576260955846382854884653083027427338098086066,154872019633831200337305984092990575047,21105507395039545037257,41986283581354983228468463222332949980978642117785935482753487,1483141246929805854037383811911777292141196707856787904813865688574882688493407618467184808438,87700759134096246497739717232723343322033774858751]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 4096 (Replay.Compact.unpack 512 4096 927189495448539380074669772806762052490684444829612793887922925802046769581161695544922776550969119370969399384408528878818495316444847746104611817764476832162859566697038941250794466308730277101275288930105355207632853055748707693631012351855166275664464030784097976876005433047095543983923805039951466133635265069778265411472480934957900857339876454773839093540197041261770605455111823928382837486962308289951478580105382975139148315461146185333210182525123721855533868468267486919466212932339420701882799763991441220901819521566726151436636873214044032026505728492553284154110206906382275579658402285438521772278712601387733439983970191827148965039137810276503548350639035945593124420624261678734984772988218782391123668603375206350549642836262604366424422346417637587043019328373617178085751599113558571523493233402256402103674401844128816304998351934074614445223073627777717296882431075677537757061823582288792789434380583227437521189777929380442596355404625789752591649864111577960165694421740333616722129267884567971246572041843826856220681188084959954076181946638229472594058452174384390311006561197835063063539020969623531348901960529599627009986189379526195984174980357120347785628380409963759231647883179607450113731489201752831686898182451379718440864480172061586000763460689727044522637650768696550372899691161331919830878794510496798982667616588741657464833713226918944255254004935602657465874005478513042575192831983264296505977270453868659126471863970560853935849450660829269833860395633167730124655207955172061669052945539852392216007466894947591904443159338465878178145241497755422694669865415126534226367582998025119741954312335472549264948199805410709128084995218993373858403087664819440501274178015691412582702386015920452038875351921541771524186636800018009465307427386498676904156509247005536732828776527627160641780481567815104284596605931488316006358925827122017888760387989707891770783714891219727030494575297887505503550462240563602666965785229522943360252867456574749277290384835544864951473690308658638927989662247043917948884931311181162453286346870957486012833732774430195647393384659376629793904306213727120713411046733818967503034486604826860588916712898229637342484681985052886508021048996859228492061332919033326929911524774308652438664235571300611499759341039811487408286014295161236940359415453897379545822946851851028552406302246121771729257067944397481348416006248603311425167289813322135952535836641426862106080964211463710019936658319259865400005952379025117808288931582575018628806538598182642573995747614553151964510910917294885148364429927373742491455683963003677916498339023212552857146267361958361965339315393648600155563587435597238941701315815300446005309311135369893143887261042405283305817905661)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2070083604553362306208150819623,2576355883184526121,1268724212830902960700934991346958455771947,19473262536108817702341403700859693,3909460963892400948,87700759134099569567560805167591394200758977270587,10705495735791536348293234850662368991269622685,718433657385814161100133485494382717585649340177224673,48213855096790435876309027039406438527776376933667612564558844,20203587622095291980004410362467327]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 4608 (Replay.Compact.unpack 512 4608 2456310507823591682010954711181688840987981069016863038590230135556544575831182303274294339786545223060294568770315787288808510423315027284198858302394150747504250830583620920394835107532637040220575965286510090079523464581026763626274710850645130417878919368837472439064476533946678107593232325648292001293554143127370656911788105260366372045912377538149286494706952739245349244551208945303646614443164426991774361065988342579866906045640571626309103321022603372485814956561634805954922266692725889259746067278479905667237654978463528024515569396604526806222114326317768732936498622682844021363181025231027357505804320152383149521291730203142076924277249364311635004551927754027100415687084160113873003583093313447309248867051652659662170364543175285809461462425575099732751816945219429529415906601163804251116113984965199750464912501642858746254205980089128117789864958542971625629517575885363759133539567292217612744538566571728351520594254638520374561087454269360623648350056527022114355774826975563449538578550720581722677135432069507529084050762313724200370724626059603532884602586004428626351830025661514025496085616471779442331380548903422392572609152644638754563045890352043223737216713581514227618831687809122652327226901875545591170839378916989382182094403885813529481934439211437846940145482647477701640498152669915437239245347881895945947832489428633514599222399306640942615503802201061392595640094259805369978759504817954223322725807549844029523802870563308383132462145558886173177563181564981906319289765931014405520208851944530004290671869234561200061530673356822061036450067671295892811558948992685483018070390833130803733857082103500529581429263012235855288968010594401414640603895029483270762782889858157133272691126038287682848403986038248744929285515201538764357391777033075800001576700268119096272770074284581625413116106386475721729117543748519415369928883906446865345568149574375910195649658797956614278167172354341867494231630681272224430098630829610748501103095108416571429854821663307480011470984442407560064277181600422345137711936257269957767325188341081187661862263862037030009741775107096543679024173207745806691574388723671810281254222332418341112341432760238918587372129543225687989473516591322339678643128354156697272799968713678658572281813616616602148078157411287367109598970961837629740283202518434404052997551148173737668067891753110085625046781340115324165967324423669403403776472220659706469393032715631459558022376348332978332279522330428441692382652269166673188478839979605350789744786447549264813513767866297779170904149961138307264183198712566403875398768484159938881989042600849659494364365177136959877391006915249161359662751390784864781903922409791617514654476400826846226323361398465919173688195603871308285)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1515401828567533594586846237858,1138040496837240351253638156479255683437739,159524317619078402940828127423858185636,159526264770024112658293955722498774447,3235537551693248867006532564894491155650072140915446616180811148727807]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 5120 (Replay.Compact.unpack 512 5120 613049964823682242034215119399643041659655665358507110885912251936048041729907603300973171925588099138465508318095266188376403393234530893427734472246772233417347921380721804581104971152067550276993740027426729363055276676869581691042285686520865413142316861759040701304104266430133972669405433565614831395361762013988599848625302863176980555959727343750761827284895895696601768214256534989845542631853108973523000125041538879291866579796544659548768172232754547704781043885397765642297737610736749701386394597271051382343297420725247822732840667392847645590511552694672026207059566283810580633438057071182184995615513878848170090260822006707867566622764944581486512644573393062898915578906774309861811199645581349619417491389289085129343979916550327323571598947386605224344352952201176945544128970741448762978545249786725379246135915310289339877918161161889892508634311597410319654096849851619688254733590768436046974970429529354377035694390485845035002934147953332101663255631382896860965067746304548020056109874733825457451213666538509892617796598991980553285085255606609266307623178863052415429642910772468416060285406830223246885856676307848767968343861617739877436393588660447484777191615580359984279442760105737285799677951621826654348440351050674963410101871068305097789528024131247971758731321495440044302933077854747174625130932951672006057177783235257776324980388009702493377746793172088267252730544120724918539606662184136883113412127593929136905132484623593516398542632121217196726695693023443258522931671558558953848987565009601143892212912008531594668291239210424177942002710878741141498429387819023825853339290393832373069640194633343069064274166223275697036963384981214362732958688084444190056742068958000175027605772192285397199123057542855472806220316986521778379302219964716963335347105027286832056645999297249997342046157447849091373469372601211664531502329869324407368669423102466228695558808908762567163585474437155391777359843414144877803318947993305674059197822276520651146030960465858022300115704863587926247901669028689223882181637747644016729959056369787724197213193524053828480465565098640111369050356902194659043550047879522071523276888843622781705411903714656812914748514785974569225991389915751255611203929778067347847366428695088978847701206149522957566486432703373456067219277664779284206220224815148988579473026907776160908683832371036055640041314654593591948331553946994464488844510605350322210901622744492280681767737322629860458638490265294072345782954481942258210395776986781713667465058667986533881022473862306094556994550784572736348216958365773299713781768173128865406878386873926319701730351718605719021569283713642572168684299797899550145480955248829022600554638517133518520568503417818298404040058886437595614736417789)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [252695752508911375152813962]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 395 s7 5632 (Replay.Compact.unpack 395 5632 48194506039103039100453318654763832508325874568784382038483111804030671047739893915157290567312474764923900332397075353221302547333343551952026274825952759241185001273255635787535988284075096264590317103171283404148279738052491768053572398279719981800605693955071250128720925004646111454805635146362838293770899574329236638178488067554038110869307036305274758233596951247078502073848887710364836359116087645579931088477591675852156319544195660110196519381103977880831188928726595371429913470835454945980300738386289063980561144231442807293506704705536158628209938506812742790749357457600575625021269232210487594085474648735210581221548754310960907133501454033557494285833634888350607984169772185029798780691072569520290227795608520224907957147321665256892933072501798791664015144788656236793911227461913238955497430407372480317147295303379305117384755349290576250516727049885991302906249485910807112399947070286539270574577014514181125863803389631906095337801443256406810682984784676548214201514256838018367991020783561325784063583403222087739132069263364276920053058275008049711151124762006666889335568508933573668775696142272544162099598440609438722055391538088774746412265812994416055059095333199547584039043780402802236950322531781159172285500057894592339406014987869421656463427367952305114941091301809430452070398166697847306137177618255335381268976455123673383602244883187822563663843689694498315310668053529079191045218758385935002507186873940550679868773372563822096618289525541403944348583338392744989521524606005717969448461617941447572777101930864725987008507858596302968929550925313961620923543087658232495564407795715656614741362216569253923282217518527546391008263161612971243215930468437796115491380347545531310199246984076182299664539242940021026503268805662696941608816843425984427200868215192315687613758344590554450713657869214480312868176335056743525894558102539479542522305905867888983395855361207616909527084353026774896829917322902517628917434507108744060801268098462201377442081828075248200900852772290062452222291395753526525218296601275012815051087498728823865715974709896997709643913668298514888541263903035511708035014673316616412721768325712096)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012356.Roots f) : Sat f 874375163332423095097643670429507070673591267135784639549931520 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 6026
  rw [show get s8 6026 = 874375163332423095097643670429507070673591267135784639549931520 by decide +kernel] at h
  exact h
end Packed012356
open Q7.Orbit012356
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012356.last (assign z) (Cert012356.linkRoots (h.model cut))
  have bit0 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 67 = true := by
    have eq : assign z 67 = true ↔ Seen z 2 1 := cell (x:=2) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 69 = false := by
    have eq : assign z 69 = true ↔ Seen z 4 1 := cell (x:=4) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 102 = true := by
    have eq : assign z 102 = true ↔ Seen z 37 1 := cell (x:=37) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 98 = true := by
    have eq : assign z 98 = true ↔ Seen z 33 1 := cell (x:=33) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 104 = true := by
    have eq : assign z 104 = true ↔ Seen z 39 1 := cell (x:=39) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (874375163332423095097643670429507070673591267135784639549931520 : Nat).testBit i → i=135 ∨ i=138 ∨ i=153 ∨ i=197 ∨ i=205 ∨ i=209 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (874375163332423095097643670429507070673591267135784639549931520 : Nat) < 2^k := lt_of_lt_of_le (show (874375163332423095097643670429507070673591267135784639549931520 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (874375163332423095097643670429507070673591267135784639549931520 : Nat).testBit i.val → i.val=135 ∨ i.val=138 ∨ i.val=153 ∨ i.val=197 ∨ i.val=205 ∨ i.val=209 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
