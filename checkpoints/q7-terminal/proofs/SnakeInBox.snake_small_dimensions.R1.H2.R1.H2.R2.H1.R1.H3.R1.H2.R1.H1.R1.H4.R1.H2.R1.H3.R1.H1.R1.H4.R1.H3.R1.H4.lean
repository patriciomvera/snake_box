import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit113356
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
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [15,23,27,29,30,63]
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
    (degree : ∀ p ∈ [0,31,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit113356
namespace Q7.Orbit113356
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
    (ports : Ports p a b c d e len = [0,31,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit113356
namespace Cert113356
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
end Cert113356
namespace Cert113356
def RootsLLLLLL (f : Nat → Bool) : Prop := (((Valid f 4 ∧ (Valid f 1361129467683753853853498429727072845824 ∧ Valid f 168)) ∧ (Valid f 2088 ∧ (Valid f 524328 ∧ Valid f 34359738408))) ∧ ((Valid f 147573952589676412968 ∧ (Valid f 2184 ∧ Valid f 524424)) ∧ ((Valid f 34359738504 ∧ Valid f 147573952589676413064) ∧ (Valid f 526344 ∧ Valid f 34359740424)))) ∧ (((Valid f 147573952589676414984 ∧ (Valid f 147573952589676937224 ∧ Valid f 147573952624036151304)) ∧ ((Valid f 463168356949264781694283940034751631413079938662562256157904123007964536898648 ∧ Valid f 57167437642717661861846934048537059524608) ∧ (Valid f 710509582130919511711526180317532025520128 ∧ Valid f 178419572882921822670824281165484162776301568))) ∧ ((Valid f 11692013112258518022467017200265248454518188802048 ∧ (Valid f 50216813883093446124297610062498869867353827852983004561408 ∧ Valid f 743176689355329604204010142630981773819904)) ∧ ((Valid f 178452239990146232763316765127797612524601344 ∧ Valid f 11692013144925625246877109692749210767967937101824) ∧ (Valid f 50216813883093446156964717286908962359837790166432752861184 ∧ Valid f 179105582134634434613166444374066607490596864))))
def RootsLLLLLR (f : Nat → Bool) : Prop := (((Valid f 11692013798267769735078959542428457036962903097344 ∧ (Valid f 50216813883093446810306861775110812209517036435427718856704 ∧ Valid f 11692191507331070525982118655183442203593653878784)) ∧ (Valid f 50216813883093624519370162566013971322272021602058469638144 ∧ (Valid f 50216813894785459212055797666658317698256104572413882138624 ∧ Valid f 25108406947392819186041555504221542509420207914052143284224))) ∧ ((Valid f 10889035741470030830827987437816582766624 ∧ (Valid f 8744 ∧ Valid f 2097704)) ∧ ((Valid f 137438954024 ∧ Valid f 590295810358705652264) ∧ (Valid f 2105384 ∧ Valid f 137438961704)))) ∧ (((Valid f 590295810358705659944 ∧ (Valid f 137441050664 ∧ Valid f 590295810358707748904)) ∧ ((Valid f 590295810496144605224 ∧ Valid f 2975429016356685924523747567383381240971264) ∧ (Valid f 713811682219520298560974767508049904244097024 ∧ Valid f 46768052582424759922875946478703839931325894098944))) ∧ ((Valid f 200867255532373784630581128083003357147058157525185157136384 ∧ (Valid f 716425050797473105960373484493125884108079104 ∧ Valid f 46768055195793337875683345877420825007305758081024)) ∧ ((Valid f 200867255532373787243949706035810756545775142601165021118464 ∧ Valid f 46768766032046541039295982328440765673828761206784) ∧ (Valid f 200867255532374498080202909199423392996795083267688024244224 ∧ Valid f 200867255579141836850945449602000778500731415149109674246144))))
def RootsLLLLL (f : Nat → Bool) : Prop := RootsLLLLLL f ∧ RootsLLLLLR f
def RootsLLLLRL (f : Nat → Bool) : Prop := (((Valid f 43556142965880123323311949751266331066496 ∧ (Valid f 33416 ∧ Valid f 8389256)) ∧ (Valid f 549755814536 ∧ (Valid f 2361183241434822607496 ∧ Valid f 8421512))) ∧ ((Valid f 549755846792 ∧ (Valid f 2361183241434822639752 ∧ Valid f 549764202632)) ∧ ((Valid f 2361183241434830995592 ∧ Valid f 2361183241984578420872) ∧ (Valid f 11370875573030079695092125881939966554013696 ∧ Valid f 2854715888385684530240896205644606058566516736)))) ∧ (((Valid f 187072209798858547294839782911950972131745166524416 ∧ (Valid f 803469022129495137991484019935349425585368242507182218674176 ∧ Valid f 2865692036413086321318370816981925173995241472)) ∧ ((Valid f 187072220775006574696630860386562309450860595249152 ∧ Valid f 803469022129495148967632047337140503059979579826297647398912) ∧ (Valid f 187075064120019387351081406190642072116952607752192 ∧ Valid f 803469022129497992312644859991591048864059342492389659901952))) ∧ ((Valid f 803469022316567347395615021601900590879804670018076259909632 ∧ (Valid f 401734511158285106628215744340503693564227728614703644016640 ∧ Valid f 174224571863520493293247799005065324265984)) ∧ ((Valid f 33686144 ∧ Valid f 33686048) ∧ (Valid f 2199023387168 ∧ Valid f 9444732965739290559008))))
def RootsLLLLRR (f : Nat → Bool) : Prop := (((Valid f 2199056810528 ∧ (Valid f 2199056941568 ∧ Valid f 9444732965739324113408)) ∧ (Valid f 9444732967938313814528 ∧ (Valid f 9444732967938347237888 ∧ Valid f 29642774844752946028434172162224104410437116074403984394101141506026860716294736))) ∧ ((Valid f 29642774844752946028434172162224104410437116074403984394105863872508630849880656 ∧ (Valid f 29642774844752946028434172162224104410437116074403984394105863872509730344731216 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361442896)) ∧ ((Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361508416 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361508368) ∧ (Valid f 748288883132693406010933534038733200116892129296384 ∧ Valid f 748300256512744656628735717255052250781260179308544)))) ∧ (((Valid f 3213876089266269389615127193632012456011702642385754787938304 ∧ (Valid f 11462768145652345285273483267927700695980965888 ∧ Valid f 748288883100026298786523441546249237803442380996608)) ∧ ((Valid f 748300256480077549404325624762568288467810431008768 ∧ Valid f 3213876088517991969250579439966364195456237369969558639607808) ∧ (Valid f 3213876089266269389582460086407602363519218680072305039638528 ∧ Valid f 748300301070678910724101877003176846326716860203008))) ∧ ((Valid f 3213876088517992013841180801286140447696845927828465068802048 ∧ (Valid f 3213876089266269434173061447727378615759827237931211468832768 ∧ Valid f 3213876089266280807553112698345180798976146288595579518844928)) ∧ ((Valid f 374150150649674330647486262225282291260432549150720 ∧ Valid f 1606938044258996007034925275928505547572116832011306653450240) ∧ (Valid f 1606938044633134717200865599149124631603607487062679853465600 ∧ Valid f 1606938044633140403890891224458025723211767012394863878471680))))
def RootsLLLLR (f : Nat → Bool) : Prop := RootsLLLLRL f ∧ RootsLLLLRR f
def RootsLLLL (f : Nat → Bool) : Prop := RootsLLLLL f ∧ RootsLLLLR f
def RootsLLLRLL (f : Nat → Bool) : Prop := (((Valid f 1606938044633140426186191905117913849332071291324317093068800 ∧ (Valid f 1606938044633140426169858351505708803085829310167592218918912 ∧ Valid f 696898287454081973172991196020261297063936)) ∧ (Valid f 43016 ∧ (Valid f 8796093032456 ∧ Valid f 134252552))) ∧ ((Valid f 8796093057032 ∧ (Valid f 14637586295471088944340522113284941383991296 ∧ Valid f 45675413380286921971238723685360805124878893056)) ∧ ((Valid f 2993155356740902872686923910975610601216110479015936 ∧ Valid f 12855504354071922207822910434935078193750286927223103313412096) ∧ (Valid f 45683776159736370954916799579713048260443635712 ∧ Valid f 2993155365103682322135907589051504953459246043758592)))) ∧ (((Valid f 2993201025879476313586789883434668200979429538660352 ∧ (Valid f 6427752178532561622423657414958222316268700135403902656839680 ∧ Valid f 2787593149816327892691964784081045188255744)) ∧ ((Valid f 537012224 ∧ Valid f 151115727451828646979584) ∧ (Valid f 35184908969984 ∧ Valid f 151115727451829183719424))) ∧ ((Valid f 151115727487013018937344 ∧ (Valid f 35184909099008 ∧ Valid f 151115727451829183848448)) ∧ ((Valid f 151115727487013019066368 ∧ Valid f 35184908967968) ∧ (Valid f 151115727487013555806208 ∧ Valid f 474284397516047136454946754595585670566993857190463750305618264096429771459732496))))
def RootsLLLRLR (f : Nat → Bool) : Prop := (((Valid f 474284397516047136454946754595585670566993857190463750305693821960138093597107216 ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960155685514716176 ∧ Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783151616)) ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783086096 ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783150608 ∧ Valid f 182735790648197196431609540482060775486488838144))) ∧ ((Valid f 11972621461100738540256242298548183022419428889329664 ∧ (Valid f 51422017416287688865428768789248859429646888326447400226914304 ∧ Valid f 11972804104203914506059771476080836012500162868936704)) ∧ ((Valid f 51422017416287871508531944755052388607179541316528134206521344 ∧ Valid f 51422017428260310233842035098112199296187242278172076607012864) ∧ (Valid f 11972804148108506615666935785979281361776624583835648 ∧ Valid f 51422017416287871552436536864659552917077986665804595921420288)))) ∧ (((Valid f 51422017428260310277746627207719363606085687627448538321911808 ∧ (Valid f 51422017428260492920849803173522892783618340617529272301518848 ∧ Valid f 5986402075801943544339407841337532664657873825955840)) ∧ ((Valid f 25711008708143935777965958668835716406886885316671859494748160 ∧ Valid f 25711008714130155140621003840365621751390735797493830694993920) ∧ (Valid f 25711008714130246484467892503927274466277366571463650899394560 ∧ Valid f 25711008714130246462172591823267386340157062292534197684797440))) ∧ ((Valid f 25711008714130246484124887878070968495106284967172428542246912 ∧ (Valid f 11150372599265311570767859136324180753022976 ∧ Valid f 2147649536)) ∧ ((Valid f 140737488521216 ∧ Valid f 604462909807314587518976) ∧ (Valid f 140737488519296 ∧ Valid f 140739636002816))))
def RootsLLLRL (f : Nat → Bool) : Prop := RootsLLLRLL f ∧ RootsLLLRLR f
def RootsLLLRRL (f : Nat → Bool) : Prop := (((Valid f 604462909807316735000576 ∧ (Valid f 604462909948052075872256 ∧ Valid f 140739635873792)) ∧ (Valid f 604462909807316734871552 ∧ (Valid f 604462909948052075743232 ∧ Valid f 604462909948054223224832))) ∧ ((Valid f 1897137590064188545819787018382342682267975428761855001222473056385719085838730304 ∧ (Valid f 1897137590064188545819787018382342682267975428761855001222775287840552374388229184 ∧ Valid f 1897137590064188545819787018382342682267975428761855001222775287840622742058665024)) ∧ ((Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132406784 ∧ Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132405824) ∧ (Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132341312 ∧ Valid f 730807267426735239741669428645019150993028284416)))) ∧ (((Valid f 205688069665150755325819909103449452949854270081838647980589056 ∧ (Valid f 205688069665151486075941676267454472819097637027328214649798656 ∧ Valid f 205688069713041240977182037639693715575128440873903984251764736)) ∧ ((Valid f 47891216414724963161876839984804370461939867584561152 ∧ Valid f 205688069665151486032037084157847308509199191678051752934899712) ∧ (Valid f 205688069713041240933277445530086551265229995524627522536865792 ∧ Valid f 205688069713041971683399212694091571134473362470117089206075392))) ∧ ((Valid f 23945608235260191150584638980983489046656018840289280 ∧ (Valid f 102844034832575743043916251648569873243180899654711961515458560 ∧ Valid f 102844034856520620494536432334689494621196301577999846316441600)) ∧ ((Valid f 102844034856520985869923986988936105480742824673879127134044160 ∧ Valid f 102844034856520985869597315916692004555817985050744629651046400) ∧ (Valid f 102844034856520985847645019861888422400868762376106398793596928 ∧ Valid f 44601490397061246283071436545296723012091904))))
def RootsLLLRRR (f : Nat → Bool) : Prop := (((Valid f 172544 ∧ (Valid f 2417851639229258349584384 ∧ Valid f 2417851639229258349576704)) ∧ (Valid f 2417851639229258349552128 ∧ (Valid f 2417851639792208302965248 ∧ Valid f 7588550360256754183279148073529370729071901715047420004891101151362490972529377536))) ∧ ((Valid f 58713680718006406239824508264707014277464064 ∧ (Valid f 2923061814117951979293116196693031741260818284544 ∧ Valid f 822752278660603021136024047424818138237899193282491880627503104)) ∧ ((Valid f 2923059200749374026485716797976046665280954302464 ∧ Valid f 191561942664162194862983456740921191432968359362166784) ∧ (Valid f 822752278660603021133410678846865330838500476297415900763521024 ∧ Valid f 2923050837969924577502038722081694422145389559808)))) ∧ (((Valid f 822752278660603021125047899397416347160424581945172765198778368 ∧ (Valid f 822752278660605944125534968053436426637398049727131031875616768 ∧ Valid f 822752278852164963730496413542393397661521265113434110283481088)) ∧ ((Valid f 95782432857412970107848719143175012664192719713730560 ∧ Valid f 411376139330302972092037212099789656191964655096416490414407680) ∧ (Valid f 411376139426082481894517934844268141704026262789568029618339840 ∧ Valid f 411376139426083943396068153461254585142212355173085152888750080))) ∧ ((Valid f 411376139426083943394761469172278181442512996680547162956759040 ∧ (Valid f 411376139426083943390580079447553689603475049504425595174387712 ∧ Valid f 178405961588244985132285746181186892048367616)) ∧ ((Valid f 11010056 ∧ Valid f 136839176) ∧ (Valid f 2251799816306696 ∧ Valid f 2251799822598152))))
def RootsLLLRR (f : Nat → Bool) : Prop := RootsLLLRRL f ∧ RootsLLLRRR f
def RootsLLLR (f : Nat → Bool) : Prop := RootsLLLRL f ∧ RootsLLLRR f
def RootsLLL (f : Nat → Bool) : Prop := RootsLLLL f ∧ RootsLLLR f
def RootsLLRLLL (f : Nat → Bool) : Prop := (((Valid f 3746527915612080055285708376801784187150401536 ∧ (Valid f 46563958696790876487034287460286638278632800256 ∧ Valid f 766247771324976959379333806744291029712163475476709376)) ∧ (Valid f 3291009114642412085201970895314861303134608169169953641082126336 ∧ (Valid f 48704830235849816308621716414460880983206920192 ∧ Valid f 766247773465848498438273628331719983886406180050829312))) ∧ ((Valid f 3291009114642412087342842434373801124722037123344196345656246272 ∧ (Valid f 766247816283279279617070060080299067371260271533228032 ∧ Valid f 3291009115408659854921291478141054876180619776254575633982554112)) ∧ ((Valid f 1645504557704329952169870057912990195158031880723242638544732160 ∧ Valid f 713623846352979940529142984724747568193470464) ∧ (Valid f 573046784 ∧ Valid f 9007199290916864)))) ∧ (((Valid f 38685626227668133626773504 ∧ (Valid f 9007199794233344 ∧ Valid f 572522528)) ∧ ((Valid f 9007199827263488 ∧ Valid f 38685626227668134163120128) ∧ (Valid f 38685626236675332880990208 ∧ Valid f 38685626236675333384306688))) ∧ ((Valid f 121416805764108066932466369176469931665150427440758720078238275608686021425240473616 ∧ (Valid f 121416805764108066932466369176469931665150427440758720078257618421795351892408401936 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035772416)) ∧ ((Valid f 121416805764108066932466369176469931665150427440758720078257618421799855491767336976 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492018995216) ∧ (Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035510288 ∧ Valid f 194997716015951768749588320576037273008292757504))))
def RootsLLRLLR (f : Nat → Bool) : Prop := (((Valid f 3064991094041789066305598028428334853739373795668393984 ∧ (Valid f 13164036458569648349549764810047708013989603411570534458090061824 ∧ Valid f 3064991265311512191020783755422651187678790161597988864)) ∧ (Valid f 13164036458569648520819487934762893740983919745509950824019656704 ∧ (Valid f 13164036461634639419863560985116723019823934023212051611395293184 ∧ Valid f 3064991276551087771080217818756653197093564360612118528))) ∧ ((Valid f 13164036458569648532059063514822327804317921754924725023033786368 ∧ (Valid f 3064991093863393993753094513326879935545624720203317248 ∧ Valid f 13164036461634639431103136565176157083157936032626825810409422848)) ∧ ((Valid f 13164036461634639602372859689891342810152252366566242176339017728 ∧ Valid f 1532495638721564234028592107224456377993468318717050880) ∧ (Valid f 6582018229284824266475552105899647100005090656909048649927884800 ∧ Valid f 6582018230817319807341435519740123392139984426534068863820103680)))) ∧ (((Valid f 6582018230817319715997588631076561739425097795760099043615703040 ∧ (Valid f 6582018230817319801632450193434154602922255962729807226580500480 ∧ Valid f 6582018230817319807252237983463871634589256967437194326087565312)) ∧ ((Valid f 2854495385411919762116571938898990272773881856 ∧ Valid f 2189950976) ∧ (Valid f 36028797061431296 ∧ Valid f 154742504910672534404857856))) ∧ ((Valid f 36028799208390656 ∧ (Valid f 154742504910672536551817216 ∧ Valid f 154742504946701331423297536)) ∧ ((Valid f 36028799175360512 ∧ Valid f 154742504910672536518787072) ∧ (Valid f 154742504946701331390267392 ∧ Valid f 154742504946701333537226752))))
def RootsLLRLL (f : Nat → Bool) : Prop := RootsLLRLLL f ∧ RootsLLRLLR f
def RootsLLRLRL (f : Nat → Bool) : Prop := (((Valid f 485667223056432267729865476705879726660601709763034880312953102434744085700910776384 ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687181407569582489664 ∧ Valid f 485667223056432267729865476705879726660601709763034880313030473687199421967018229824)) ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968091709504 ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968075194432 ∧ Valid f 745201701554099302897557561798817648083841581056))) ∧ ((Valid f 52656145834278593363409896730483059955162693140950693883030798336 ∧ (Valid f 12259965071950406459377834129627749521586374169262555136 ∧ Valid f 52656145834278594093982309434346274071872823752911016818949226496)) ∧ ((Valid f 52656145846538557690158601635761591187232880863719419968451772416 ∧ Valid f 12259965060710830879318400066293747512171599970248425472) ∧ (Valid f 52656145834278594082742733854286840008538821743496242619935096832 ∧ Valid f 52656145846538557678919026055702157123898878854304645769437642752)))) ∧ (((Valid f 52656145846538557678740663650256878018889916420073210143720865792 ∧ (Valid f 6129982537491675681260482378499965259308151300203479040 ∧ Valid f 26328072917139297048507627168744702349622502374970472625046814720)) ∧ ((Valid f 26328072923269279211971160824106607518162077453470553480615690240 ∧ Valid f 26328072923269278846595773269452360907302530930374674199798087680) ∧ (Valid f 26328072923269279211881979621383967965657596236354835667757301760 ∧ Valid f 26328072923269279206262191831354250933990595231647448568250236928))) ∧ ((Valid f 11417981541647679048466287755595961091095527424 ∧ (Valid f 44040704 ∧ Valid f 618970019642690137493602304)) ∧ ((Valid f 618970019642690137491505664 ∧ Valid f 8625586688) ∧ (Valid f 144115188111507968 ∧ Valid f 618970019642690137485214208))))
def RootsLLRLRR (f : Nat → Bool) : Prop := (((Valid f 14986274997984442271605295927018703997343105024 ∧ (Valid f 49039857322694544240879683619921896555019350841894109184 ∧ Valid f 210624583337114373410822156140753443388902193480317921440640794624)) ∧ (Valid f 2937275925813437298738445818374859995741016817664 ∧ (Valid f 49039857321981094619098567199886046818093608339027001344 ∧ Valid f 210624583337114373410108706518972326968866343743392178937773686784))) ∧ ((Valid f 2935135054274378358916858389420685753036442697728 ∧ (Valid f 210624583337114376330970935417147360034155286973984970479740387328 ∧ Valid f 49039857319840223080039627378298617863919365634452881408)) ∧ ((Valid f 210624583337114373407967834979913387147278914789217936233199566848 ∧ Valid f 210624583386154230715676104222808628495595515417218583077750571008) ∧ (Valid f 210624583337114376330257485795366243614119437237059227976873279488 ∧ Valid f 210624583386154230714962654601027512075559665680292840574883463168)))) ∧ (((Valid f 24519930128557987334452531298125571495490178155072716800 ∧ (Valid f 105312291668557188172621793284389411182615719958139463454446059520 ∧ Valid f 105312291693077116826475927905837031856774020272139786876721561600)) ∧ ((Valid f 105312291693077115364974377687220045413335834179756269753451151360 ∧ Valid f 105312291693077116826119203094946473646756095403676915625288007680) ∧ (Valid f 105312291693077116825048767325417003735962380926589794273000947712 ∧ Valid f 2475880078570760550469339136))) ∧ ((Valid f 2475880079147221302235891712 ∧ (Valid f 842498333348457494542454670967768498622328934674453621683693551616 ∧ Valid f 842498333348457493811882258263905284505618804062493298747775123456)) ∧ ((Valid f 842498333348457493811704549200604493602459691307508132117024342016 ∧ Valid f 842498333544616923042537626172185458995726093819510719495228358656) ∧ (Valid f 842498333348457494359767663199693087928841503576114264487999045632 ∧ Valid f 842498333544616923590600740171274053322107906088116851866203062272))))
def RootsLLRLR (f : Nat → Bool) : Prop := RootsLLRLRL f ∧ RootsLLRLRR f
def RootsLLRL (f : Nat → Bool) : Prop := RootsLLRLL f ∧ RootsLLRLR f
def RootsLLRRLL (f : Nat → Bool) : Prop := (((Valid f 842498333544616922860028327467410839205397775476156528930284634112 ∧ (Valid f 842498333544616922859850618404110048302238662721171362299533852672 ∧ Valid f 98079715117897626197369937403689178366510195403149803520)) ∧ (Valid f 182687704666362864775460604089535377457528438784 ∧ (Valid f 2305843009752670208 ∧ Valid f 31082702275611665134711390509176302506278509424834232340033950315980763005892438265856))) ∧ ((Valid f 3106407390767671497451252104471610245382236274688 ∧ (Valid f 784637717106739211585339338944840741051838636628375502848 ∧ Valid f 3369993333393829974516781001983319495248525491856615766208322469888)) ∧ ((Valid f 1684996667089233847295738107682201387099143261224555688427121541120 ∧ Valid f 1684996667089233847295382689555599805292825035714585355165619978240) ∧ (Valid f 1684996667089233845834237864147873377059404774490664709293783121920 ∧ Valid f 1684996667089233847272903538395480937166157031695755806767591718912)))) ∧ (((Valid f 730750818665451459101842416358141509830113755136 ∧ (Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556671012864 ∧ Valid f 3656619739085268480582899421588742863593349840896)) ∧ ((Valid f 779288390590053360369394907178560668645732646912 ∧ Valid f 3138550868426956846341357355779362964207354546513502011392) ∧ (Valid f 13479973333575319898067124007933277980994101967426463064833289879552 ∧ Valid f 6739986668356935384729939629486210719494720820215797928194316697600))) ∧ ((Valid f 6739986668356935384728517956979804392269447918175916595148310446080 ∧ (Valid f 6739986668356935384707109241589214994053573628634174168102569246720 ∧ Valid f 158456325065422163345244422144)) ∧ ((Valid f 36893488156546039808 ∧ Valid f 158456325065422163343633809408) ∧ (Valid f 158456325065422163343130492928 ∧ Valid f 158456325065422163343097069568))))
def RootsLLRRLR (f : Nat → Bool) : Prop := (((Valid f 12554203474609803325665199006700005518084953815524891951104 ∧ (Valid f 12554203474438533602540483820973011201751014399158962356224 ∧ Valid f 12554203474427160222489233203170827985431963734790912344064)) ∧ (Valid f 53919893346855483063761145795038097489198833759076563400275120881664 ∧ (Valid f 12554203473879097108490144608844446173163357602419937640448 ∧ Valid f 53919893346855483063213082681039008894872451946807957267904146178048))) ∧ ((Valid f 12554203473707827385365429423117451856829418186054008045568 ∧ (Valid f 53919893346855483063041812957914293709145457630474017851538216583168 ∧ Valid f 53919893346855483063030439577863043091343274414154967187170166571008)) ∧ ((Valid f 11692013098647223345629478661730264157281820082176 ∧ Valid f 633825300114114700920150294536) ∧ (Valid f 633825300114114701332467154952 ∧ Valid f 633825300114114709578804363272)))) ∧ (((Valid f 633825300114116952582525026312 ∧ (Valid f 215679573337205118415796186192115421052612056396682897494520329404416 ∧ Valid f 215679573337205118556100343375882101200165800337446067381489853530112)) ∧ ((Valid f 215679573337205121362183487051215704151240679152709465120880336044032 ∧ Valid f 215679573337205884616798566741955706843607716904353650235091579830272) ∧ (Valid f 46768052394588893382517914646921056629127280328704 ∧ Valid f 9044720089038848))) ∧ ((Valid f 37520834297888 ∧ (Valid f 2535301200456458840514240708608 ∧ Valid f 9009535716950048)) ∧ ((Valid f 9042521065783328 ∧ Valid f 7957171782556586274486115970349133441607298412757563479047423630290551956722979952394256) ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124476655599616 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780181620877028229136))))
def RootsLLRRL (f : Nat → Bool) : Prop := RootsLLRRLL f ∧ RootsLLRRLR f
def RootsLLRRRL (f : Nat → Bool) : Prop := (((Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186106884469555216 ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186123377143971856 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124459475730448)) ∧ (Valid f 3077758760035500484610121444999227815697192471062642688 ∧ (Valid f 12767678303733656929168860729440276447152043278204928 ∧ Valid f 862718293348820486197022786507396074983779320130746779109542223413248))) ∧ ((Valid f 3065786138622496616939938328880446853187608888253349888 ∧ (Valid f 862718293348823539215483105270356085753247471137323519566387198558208 ∧ Valid f 862718293348820474224401373503528404800663201349784269525959414120448)) ∧ ((Valid f 3077010471197197951351742628395707906778566450183405568 ∧ Valid f 862718293348823550439815679971690497557546986398377110523949128613888) ∧ (Valid f 1538908610050502304881295531211683647502708262473564160 ∧ Valid f 431359146674411775623282291889174454202990507028882668687011946168320)))) ∧ (((Valid f 431359146674410243127741426005760613726698372135113043666798053949440 ∧ (Valid f 431359146674411769636971585387240619111432447638401413895220541521920 ∧ Valid f 431359146674411775249137872737907825013582205268928209374001506549760)) ∧ ((Valid f 187072209578355573530071658587684226516509121314816 ∧ Valid f 36172283286388736) ∧ (Valid f 143486267424896 ∧ Valid f 10141204801825835355459893067776))) ∧ ((Valid f 36031545798033536 ∧ (Valid f 10141204801825871382057888776192 ∧ Valid f 31828687130226345097944463881396533766429193651030253916189694521162207826888569735086144)) ∧ ((Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744494556547907584 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120726480158038425664) ∧ (Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744424187803729984 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744493457036279872))))
def RootsLLRRRR (f : Nat → Bool) : Prop := (((Valid f 12308790173627061671558124920093859052070578371864559616 ∧ (Valid f 48825846699994360834314583014708895070416660726808576 ∧ Valid f 3450873173395281942543224631089317417574257377470776398246656507641856)) ∧ (Valid f 12260899687975046200877392455618735202032244040627388416 ∧ (Valid f 3450873173395294154617065906141157460652129981497083360074036408221696 ∧ Valid f 3450873173395281894652738979073846736841792902346926359912325270470656))) ∧ ((Valid f 12308041884788791805406970513582831627114265800733622272 ∧ (Valid f 3450873173395294201759262719886761990230187945593508442095796514455552 ∧ Valid f 6154494468924891115248983250677215889255501422510735360)) ∧ ((Valid f 1725436586697647101353157890438593540613087858596829919416420401152000 ∧ Valid f 1725436586697640971370994426904938178707919319021751419335564832276480) ∧ (Valid f 1725436586697647077407915064430858200246855621034904900249254782566400 ∧ Valid f 1725436586697647100979013471303660465035884603083117441260134835683328)))) ∧ (((Valid f 748288838313422294120286634350736906066036485259264 ∧ (Valid f 2886218023424 ∧ Valid f 40564819207303340850780720594944)) ∧ ((Valid f 40564819207303340850643281641984 ∧ Valid f 40564819207303340850230964781568) ∧ (Valid f 40564819207303484965281601683968 ∧ Valid f 127314748520905380391777855525586135065716774604121015664758778084648831307550155771740416))) ∧ ((Valid f 192544071708522474055826254601373990141551176941830144 ∧ (Valid f 49040839436808729834228137745017479217988860696544149504 ∧ Valid f 982129100460591332896396700878589988213851993145344)) ∧ ((Valid f 13803492693581127575851640824840417665935094151926115299533835116478464 ∧ Valid f 192497303656302109734307257180020316883927252424720384) ∧ (Valid f 49040792668756509469906618747596125544731236772027039744 ∧ Valid f 13803492693581176615662180480889296239657445047173070042556755150372864))))
def RootsLLRRR (f : Nat → Bool) : Prop := RootsLLRRRL f ∧ RootsLLRRRR f
def RootsLLRR (f : Nat → Bool) : Prop := RootsLLRRL f ∧ RootsLLRRR f
def RootsLLR (f : Nat → Bool) : Prop := RootsLLRL f ∧ RootsLLRR f
def RootsLL (f : Nat → Bool) : Prop := RootsLLL f ∧ RootsLLR f
def RootsLRLLLL (f : Nat → Bool) : Prop := (((Valid f 13803492693581127575804872772620053344416096730572442041909910599368704 ∧ (Valid f 192356999499118343054159703436079553714040282900594688 ∧ Valid f 13803492693581127767226511223498169387198400887127079025360266023927808)) ∧ (Valid f 49040652364599325703226471193852184781561349802502914048 ∧ (Valid f 13803492693581176615521876323705529559509891303232306872669785626247168 ∧ Valid f 13803492693581127575664568615436286664268542986631678872022941075243008))) ∧ ((Valid f 13803492693581127767179743171277805065679403465773405767736341506818048 ∧ (Valid f 13803492693581176615475108271485165237990893881878633615045861109137408 ∧ Valid f 24616574834127726794194457465269455925323135994801684480)) ∧ ((Valid f 6901746346790588404009589989916707360976813994979687978795986363351040 ∧ Valid f 6901746346790563884080936135782085913356139836679373978472564087848960) ∧ (Valid f 6901746346790588308228618685885765999511885044731987902127323889008640 ∧ Valid f 6901746346790588403986205963806525200217315284302851349984024104796160)))) ∧ (((Valid f 6901746346790588403916053885214641860143538412332469765040539342733312 ∧ (Valid f 162259276829213363576295963754496 ∧ Valid f 576504732768536576)) ∧ ((Valid f 162259276829213363435558475401216 ∧ Valid f 576610285884803072) ∧ (Valid f 162259276829213939861126406735872 ∧ Valid f 509258994083621521567111422102344540262867098416484062659035112338595325229161326900675584))) ∧ ((Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910857115905818624 ∧ (Valid f 509258994083621521567111422102344540262867098416484062659116241977009931622626739754107904 ∧ Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910786747161641984)) ∧ ((Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910839523719775232 ∧ Valid f 196222285493252101342574523552525037403307969986309390336) ∧ (Valid f 62856262419024370993558159258634891305382608105373696 ∧ Valid f 55213970774324510362334309316543676325712949062824992550662540598706176))))
def RootsLRLLLR (f : Nat → Bool) : Prop := (((Valid f 196174395007600739214038279289899763232515904650038214656 ∧ (Valid f 55213970774324706473873054498258519370434079703953333761184582531547136 ∧ Valid f 55213970774324510314443823665181547789468686437550821758597204327530496)) ∧ (Valid f 196210312871839783484156053048348598604006968848214392832 ∧ (Valid f 55213970774324706509790918737302789488207838152788705252248780707725312 ∧ Valid f 55213970774324706461900433085940660951963575527514534460183444436549632))) ∧ ((Valid f 98112645170309575288630902205257137536196201422457405440 ∧ (Valid f 27606985387162255182669578341796455506496903526031330817547699602063360 ∧ Valid f 27606985387162353238438950932653877028857468846595501422808720568483840)) ∧ ((Valid f 27606985387162353256397883052176012087744348071013187168340819656572928 ∧ Valid f 11972621413014756705924586149611790497056583764148224) ∧ (Valid f 44117904072704 ∧ Valid f 649037107316853453610429945217024)))) ∧ (((Valid f 649037107316853453610292506271744 ∧ (Valid f 649037107316853453601633852203008 ∧ Valid f 206574487426899142070581628995450307130248129354399744)) ∧ ((Valid f 220855883097298041404439906967369367655634598190255755838819914674601984 ∧ Valid f 784652729468153758514249466151559963671972336297085763584) ∧ (Valid f 15012544821450627925604578494353623961986784269697024 ∧ Valid f 220855883097298041212924732411527849254223737711114028943106514243026944))) ∧ ((Valid f 220855883097298825850594887694228739834519120754769120680908082405965824 ∧ (Valid f 220855883097298041212877964361920853510657547689159072670558569589899264 ∧ Valid f 203581332076433046043916810350739324290073824694632448)) ∧ ((Valid f 220855883097298041401493519666510267372535969567499729271193554667962368 ∧ Valid f 220855883097298041401446751616903271628969779545544772998645610014834688) ∧ (Valid f 784649736312803292418222801332915252689132161992425996288 ∧ Valid f 220855883097298825847648500393369639551420492132013094113281722399326208))))
def RootsLRLLL (f : Nat → Bool) : Prop := RootsLRLLLL f ∧ RootsLRLLLR f
def RootsLRLLRL (f : Nat → Bool) : Prop := (((Valid f 220855883097298041209931577061061753227558919066403046102932209583259648 ∧ (Valid f 220855883097298825847601732343762643807854302110058137840733777746198528 ∧ Valid f 392428132016088898485700000221998028037602890565969510400)) ∧ (Valid f 110427941548649413027088109883937096364309801606408240093450430956175360 ∧ (Valid f 110427941548649020708229648217783153202379015073603216088275674548142080 ∧ Valid f 110427941548649413027064725859133598492526706595430761957176458629611520))) ∧ ((Valid f 110427941548649413025591532208704048350977392284052748673363278626291712 ∧ (Valid f 47890485652059026823698344598447161988226335056592896 ∧ Valid f 150083337224192)) ∧ ((Valid f 2596148429267413814415331501801472 ∧ Valid f 2596148429267413814414781746020352) ∧ (Valid f 2596148429267413814406535408812032 ∧ Valid f 242632655823127178868502941188226441791199297054703616)))) ∧ (((Valid f 239639500481023862291287106221591353303268127959678976 ∧ (Valid f 3138601938406555272989468421166627645845016579138799009792 ∧ Valid f 51070713226041444172974874365205652975181087534743552)) ∧ ((Valid f 883423532389192164842719463586350329487451511232247272899660007428063232 ∧ Valid f 883423532389192164842532391387922346513186751144427447809468228815552512) ∧ (Valid f 3138598945251213169672891205331661010756528647969703985152 ∧ Valid f 883423532389195303390594001573478558205681968528052376453126889597304832))) ∧ ((Valid f 883423532389192164839726308244247012910235676265612184411728838333038592 ∧ (Valid f 1569420695417413359248093089100595324757046665653696593920 ∧ Valid f 441711766194597651816519792593513690750327419028845567008905113643253760)) ∧ ((Valid f 441711766194596082541085945928897918102604272897625470988206088011120640 ∧ Valid f 441711766194597651816426256494299699263195038984935654463809224336998400) ∧ (Valid f 441711766194597651815023214922462032461719501545528022764939529095741440 ∧ Valid f 36894191834861010944))))
def RootsLRLLRR (f : Nat → Bool) : Prop := (((Valid f 36894053296395911168 ∧ (Valid f 10384593717069692151114289054220288 ∧ Valid f 10384593717069692151112090031095808)) ∧ (Valid f 12554454895823034837562403262724474679805148338315302273024 ∧ (Valid f 12554443671490460136227991458424959418751557380753372217344 ∧ Valid f 12554442923201666424296094399384608139451196613638922174464))) ∧ ((Valid f 3533694129556781213609518203107659837352305932076305930894529318495453184 ∧ (Valid f 12554407753626221091957873684666510583380066316555196039168 ∧ Valid f 12554407005337427380025976625626159304079705549440745996288)) ∧ ((Valid f 3533694129556781213573600338868615567234532173627470559403465120319275008 ∧ Valid f 12554395781004852678691564821326644043026114591878815940608) ∧ (Valid f 3533694129556781213562376006293914232822727874112209505812507558389219328 ∧ Valid f 3533694129556781213561627717500202300925668833760930205451740443939176448)))) ∧ (((Valid f 587719751372374016 ∧ (Valid f 41538374868278621615963722005610496 ∧ Valid f 41538374868278621039502969702711296)) ∧ ((Valid f 614741349136596992 ∧ Valid f 41538374868278621606956522751393792) ∧ (Valid f 130370302485407109521180524058200202307293977194619920040712988758680403185166549387019812864 ∧ Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495680671372336431104))) ∧ ((Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495392440996184981504 ∧ (Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495662656973827211264 ∧ Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495676167772709322752)) ∧ ((Valid f 212250632409925606882631063260317821931195368422428901376 ∧ Valid f 16091203179270238974350888770210532174177947674975666176) ∧ (Valid f 14134776518227074652757583185035181139382514960083198092969610393268781056 ∧ Valid f 199990668083176901977352532028247634208426642337007927296))))
def RootsLRLLR (f : Nat → Bool) : Prop := RootsLRLLRL f ∧ RootsLRLLRR f
def RootsLRLL (f : Nat → Bool) : Prop := RootsLRLLL f ∧ RootsLRLLR f
def RootsLRLRLL (f : Nat → Bool) : Prop := (((Valid f 209185641328372235127502614191149489310139077070109540352 ∧ (Valid f 14134776518227074833592057007388472387255709148951967506162013702981681152 ∧ Valid f 106508445936275027960310913694251961999725041061514444800)) ∧ (Valid f 7067388259113537424841635939157499042826726789188294959120872420661002240 ∧ (Valid f 7067388259113537326761921323829815088686639544134650080612162046934384640 ∧ Valid f 7067388259113537418711653775783146590187461173153201097736509377950515200))) ∧ ((Valid f 7067388259113537423309140398380813165262502254604128648592726744501321728 ∧ (Valid f 3064991081731777716716694054300618367246485443621945344 ∧ Valid f 11259136509476864)) ∧ ((Valid f 166153499473114484124235019042422784 ∧ Valid f 166153499473114484124234881605566464) ∧ (Valid f 166153499473114484121983219230834688 ∧ Valid f 52871096160586789459715952377214809819571247283525648384)))) ∧ (((Valid f 56539106072908298599536616183646558119842457136705473494737898156698107904 ∧ (Valid f 788469002543552212214262927986748721892897907353304694784 ∧ Valid f 788468955776213441471722525409363217956566025931654692864)) ∧ ((Valid f 56539106072908299335134475799273210131849030168853881631732676804827152384 ∧ Valid f 3831285620930740581142230026319562864828224363491753984) ∧ (Valid f 56539106072908298550496805643990509241268734785810226539994875236664213504 ∧ Valid f 56539106072908298550496758876651738498728332208424722603662993815014211584))) ∧ ((Valid f 52104895158206239619430161381554302148818506712275222528 ∧ (Valid f 56539106072908298598770415181266008279556666141044965823985157585447682048 ∧ Valid f 787702754773832891631436734413702710285813285360404267008)) ∧ ((Valid f 56539106072908299334368274796892660291563239173193373960979936233576726528 ∧ Valid f 56539106072908299334368228029553889549022836595807870024648054811926724608) ∧ (Valid f 56539106072908298549730557874271188658442541212764214932910253243763785728 ∧ Valid f 420286925466853028622399853425194188560329892537869271040))))
def RootsLRLRLR (f : Nat → Bool) : Prop := (((Valid f 28269553036454149693619685478382912952463105804939520397913217974455500800 ∧ (Valid f 28269553036454149693619662094713527581192904516246768429747277263630499840 ∧ Valid f 28269553036454149301300827017072177135902756824724940883878376479549030400)) ∧ (Valid f 28269553036454149693236561593523252661050009018416514594370906978005286912 ∧ (Valid f 12259964326927110866866776217202473468985941774487781376 ∧ Valid f 38281146596851712))) ∧ ((Valid f 664613997892457936490184676728635392 ∧ (Valid f 664613997892457936490184126981210112 ∧ Valid f 664613997892457936487932876923338752)) ∧ ((Valid f 61300008709699628075319330919787526967875071119475081216 ∧ Valid f 226156424291633194247962088801938702715825349957750181668541674612164919296) ∧ (Valid f 226156424291633194247961901732583619745663739648208165923214148925564911616 ∧ Valid f 3151577266862910015569514191406269423796163520729943375872)))) ∧ (((Valid f 3151577079793554932599352581096727408050835995043343368192 ∧ (Valid f 226156424291633197338239159885794007239858600134690062751502598536033206272 ∧ Valid f 13026399172424129037031399564552787683884788770691612672)) ∧ ((Valid f 226156424291633194199688479264663203677537418602515442384551392263381450752 ∧ Valid f 226156424291633194199688292195308120707375808292973426639223866576781443072) ∧ (Valid f 3150811019095331566525746937654810841143253141441617068032 ∧ Valid f 226156424291633197337473099187570641166252956692773495843919744934306906112))) ∧ ((Valid f 226156424291633197337472912118215558196091346383231480098592219247706898432 ∧ (Valid f 226156424291633194198922231497084754633770164851056859731641012975055142912 ∧ Valid f 1606438544250200032644629996127199181539906037945026478080)) ∧ ((Valid f 113078212145816598699769584296319569964883005646180508890239339691371397120 ∧ Valid f 113078212145816598699769490761642028479802200491409501017575576848071393280) ∧ (Valid f 113078212145816597130494150451076626698641609725322190834099973711745515520 ∧ Valid f 113078212145816598699386460412530345442999378770451217563784150047208243200))))
def RootsLRLRL (f : Nat → Bool) : Prop := RootsLRLRLL f ∧ RootsLRLRLR f
def RootsLRLRRL (f : Nat → Bool) : Prop := (((Valid f 2658455991569831782854224655310389248 ∧ (Valid f 2658455991569831782845217456089202688 ∧ Valid f 12618568283489728859722629421555645817916697932059780317184)) ∧ (Valid f 12615504040696835395428206847787979550286366517652875116544 ∧ (Valid f 12615503292419415063547560406549811487305056414906475085824 ∧ Valid f 904625697166532789362151612788371362109584482701662106107722828877234438144))) ∧ ((Valid f 12606309067451640062278056765625077695184654082919773503488 ∧ (Valid f 12606308319174219730397410324386909632203343980173373472768 ∧ Valid f 904625697166532789352956639543176028959434400538760251006010394144132825088)) ∧ ((Valid f 12603244076381326266102987750619243364573012565766468272128 ∧ Valid f 904625697166532789349892396750282564665011826771093983375678979737227624448) ∧ (Valid f 904625697166532789349891648472862232784365385532925920394368876990827593728 ∧ Valid f 196159429230833773869868419475239575503775068391804502016)))) ∧ (((Valid f 2884564357423824896 ∧ (Valid f 9802093385064906752 ∧ Valid f 578721348344348672)) ∧ ((Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878820466016525215596544 ∧ Valid f 33374797436264220037422214158899251790667258161822699530427842034205322878820464895023355265024) ∧ (Valid f 981566387079955067467697752036310435055426663108445208576 ∧ Valid f 196928670202291898154814790329217284065016076914688786432))) ∧ ((Valid f 3618502788666131107183521951678117092402911094936619759275681732797726195712 ∧ (Valid f 1809251394333065555651433486207972508073781069481989296458806041120824360960 ∧ Valid f 1809251394333065555651051858900432662703779723298470420636713484015202467840)) ∧ ((Valid f 1809251394333065555259116124323981587178632471104778846926220953516746211328 ∧ Valid f 39208373540259627008) ∧ (Valid f 42535295865117307972121157086140694528 ∧ Valid f 13538065608009262174737637637845831328087941405369941622784))))
def RootsLRLRRR (f : Nat → Bool) : Prop := (((Valid f 13535012589548943411777626868377680321511200948524966477824 ∧ (Valid f 13535000617110218101687283808566991313810239304582565986304 ∧ Valid f 14474011154664524441481373743013518878679669026996601214652901928114715623424)) ∧ (Valid f 13341918151399841415624475142956741364375239819129832603648 ∧ (Valid f 13341906178961116105534132083146052356674278175187432112128 ∧ Valid f 14474011154664524441288279304864416882526517301575662257516940798719581749248))) ∧ ((Valid f 13338853160500797342574121313677901350097537718342456967168 ∧ (Valid f 14474011154664524441285226286404098119566506532107511250940200341874606604288 ∧ Valid f 14474011154664524441285214313965372809476163472296822243239238697932206112768)) ∧ ((Valid f 3138550867693340381917894711603833208060401094268872032256 ∧ Valid f 170141183460469231778380624652461408256) ∧ (Valid f 46153029718781198336 ∧ Valid f 15901173732024462794326208753711608089228037131777056178176)))) ∧ (((Valid f 15888961658183187742486165675839004062921075304397155598336 ∧ (Valid f 15888913768428286502124793436596248032117228728627553632256 ∧ Valid f 57896044618658097727674406272041489610094334310314687635487879222756152180736)) ∧ ((Valid f 15705062193279281079483164032580966960886826609735123337216 ∧ Valid f 15705014303524379839121791793338210930082980033965521371136) ∧ (Valid f 57896044618658097727490506807137582947091332667056650533453630528094119919616 ∧ Valid f 15692802229683104787281748715465606903776018206585620791296))) ∧ ((Valid f 57896044618658097727478294733296307895251289589184046507146668700714219339776 ∧ (Valid f 57896044618658097727478246843541406654889917349941290476342822124944617373696 ∧ Valid f 18446744073709551616)) ∧ ((Valid f 6277101735386680763835789423207666416102355444464034512896 ∧ Valid f 37037603344084893696) ∧ (Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244146655065137618092032 ∧ Valid f 16477392055390037005068947235920124342268683041718090596352))))
def RootsLRLRR (f : Nat → Bool) : Prop := RootsLRLRRL f ∧ RootsLRLRRR f
def RootsLRLR (f : Nat → Bool) : Prop := RootsLRLRL f ∧ RootsLRLRR f
def RootsLRL (f : Nat → Bool) : Prop := RootsLRLL f ∧ RootsLRLR f
def RootsLRRLLL (f : Nat → Bool) : Prop := (((Valid f 15741794195774410353056940662887975934131688263069961551872 ∧ (Valid f 15692945900409310145696768351397559828903840953550359232512 ∧ Valid f 15692754341389705184251279394426535705688454650471951368192)) ∧ (Valid f 231584178474632390862834724355842517616129442889300294119171056626986345562112 ∧ (Valid f 13387881045004405066618519629185101028093304971395948609536 ∧ Valid f 13339032749639304859258347317694684922865457661876346290176))) ∧ ((Valid f 13338841190619699897812858360723660799650071358797938425856 ∧ (Valid f 231584178474632390860480811205072512329691021855597419213132673335312332619776 ∧ Valid f 12603434890023678207246340744662536514728462883228217245696)) ∧ ((Valid f 12603243331004073245800851787691512391513076580149809381376 ∧ Valid f 231584178474632390859745213345456885677679015282565270804995678556664203575296) ∧ (Valid f 12554395035638973038440679476201096286285229270630207062016 ∧ Valid f 231584178474632390859696365050091785470318842971074854699767831247144601255936)))) ∧ (((Valid f 231584178474632390859696173491072180508873354014103830576552444944066193391616 ∧ (Valid f 115792089237316195438111398482856267096758531574135579300672439990042216103936 ∧ Valid f 50216813883093446110686315385661331328966417508301952516096)) ∧ ((Valid f 633825300851984463696733667336 ∧ Valid f 633825302622871894772850622472) ∧ (Valid f 215679573588289187772803351252310881252771319732125794486844408201216 ∧ Valid f 215679574190890954369924704580546665880707295677951917155391721439232))) ∧ ((Valid f 215679586242926286312351771145262358439426814594474370526337986199552 ∧ (Valid f 215682864396536574652513876747930734411135959888581687423722001006592 ∧ Valid f 200867255532373784442745261542645325315865670033207810064384)) ∧ ((Valid f 38846776983896060233515008 ∧ Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282514234456598394401980416) ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725155515631914006227196897698775056 ∧ Valid f 34175792574734561318320347298712833833643272357706444319152665725156783263171421342764327606681616))))
def RootsLRRLLR (f : Nat → Bool) : Prop := (((Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282438676592872480078561296 ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282509512090115524756766736 ∧ Valid f 13218873219329986380392622916859946213672957102231476712293531648)) ∧ (Valid f 13167451201913698691575291018940770480423077434417865158146654208 ∧ (Valid f 862718296763563817479698818322186663522829182711807668621566885756928 ∧ Valid f 862731509008163714897744324323620856820277089433994563306442150903808))) ∧ ((Valid f 431365756236561936415596052980488309215454475561247384325294601011200 ∧ (Valid f 6609562151699700923811593618736307995180216012218346545128407040 ∧ Valid f 431359174218332651591427433109202597684169560033198843724749497958400)) ∧ ((Valid f 431365730525553228271751644314539349627587850621413477519517527572480 ∧ Valid f 431365754629623892156605777443970734745026888454458384261410057093120) ∧ (Valid f 803469022129495137770981046170581301263462680132831240257536 ∧ Valid f 155358773736687023062777856)))) ∧ (((Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130042549366016084157661184 ∧ (Valid f 136703170298938245273281389194851335334573089430825777276610662900622062527641636448410097344839744 ∧ Valid f 136703170298938245273281389194851335334573089430825777276610662900627133052671296910679816976465984)) ∧ ((Valid f 136703170298938245273281389194851335334573089430825777276610662900627133129740317911112426863984704 ∧ Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130042475579039789319454784) ∧ (Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130037826999533214512447552 ∧ Valid f 52865851249054391579917239894885737879076695190963210092162318336))) ∧ ((Valid f 209705414775798230958269609193487599752470802638405731337895936 ∧ (Valid f 52862637372965873599366199526844021433994974096925395772822781952 ∧ Valid f 1725463020050108392060773216130037486759838097685152290619231483985920)) ∧ ((Valid f 26433352467445202084250582559195130000916304211626704233593569280 ∧ Valid f 1725436691977191252764098736644894640634698435572958128217051071774720) ∧ (Valid f 1725462917206073559485395581466241648408371597925816663396123190231040 ∧ Valid f 1725463018443170347801782940609853465901615556824605271712071814217728))))
def RootsLRRLL (f : Nat → Bool) : Prop := RootsLRRLLL f ∧ RootsLRRLLR f
def RootsLRRLRL (f : Nat → Bool) : Prop := (((Valid f 3213876088517980551083924184682325205053850720531324961030144 ∧ (Valid f 2430247851246791168098304 ∧ Valid f 618982415854707670268248064)) ∧ (Valid f 40564819219699552865427321257984 ∧ (Valid f 12396212017532818686464 ∧ Valid f 621399677198126569912008704))) ∧ ((Valid f 40564821636960896284326965018624 ∧ (Valid f 2429657555436432462447104 ∧ Valid f 40565438189128899745206065168384)) ∧ ((Valid f 618981825558897311562596864 ∧ Valid f 40564819219109257055068615606784) ∧ (Valid f 621397906310695493795053568 ∧ Valid f 40564821635190008853250848063488)))) ∧ (((Valid f 2427886668005356345491968 ∧ (Valid f 40565438187358012314129948213248 ∧ Valid f 618980054671466235445641728)) ∧ ((Valid f 40564819217338369623992498651648 ∧ Valid f 40565440604619355733029591973888) ∧ (Valid f 621397316014885135089402368 ∧ Valid f 40564821634599713042892142412288))) ∧ ((Valid f 40565438186767716503771242562048 ∧ (Valid f 826970491026782870550782241771070804322988715675469762866970624 ∧ Valid f 210628801549480553245309353017833260189621811583956902339814621184)) ∧ ((Valid f 13803492697799339941049361197851701397297769775961555969004879640264704 ∧ Valid f 4218212366179849473471875064259072324914030657684896516931584) ∧ (Valid f 211451352960885623892602394863850392796787864241399469422384513024 ∧ Valid f 13803493520350751346120008490893547414430376942014213411571962210156544))))
def RootsLRRLRR (f : Nat → Bool) : Prop := (((Valid f 826769623771250496766513721081391679490966688100251979086823424 ∧ (Valid f 13803703322181809799890383249464323476619762240837081693004539157807104 ∧ Valid f 210628600682225020871525084497143581064789789556381684556034473984)) ∧ (Valid f 13803492697598472685516987413583180707618644943939528393787095860117504 ∧ (Valid f 211450750359119026771249066628065764860811918415276800875071275008 ∧ Valid f 13803493519748149579522887137565311629802440966068387288903414896918528))) ∧ ((Valid f 826167022004653375413185485296763743515020861977583431773585408 ∧ (Valid f 13803703321579208033293261896136087691991826264891255570335991844569088 ∧ Valid f 210627998080458423750171756261358953128813843730259016008721235968)) ∧ ((Valid f 13803492696995870918919866060254944922990708967993702271118548546879488 ∧ Valid f 13803704144130619438363909189177933709124433430943913012903074414460928) ∧ (Valid f 211450549491863494397464798107376085735979896387701583091291127808 ∧ Valid f 13803493519547282323990513353296790940123316134046359713685631116771328)))) ∧ (((Valid f 13803703321378340777760888111867567002312701432869227995118208064421888 ∧ (Valid f 6901852074174415902271879331237792100759992631282347935791452803563520 ∧ Valid f 105727383852114837123469047878934240643905758585280131461241896960)) ∧ ((Valid f 6901746761882747345085181413297220716259433982833571286182731154718720 ∧ Valid f 6901851662798276571970368792582608747354126632245005426899019628544000) ∧ (Valid f 6901852074073982274505692439103531755920430215271334148182560913489920 ∧ Valid f 6901852073772681391207131762439413863606462227298421086848287256870912))) ∧ ((Valid f 2476673436139882650194149376 ∧ (Valid f 2476068973230075335606798336 ∧ Valid f 842768298939893003949635271100876773868384493307348399230818451456)) ∧ ((Valid f 55214813336935380527331241264116156676713927039014416585501941690269696 ∧ Valid f 842562610870227853194366596851344559137234824315340222009196937216) ∧ (Valid f 55214813491201432776194307716144517541465536881145903988650053879201792 ∧ Valid f 842716876922476716260818625212209310747076955802743370121385869312))))
def RootsLRRLR (f : Nat → Bool) : Prop := RootsLRRLRL f ∧ RootsLRRLRR f
def RootsLRRL (f : Nat → Bool) : Prop := RootsLRRLL f ∧ RootsLRRLR f
def RootsLRRRLL (f : Nat → Bool) : Prop := (((Valid f 55214813285513363111043552447470268009250805731476911980472832257687552 ∧ (Valid f 51422017416287688817342786954917203280861611528501199376482304 ∧ Valid f 2607336594354402863611904)) ∧ (Valid f 649037109886411116057757743054848 ∧ (Valid f 2569557662491445701910528 ∧ Valid f 649037109885820820247399037411328))) ∧ ((Valid f 649037107468559476828499393650688 ∧ (Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520304301207775354900111691776 ∧ Valid f 887230667686495005883605820233864401917571327942324494190772224)) ∧ ((Valid f 220855883984327841628874819692027889450757243701708422333302420247937024 ∧ Valid f 220855883161776430223804172398986043433624636535655764890735337678045184) ∧ (Valid f 64478389025891984808908822105005477318895359909615607704715264 ∧ Valid f 220855883161575562968271798617330891321898319103032454300593533761880064)))) ∧ (((Valid f 3370867708557162397417056156000948969305740446521563622289459642368 ∧ (Valid f 220855883971673204530335271272134937973570588206846073757262926669938688 ∧ Valid f 874375163332423083682057716644951428990085668776143196696608768)) ∧ ((Valid f 220859253964805731104777230864578070165862147524583615954600215516807168 ∧ Valid f 220855883971472337274802897490479785861844270774222763167121122753773568) ∧ (Valid f 220859253142254319699706583571536224148729540358530958512033132946915328 ∧ Valid f 3370044956278501794395981459002820110381141770553530913402973585408))) ∧ ((Valid f 220855883148920925869732250197437939844711663608170105724554040183881728 ∧ (Valid f 110429627014642060065334607835349649560525648475393505540067389016637440 ∧ Valid f 1685465993039466378514040311038896216068867013303049507524029972480)) ∧ ((Valid f 110427942017975363150347441148300507408516710100213079146327842635120640 ∧ Valid f 110429627014541626437568420944522073504662489759081850244996487058554880) ∧ (Valid f 205688069665150755269371147819668813123446446114004797505929216 ∧ Valid f 2596148432292089546543255923982336))))
def RootsLRRRLR (f : Nat → Bool) : Prop := (((Valid f 3024675732278007759405056 ∧ (Valid f 2596148432289728363301821101408256 ∧ Valid f 644603024911706571702272)) ∧ (Valid f 2596148429874237907313997574602752 ∧ (Valid f 34996011596528190789960035633881941845650710894291398982812329702560546081213521385244781277180084224 ∧ Valid f 1042099321701955193688962416883243947735648641468141153692942336))) ∧ ((Valid f 883423533418435982139532021856085978058256595353280496578681911656841216 ∧ (Valid f 1029243817347883271495777092743779958486238876654202991763521536 ∧ Valid f 883437013390966088437299860225858506827422832624230665368031067044315136)) ∧ ((Valid f 883423533417632513117402526729465369611351325622787254218114695992180736 ∧ Valid f 883423532608539207833000922982937083518310643682090187712154322664947712) ∧ (Valid f 219347043041352172622628198203834006815048567787675402771628032 ∧ Valid f 883437012569017278798826334286144896594918161434123834048132531787661312)))) ∧ (((Valid f 883423532595683703478929000789751759378846654432680422898216160735526912 ∧ (Valid f 883437012568213809776696839159524288148012891703630591687565316123000832 ∧ Valid f 441718506805156565739326016418668166215995763934255687009691144531476480)) ∧ ((Valid f 6740610560483343501641238513723558757445500734877047451684584816640 ∧ Valid f 441711766818489778079377349670471597607960010433533981434732959005409280) ∧ (Valid f 441718506804754831228261268855357861992543129069009065829407536699146240 ∧ Valid f 441718506798728813562290055322075504146263769309550804602722063566766080))) ∧ ((Valid f 441718506393780426409024505885501056876290793473955650169458269070819328 ∧ (Valid f 822752278660603021077484591278675252493785784456019190023716864 ∧ Valid f 158459498458805163588671504384)) ∧ ((Valid f 10384593720243085533549394242043904 ∧ Valid f 3173430276488401583734784) ∧ (Valid f 158459356787810677499315093504 ∧ Valid f 10384752176416998334772752683106304))))
def RootsLRRRL (f : Nat → Bool) : Prop := RootsLRRRLL f ∧ RootsLRRRLR f
def RootsLRRRRL (f : Nat → Bool) : Prop := (((Valid f 158459347343077711760024797184 ∧ (Valid f 10384593720091969806097565595336704 ∧ Valid f 10384752175963651152417266742591488)) ∧ (Valid f 158458893995895356274084282368 ∧ (Valid f 10384593719638622623742079654821888 ∧ Valid f 10384752175821980157931177386180608))) ∧ ((Valid f 10384752175812535424965438095884288 ∧ (Valid f 139984046386112763159840142535527767382602843577165595931249318810242184324849556791522053118960336896 ∧ Valid f 139984046386112763159840142535527767382602843577165595931249318810236992027991021963893522622631182336)) ∧ ((Valid f 139984046386112763159840142535527767382602843577165595931249318810242184245621394277257715525416452096 ∧ Valid f 139984046386112763159840142535527767382602843577165595931249318810242184324849552069155570249315188736) ∧ (Valid f 139984046386112763159840142535527767382602843577165595931249318810242184324849481233658327204636983296 ∧ Valid f 139984046386112763159840142535527767382602843577165595931249318810242184324849254560067149461666725888)))) ∧ (((Valid f 1083076241830559445715282450237943594099964817809602370993127424 ∧ (Valid f 3533694130636631024908636466650035557708229062646158328065249187907764224 ∧ Valid f 1079862365742041465208800016450322515177991848367333508334485504)) ∧ ((Valid f 3533694130588422883580866758383776694937994184570492238251765402848722944 ∧ Valid f 1031654224414271756942541153680087637102325758553849723275444224) ∧ (Valid f 3533748050478543308771938111862866810014659133654292913409162024398618624 ∧ Valid f 53920921774649605343110421631268756752586186126433711246344825339904))) ∧ ((Valid f 3533694130585209007492348777877294261150373105648519268809496540190081024 ∧ (Valid f 3533694130434156831332003691931748334073242574728360750848617290659790848 ∧ Valid f 877388172165408690490512792815336027260194271150701611086512128)) ∧ ((Valid f 3533748050324277256523075045410838449149907523812161426006013912209686528 ∧ Valid f 53920767508597356480043969602907892000976343994946308098232636407808) ∧ (Valid f 3533694130430942955243485711425265900285621495806387781406348428001148928 ∧ Valid f 3533748050272855239106787356638097152592051566814522366750261264492003328))))
def RootsLRRRRR (f : Nat → Bool) : Prop := (((Valid f 1766874025677965740468673401154389056216466957315707874007283456236584960 ∧ (Valid f 26960899581410885375900433771285587513683581624634158325616449945600 ∧ Valid f 1766847065731298589828878734161602781784323943312821051707450714132316160)) ∧ ((Valid f 1766874025676358802424414410901147839322656417854721389286149024907264000 ∧ Valid f 1766874025652254731760529556768018407937538978816888344379407132377743360) ∧ (Valid f 1766874025575121705636098023542004227505163173895822600677833076283277312 ∧ Valid f 2678979616266018251148886016))) ∧ ((Valid f 2640293990038350117558812672 ∧ (Valid f 911609524755948147353852927136772179760435669561003244295129399296 ∧ Valid f 14134777377180453558335934010837261421556834775993073525701538278314868736)) ∧ ((Valid f 858953378921669554005072319256525208586120407606909875560021753856 ∧ Valid f 14134777416672562934044879022556521802933246895578734300907454998681485312) ∧ (Valid f 898445488297378499016791579637901620705706068382115792280388370432 ∧ Valid f 7067388295314662687806664477193254403523462020354472158937553101001850880)))) ∧ (((Valid f 13164036458569648337239753460458804039900572551296307040379469824 ∧ (Valid f 48357623080395525695995904 ∧ Valid f 166153500130770720279144512280854528)) ∧ ((Valid f 657656236166168629747908608 ∧ Valid f 166153500130770129983334153577299968) ∧ (Valid f 166153499511800700636454374833389568 ∧ Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935202269414550879210838163456))) ∧ ((Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935197433711272420694140387328 ∧ (Valid f 227079829777581966191170189938175912332942864732808243991212457984 ∧ Valid f 227079628910326433818099371039267349628146692442158768710299418624)) ∧ ((Valid f 56539106089363544987133112819107527077314532395172480591601419923954335744 ∧ Valid f 16455246440467592796047758417188027635681816916434769050781876224) ∧ (Valid f 56539106089363344119877580446036708178405969690376308300951944643041296384 ∧ Valid f 56539109666690251736179516090226087211732987582314937203629819994725941248))))
def RootsLRRRR (f : Nat → Bool) : Prop := RootsLRRRRL f ∧ RootsLRRRRR f
def RootsLRRR (f : Nat → Bool) : Prop := RootsLRRRL f ∧ RootsLRRRR f
def RootsLRR (f : Nat → Bool) : Prop := RootsLRRL f ∧ RootsLRRR f
def RootsLR (f : Nat → Bool) : Prop := RootsLRL f ∧ RootsLRR f
def RootsL (f : Nat → Bool) : Prop := RootsLL f ∧ RootsLR f
def RootsRLLLLL (f : Nat → Bool) : Prop := (((Valid f 3593781953189513996067166318551606482822824273528463169121553481728 ∧ (Valid f 56539106296697119209605074130633644079540696022997199661432482705879072768 ∧ Valid f 223788820662939554107573875419414191263506535986265831832706613248)) ∧ (Valid f 56539106296696918342349541757562825180632133318201027370783007424966033408 ∧ (Valid f 56539109456065869266320675068174474589653665589850061677905820335208398848 ∧ Valid f 3383157570719655155045114705929527160830359398002739169462035939328))) ∧ ((Valid f 56539109456065668399065142695103655690745102885053889387256345054295359488 ∧ (Valid f 56539106086072535872490700735511212558552811325736151845059007765448491008 ∧ Valid f 28269554841572749088323554442780110891284017638733805567669920738658222080)) ∧ ((Valid f 1805118599814990794431250226561220765258988473730086595302071992320 ∧ Valid f 28269554841572648654695788256244701441829736286335719422345183098201702400) ∧ (Valid f 28269553156576082391408567276448479875733590506676850651246514453778268160 ∧ Valid f 28269554736260457419766367745218895130790075290103281659483183268442931200)))) ∧ (((Valid f 52656145834278593348959013841835216159602290205185228161517879296 ∧ (Valid f 664613998666172822188507636774731776 ∧ Valid f 773714885736604106642948096)) ∧ ((Valid f 664613998666170461005266201960513536 ∧ Valid f 664613998047202802545817499333558272) ∧ (Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866114338312485369674727424 ∧ Valid f 266572541755057508324242778555336952388504471334136829258892312576))) ∧ ((Valid f 13743254866215734993573440383700037588197111210873155910084000219136 ∧ (Valid f 226156438034887256933374944173396182744909356415889176411224612453037899776 ∧ Valid f 13743254062746712864081157108104403337377926521710558008960348061696)) ∧ ((Valid f 226156424554914726827077176335026410216140190178618226242435263297650425856 ∧ Valid f 263281532640415096242787335575634171140655571541768659804960587776) ∧ (Valid f 226156424554913923358055046842743134620505939359433537079837362173998268416 ∧ Valid f 226156424347581152604605215023500293213914026550793507172604200515725688832))))
def RootsRLLLLR (f : Nat → Bool) : Prop := (((Valid f 55947958417943134931261218573408007512830852471937597023035850752 ∧ (Valid f 226156437824263477065282700272697898358614662359400246711623281340833595392 ∧ Valid f 13532630282878620620180458823718108643321437592010956677848143757312)) ∧ (Valid f 226156437824262673596260570780414622762980411540215557549025380217181437952 ∧ (Valid f 226156424344290143489962802942044850234211245302944607380236031061793964032 ∧ Valid f 113078219045417607675659039550901452966452722083301728472131609601654128640))) ∧ ((Valid f 6899601010582327999504781915646199712564320401121798307855309209600 ∧ (Valid f 113078219045417205941147974804759815168635596673709383890832659039828049920 ∧ Valid f 113078212305430940887999090885574928904251013555073908806437984462134312960)) ∧ ((Valid f 113078219043772103118337833510173731476601331459377278575947524874688266240 ∧ Valid f 113078218940105316007101852854410672975488249645464919041031993483725897728) ∧ (Valid f 210624583337114373395836055367340864638409160820740912646071517184 ∧ Valid f 159268723179309705992490450944)))) ∧ (((Valid f 2658455992382229896588644925963239424 ∧ (Valid f 812398150781030805436104704 ∧ Valid f 2658456150799869298889651979460542464)) ∧ ((Valid f 159230037553082037858933407744 ∧ Valid f 2658455992343544270360976792406196224) ∧ (Valid f 2658456150683812420206647578688749568 ∧ Valid f 159113980674399033458161614848))) ∧ ((Valid f 2658455992227487391677972391634403328 ∧ (Valid f 2658456150645136238711945184388579328 ∧ Valid f 159075304492904331063861444608)) ∧ ((Valid f 2658456150645126793978979445131706368 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958303888566419897470980980736) ∧ (Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166879075730774522042747082244096 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958284550475672546273830895616))))
def RootsRLLLL (f : Nat → Bool) : Prop := RootsRLLLLL f ∧ RootsRLLLLR f
def RootsRLLLRL (f : Nat → Bool) : Prop := (((Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958226522036331044073444999168 ∧ (Valid f 276447979506051133062585906593819567162304669832428982628236918784 ∧ Valid f 904625697442977542376610935462409102773306640037416531984703792104387641344)) ∧ (Valid f 276444765629962615093452804211282563885565913182037378133628289024 ∧ (Valid f 54183174063472672556090243224790085107119992871338113701434059915264 ∧ Valid f 263283943047481484736764134675008442170909070662956304812510019584))) ∧ ((Valid f 904625697429813505918041287136587330854495515046020932815231114288660742144 ∧ (Valid f 54143685167973052129047657066791245698277145967213299389208301928448 ∧ Valid f 54143681954096963611078523964408708695000407210562907784713693298688)) ∧ ((Valid f 223791833671772539725044874293632030051323409887750388092143403008 ∧ Valid f 904625697390321396542332342124868070473119102926435272040025197568294125568) ∧ (Valid f 904625697377160573959851211768179400936844981211778429520944124247175856128 ∧ Valid f 452312875786749336945546708086413208052046767137350306136467271202950348800)))) ∧ (((Valid f 27203482948572222547901935058771034729061424996735134064217570672640 ∧ (Valid f 452312875786747730007502449101846656860778265498980927811271468955646033920 ∧ Valid f 452312848826802669794906913425107111803239933024439027473692770644871086080)) ∧ ((Valid f 452312875780167318716261883923502322092641204641652506551730932295086899200 ∧ Valid f 452312875760421264028407411417642691901952998581859676164127973934903590912) ∧ (Valid f 1237940039285380274899124224 ∧ Valid f 421249166674228746791672110734681729275580381602196445017243910144))) ∧ ((Valid f 42099632742259846379967873024 ∧ (Valid f 42089999114634792303731933184 ∧ Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540679703324797553667104309248)) ∧ ((Valid f 17692465000317607365250228650856632629574376027292250690724244226048 ∧ Valid f 4215782675856929880001031045711931993765769287753231609899136319488) ∧ (Valid f 4212491666742287467962393033513408008949668967044348294536686993408 ∧ Valid f 14325762676038419803001161703344293496379698446205946290312990162944))))
def RootsRLLLRR (f : Nat → Bool) : Prop := (((Valid f 14322484522428131462839056100675917524670553152098629392928975355904 ∧ (Valid f 845802197967453977589858495531216888861946412559610312103867449344 ∧ Valid f 3618502789511920449449693187189151280249165180362393861168709550008470339584)) ∧ (Valid f 845789342463099905713326086001068875754991385958043894125432930304 ∧ (Valid f 1809251403602199152635827312203628096484563627715727608553647173719822434304 ∧ Valid f 3369993333393829974333376885877453834214546573131854602337144274944))) ∧ ((Valid f 12418237134808922711228678144 ∧ (Valid f 42535295877535393952003296811552866304 ∧ Valid f 12418086019081470883118710784)) ∧ ((Valid f 58145549037502136705587991034846537444069954548028178051286448472064 ∧ Valid f 58132436423060983344939568624173033557233373371598910461750389243904) ∧ (Valid f 14474011212796909428989940183336739763044826723235163166035307413368800804864 ∧ Valid f 58132385001043567057433438986052441504805553265192644789836651167744)))) ∧ (((Valid f 4225707125218273403942778203594231013998946413442834138449957617664 ∧ (Valid f 14474011158890180131147230242339949342466024180000736207879231090068369178624 ∧ Valid f 4225655703200857116436648565473638961571126307036568466536219541504)) ∧ ((Valid f 14474011158877067516706076881691526931792520293164155031449963500532309950464 ∧ Valid f 4212543088759703755788226154800135074734545130607300877000160313344) ∧ (Valid f 14474011158877016094688660594185397293671928240736334925043697828618571874304 ∧ Valid f 200546890827141411848245477376))) ∧ ((Valid f 170141183661015518095918908249542230016 ∧ (Valid f 42245308303523409195519967232 ∧ Valid f 170141183502713935572300905596816719872)) ∧ ((Valid f 68295021147059335573599840952860275358803469367256098648420668932096 ∧ Valid f 57896044686900462713010549484594835865653432475464303839284616096750078263296) ∧ (Valid f 68242365001225056980981632757683891601745864235913965602621479714816 ∧ Valid f 14375333500827721135021080149968833680342303364158157883696367009792))))
def RootsRLLLR (f : Nat → Bool) : Prop := RootsRLLLRL f ∧ RootsRLLLRR f
def RootsRLLL (f : Nat → Bool) : Prop := RootsRLLLL f ∧ RootsRLLLR f
def RootsRLLRLL (f : Nat → Bool) : Prop := (((Valid f 57896044633033225524543548488609764705456006344349462541903745690170013253632 ∧ (Valid f 14375127812758055984996561597486465470631022938533095196041414705152 ∧ Valid f 57896044632980775066778935046016075062761990797003137836186675332025776340992)) ∧ (Valid f 14322677354993442542402871954792449923284698232816024837897177792512 ∧ (Valid f 57896044632980569378709269895991556510279622587291857410561612644370824036352 ∧ Valid f 53919893334301279589334030174039261347432745170109673637394308399104))) ∧ ((Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043695354361644673692604563456 ∧ (Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043387078277642943253054488576 ∧ Valid f 67611314003492374463084451257507696223983142615085346215199321882624)) ∧ ((Valid f 57501334003310884540084320599875334721369213456632631534785468039168 ∧ Valid f 231584178528763731517059024583126759420537850218445698482730227990473776037888) ∧ (Valid f 54131340669917054568673946988659686723571940069247626013959381843968 ∧ Valid f 115792089299766795759164727022063837011982190368371601295949615376685376471040)))) ∧ (((Valid f 115792089299766384383025396722014799907017453948949040444699490001375471861760 ∧ (Valid f 115792089299661483467496169836827420621629422854256391033265349285086998036480 ∧ Valid f 115792089298081799092467812036358650206374366369472964602257112616272333373440)) ∧ ((Valid f 316912650057057350374175801344 ∧ Valid f 107839786668602559178668060348078522694548577690162289924414440996864) ∧ (Valid f 13310331302396408715715383656448 ∧ Valid f 165428403329783936895319768301568))) ∧ ((Valid f 41541543994779191601747712391774208 ∧ (Valid f 3169126500718147456331434426368 ∧ Valid f 3169126500570573503776117751808)) ∧ ((Valid f 173034306931153313304299987533824 ∧ Valid f 41549149898380560978156692611006464) ∧ (Valid f 10775030102087523865311653658624 ∧ Valid f 10775030101939949912756336984064))))
def RootsRLLRLR (f : Nat → Bool) : Prop := (((Valid f 41701267970407948506336296995651584 ∧ (Valid f 162893102129475052044916038303744 ∧ Valid f 162893102129327478092360721629184)) ∧ (Valid f 41539008693578882716897308661776384 ∧ (Valid f 41539008693578735142944753345101824 ∧ Valid f 36695977855841144185773134324833391052745039826692497979801421430190766038273046079975543094264329192603648))) ∧ ((Valid f 4529271040081307485504058534619297953171040262986816176825406521868288 ∧ (Valid f 56292368641010535891264727501696988846554357554264715340544338200363008 ∧ Valid f 14135854916093760662258166686546828911846816660781853287872093754750926848)) ∧ ((Valid f 1078397866736242405669774049591471542331147108230441742799856686071808 ∧ Valid f 1078397866686025591798372616579432450291115255563353163401391870312448) ∧ (Valid f 58880523521056997311552760950050873391223523418828610298730284784287744 ∧ Valid f 14138443070973807123678454719995182796391485826646417182830279701334851584)))) ∧ (((Valid f 3666552746782703825957807497945356087000312972794336700985803269996544 ∧ (Valid f 3666552746732487012086406064933316994960281120127248121587338454237184 ∧ Valid f 14190206168574736352084215388962260487284869143937695081993998633013346304)) ∧ ((Valid f 55429650347711932231718476465023046980383630264072235864704734948491264 ∧ Valid f 55429650347661715417847075032011007888343598411405147285306270132731904) ∧ (Valid f 14134992197800462058598620435510154969980645933491660808396254151499055104 ∧ Valid f 14134992197800411841784749034077142930888605901638993719816855686683295744))) ∧ ((Valid f 7097367719807433938191807116478044559388385737505336223639268499635830784 ∧ (Valid f 862718293348820473429344482784628181558923922721754778198308934385664 ∧ Valid f 692771053024727367917948301737984)) ∧ ((Valid f 166197233418822358027327518795628544 ∧ Valid f 43733945708464210161994966237184) ∧ (Valid f 43733945707873914351773699538944 ∧ Valid f 166805705706931908140045936334209024))))
def RootsRLLRL (f : Nat → Bool) : Prop := RootsRLLRLL f ∧ RootsRLLRLR f
def RootsRLLRRL (f : Nat → Bool) : Prop := (((Valid f 652206233818014322880412504817664 ∧ (Valid f 652206233817424027070191238119424 ∧ Valid f 166156668599615644982289982998708224)) ∧ (Valid f 166156668599615054686479761732009984 ∧ (Valid f 3169126501160869314237902618624 ∧ Valid f 235737773657565194364568379920899650610283190830694765774769968019144704))) ∧ ((Valid f 56553987963468565699832176216101427342611332403741049055900967634221400064 ∧ (Valid f 14881890560468020422188566112477581393390349046557671383792041961979904 ∧ Valid f 14881890560267153166702960380429425025230221635889317066198182698942464)) ∧ ((Valid f 56761040353872282613455218891969738106184865672906160652555843360935378944 ∧ Valid f 221934280964184934045231241980788344966923618211669268038667768675958784) ∧ (Valid f 221934280963984066789745636248740188598763490801000913721073909412921344 ∧ Valid f 56540184470775185439512839078161316036967972831122023558164865434878214144)))) ∧ (((Valid f 56540184470774984572257353472429267880599812703711355203847271575615176704 ∧ (Valid f 1078397866886892847365822440318119381870649016863819330095983355756544 ∧ Valid f 28387745442643038111820369776946608981190430172778302297918283367487373312)) ∧ ((Valid f 3450873173395281893717377931138512726235695690887019112793235737542656 ∧ Valid f 2647488278576657105025864644427776) ∧ (Valid f 664665337741767179742664146619990016 ∧ Valid f 51339849311604474002051302424576))) ∧ ((Valid f 51339849309243290761166235631616 ∧ (Valid f 667220921351827290216081500282028032 ∧ Valid f 2606923459371714947419404964462592)) ∧ ((Valid f 2606923459369353764178519897669632 ∧ Valid f 664624772922562237585057686940024832) ∧ (Valid f 664624772922559876401816801873231872 ∧ Valid f 10775030104301133154706555666432))))
def RootsRLLRRR (f : Nat → Bool) : Prop := (((Valid f 900893577829505779378592976147847978590258818023615770028558240087801856 ∧ (Valid f 226173894337073507801249024320869958746594455669665032930533348904896823296 ∧ Valid f 17470045441117083609073720914159701722687450887067392464646535859142656)) ∧ (Valid f 17470045440313614587131297985967076250046941244393975194271098806992896 ∧ (Valid f 227043514376769118838465803559516863953603295400158501636483826957095534592 ∧ Valid f 887090085136728120825852959561064908731527181380536098415124588057853952))) ∧ ((Valid f 887090085135924651803910536632872283258886671737862681144749151005704192 ∧ (Valid f 226160090844380730142696284304283175676735724033021953258919915252866875392 ∧ Valid f 226160090844379926673674341881354983051263083523379279841649539815814725632)) ∧ ((Valid f 3666552747535956034391281399184006391315304601314303580837446777044992 ∧ Valid f 13803492693581127574869511724554050904942782763548076451172942950170624) ∧ (Valid f 2668891291310910530240734981347344384 ∧ Valid f 10435299741078784433123059809910784)))) ∧ (((Valid f 2658506697593840874983676187712159744 ∧ (Valid f 43100120417204532618826222665728 ∧ Valid f 2668881150106118149138488747012128768)) ∧ ((Valid f 2668881150106108704405525206744956928 ∧ Valid f 10425158536286403330876825474695168) ∧ (Valid f 2658496556389048493881429953376944128 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449075639179362865771444507305312256))) ∧ ((Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449075639179358143404962737171726336 ∧ (Valid f 2348542582773833227889480596789337027375682548908319870707290971532209025119847643394446992867638546536595456 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026443883342320828038142915110487719936)) ∧ ((Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449074371528762637542044110113734656 ∧ Valid f 2348542582773833227889480596789337027375682548908319870707290971532209026449070568576961952853839620004118528) ∧ (Valid f 3550948495423745068635930179979843017580215852816014619537182550606741504 ∧ Valid f 904642951532399753156117655558868286089597003259381683261556345209842827264))))
def RootsRLLRR (f : Nat → Bool) : Prop := RootsRLLRRL f ∧ RootsRLLRRR f
def RootsRLLR (f : Nat → Bool) : Prop := RootsRLLRL f ∧ RootsRLLRR f
def RootsRLL (f : Nat → Bool) : Prop := RootsRLLL f ∧ RootsRLLR f
def RootsRLRLLL (f : Nat → Bool) : Prop := (((Valid f 17254365870190285557853159045089910109930384269821109281535733692104704 ∧ (Valid f 908174057507076475353863214238067455814413181600634006545935307828382138368 ∧ Valid f 3548360340546912483303411838244259634926108725522144393660498352231415808)) ∧ (Valid f 3548360340543698607215642146531489133035546686951450724578996604022816768 ∧ (Valid f 904640363377522920570785137217132702706942896132087813035679661011467501568 ∧ Valid f 904640363377519706694697367525419932205052334093517119366598159263258902528))) ∧ ((Valid f 14666210990143824137565125596736025565261218405257214323349787108179968 ∧ (Valid f 908173194788786340409478302874135755110416307537217529653603478098524766208 ∧ Valid f 908173194788783126533390533182422984608525745498646835984521976350316167168)) ∧ ((Valid f 3547497622253563662830730782599788429038672623534973832247166874165444608 ∧ Valid f 904639500659229571750312456161488231501055460030100642474266329533401530368) ∧ (Valid f 454095655936473332819710159554137116151114495849134738459155389862306119680 ∧ Valid f 454095655936471725881666274708280730900169214829849391624614638988201820160)))) ∧ (((Valid f 1782807353206944446386373508369132810425678392293460548477234250126458880 ∧ (Valid f 452328808871694948490127236197813354346434072095576294869486815579744501760 ∧ Valid f 454095224577326658409473819026314880548170777798141153178448724123273134080)) ∧ ((Valid f 454093930499886635178763675009590703605898443215208871230969631149981171712 ∧ Valid f 55213970774324510299478046898216203619771131054192305804691771800682496) ∧ (Valid f 3408078638713594745923886567653376 ∧ Valid f 811930209446180931667434496065536))) ∧ ((Valid f 10636583007810723724522814056769257472 ∧ (Valid f 2759041531396741292366370619523072 ∧ Valid f 10633986859381456310708557604697669632)) ∧ ((Valid f 162893102167106409964079616622592 ∧ Valid f 1159709065834151921407396320983236433057175404480005265847152898480275456) ∧ (Valid f 3618779074199576066743209029092108897589830454257309822019835850045119266816 ∧ Valid f 276285533457815260969819492816112871882162756862373410736612140516376576))))
def RootsRLRLLR (f : Nat → Bool) : Prop := (((Valid f 276285533444959756618740725965030864319914602579598734410605147681980416 ∧ (Valid f 3619441641848867960866802765654887492033265760718638179129131452370603999232 ∧ Valid f 938853182736853880212477288743625307755221063907955843706207473166712832)) ∧ (Valid f 3618558218316478768702014110059869286464528499916737772597694904619805704192 ∧ (Valid f 1809858748011589550858769431815407733140116813213863597419166311101602201600 ∧ Valid f 220855883097298041197912187592864814479084524216769223218767087202729984))) ∧ ((Valid f 42546491755218523654995844811680907264 ∧ (Valid f 11195890101366837801470711356719104 ∧ Valid f 11195890101215722074054067081969664)) ∧ ((Valid f 42536107161501605115466235647669305344 ∧ Valid f 42536107161501453999738819003394555904) ∧ (Valid f 811296384297182544444903070367744 ∧ Valid f 42546329495941845557359905062317457408)))) ∧ (((Valid f 42546329495941694441632488418042707968 ∧ (Valid f 11033630824537624438114317718519808 ∧ Valid f 42535944902224775902102879254031106048)) ∧ ((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107306759232780014474132221398614016 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107306759232704456610423899261239296) ∧ (Valid f 37576681324381331646231689548629392438010920782533117931316655544515344401839658826674126048013236849099145216 ∧ Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423102114462374245186845619317255438336))) ∧ ((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107225629594365407792454024579514368 ∧ (Valid f 14477820918647952819157037111321965399708501095357708558310647714360678416384 ∧ Valid f 3809763983479813228080272924794260836707929355918763874250762742266855424)) ∧ ((Valid f 3809763983428391210675957857389932806458936738787665168946734770929270784 ∧ Valid f 14474287224518447472515286804009296905463801044767238030890205551328822820864) ∧ (Valid f 14474287224518396050497882488941892577433552052150106932184901523357485236224 ∧ Valid f 276069853923044568925650544721438561758886148317137748504571739073675264))))
def RootsRLRLL (f : Nat → Bool) : Prop := RootsRLRLLL f ∧ RootsRLRLLR f
def RootsRLRLRL (f : Nat → Bool) : Prop := (((Valid f 14477765704677229916664153920963884526291836403689211905714007463537617666048 ∧ (Valid f 14477765704677178494646749605896480198261587411072080807008703435566280081408 ∧ Valid f 3754550012705488717792767499309059389794245070291012572306483947868520448)) ∧ (Valid f 14474232010547673148004999298583811704016887360481610279588261272534424485888 ∧ (Valid f 7239021318624697444018062370271429195969058002218360121237266679911048806400 ∧ Valid f 7239021318624671733009360212737727031953933505909794571884614665925380014080))) ∧ ((Valid f 2015741292435230044881793539141462518036922908899674666416190116174233600 ∧ (Valid f 7239020887265550769607831641909894311033320186317124166483355492952980848640 ∧ Valid f 7237254471559919059688485059081392784831583480614559308174393584409452216320)) ∧ ((Valid f 7238993711639310281762918617558686595245601160075546245586294540513849638912 ∧ Valid f 883423532389192164791648750371459257916338096867076892875068348810919936) ∧ (Valid f 170154326461892398014122021534717444096 ∧ Valid f 13143001423770745344525133420691456)))) ∧ (((Valid f 13143001423166282434858556321693696 ∧ (Valid f 170154164202616173263668437271294509056 ∧ Valid f 170154164202615568800758770694195511296)) ∧ ((Valid f 12980742146941531981274292898758656 ∧ Valid f 170143941868175932821774767856646356992) ∧ (Valid f 170143941868175328358865101279547359232 ∧ Valid f 2758407706701090087604878250606592))) ∧ ((Valid f 170143779608899103608411517016124424192 ∧ (Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413406757440271754965850029591363584 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413406757439969523511016741041864704)) ∧ ((Valid f 150306725297525326584926758194517569752043683130132471725266622178061377607342815027205655889122268540393488384 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413401686837870842048314411522719744) ∧ (Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692413325627801857148284224609330397184 ∧ Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692408214460581736927337389902006321152))))
def RootsRLRLRR (f : Nat → Bool) : Prop := (((Valid f 57900516950290817997119750226142709439128180651434248430216537319653586763776 ∧ (Valid f 4472331632925973403922872554024883641007987427089252470949513179940519936 ∧ Valid f 4472331632720285334305612284407571520012016958564857649733401294590181376)) ∧ (Valid f 57900461736320249360679115898851080594072380711375593909107300216942714945536 ∧ (Valid f 57900461736320043672609498638581463281951384740907069514286084105057364606976 ∧ Valid f 4417117662151648893671284992778726464212076899910336540496298583718363136))) ∧ ((Valid f 57896983256161466916530248781896492973244345352453620034283498304733920100352 ∧ (Valid f 57896983256161261228460631521626875661123349381985095639462282192848569761792 ∧ Valid f 938637503369204744804168038191105636176717977936461716694386374923517952)) ∧ ((Valid f 57896928042190692592019997194335246816067549441926441118353045090137697943552 ∧ Valid f 28950701912348293136318050371513140704023320143875147583436039950749631774720) ∧ (Valid f 28950701912348190292283241741378332047962822158640885386025431894806956605440 ∧ Valid f 2679603019244280425328064583989770219235826637305797152637991570133483520)))) ∧ (((Valid f 28950700186911706438677127458067001164280368880270203764420395202917359943680 ∧ (Valid f 28950674305362905974062924577732517625434922188611558125470813343451520696320 ∧ Valid f 28948935065283514751988491019255223815020904509150571188058912387347123273728)) ∧ ((Valid f 3533694129556768659166595001485837031665352387468307571500273395243679744 ∧ Valid f 13670344072861225865740447366774784) ∧ (Valid f 13629779256071774164121811213615104 ∧ Valid f 680577755148842471299161388998862045184))) ∧ ((Valid f 13021306967962224051403393675034624 ∧ (Valid f 680575808037520520738800690062738587648 ∧ Valid f 11074195646011663690704457551577088)) ∧ ((Valid f 601226901190101306339707032778070279008174732520529886901066488712245510769634135634131977764586268284856303616 ∧ Valid f 4651777037736839992731025451174715154952047447242840538179541326840725504) ∧ (Valid f 4637973545866011143816758960527645695325820481789867697886006210067431424 ∧ Valid f 4637973545043258865347717882058397211341938607692288413021558668666077184))))
def RootsRLRLR (f : Nat → Bool) : Prop := RootsRLRLRL f ∧ RootsRLRLRR f
def RootsRLRL (f : Nat → Bool) : Prop := RootsRLRLL f ∧ RootsRLRLR f
def RootsRLRRLL (f : Nat → Bool) : Prop := (((Valid f 231588609395787030389093503130639397556880442943241261467083582356377938427904 ∧ (Valid f 4430921155462294230193716284659334931752287212624756101231130483353452544 ∧ Valid f 4430921154639541951724675206190086447768405338527176816366682941952098304)) ∧ (Valid f 231588595592295159560244588864148750487420816716275808494243288821261165133824 ∧ (Valid f 231587946828137738494969909394076618962437007636779933109974286754052453695488 ∧ Valid f 3768353506170400106599979721880740488316980751296398991935528157868720128))) ∧ ((Valid f 3768353505347647828130938643411492004333098877198819707071080616467365888 ∧ (Valid f 3754550013476818979216672152764422544706871911745846866777545499694071808 ∧ Valid f 231587725972255463949207372084910103582213807876545315025537338343208966422528)) ∧ ((Valid f 115796181972899842227897029599885542247416935569950257973008771555972979097600 ∧ Valid f 4092735584058180465374892708173136442590241935939617517595943025686609920) ∧ (Valid f 115796175071153906813472572466640218712687122456467531486588624788414592450560 ∧ Valid f 115796071544958704955015760945302284557305335689832948930790297350551235461120)))) ∧ (((Valid f 115795740261134059007953964077020895260083618036602284752235649549388493094912 ∧ (Valid f 14134776518227074636666380005943348126661409549873230286001093580974718976 ∧ Valid f 872306506059151155707824131660578816)) ∧ ((Valid f 207692508166693219258172401334091776 ∧ Valid f 706153006586036671597100048939220992) ∧ (Valid f 296830522562341904575112337460931006816062683772259365289009690646042116096 ∧ Valid f 3689176886936839817375043538887334557204831765773447764882493597127872086016))) ∧ ((Valid f 70674098273999719503092669450147375155259445982145610380711256607284002816 ∧ (Valid f 70674098270708710389216505136270381219323918485755293241253466441678585856 ∧ Valid f 3858794205155564713015040098958654734724270219873507184862167792451963584512)) ∧ ((Valid f 240291416489433606029213065207590558738762372585814713220927661765770084352 ∧ Valid f 3632637780863931518829144266633994109127531454587003112814411568247600054272) ∧ (Valid f 14134992201091420957193397196806927077959134795700958312629227727011971072 ∧ Valid f 56539106072908298546665520023773392506645638199492921144004374323898875904))))
def RootsRLRRLR (f : Nat → Bool) : Prop := (((Valid f 45401443731028532783870659902700519424 ∧ (Valid f 2866147865949910477176502107320090624 ∧ Valid f 2866147865911224850957841172984233984)) ∧ (Valid f 42742987739497386664290713915730427904 ∧ (Valid f 45359905356198939789070084065657356288 ∧ Valid f 45359905356160254162851423131321499648))) ∧ ((Valid f 2824609491081631856157265335941070848 ∧ (Valid f 42701449364629108043271477144351408128 ∧ Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892219984310231864059347661074921947136)) ∧ ((Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892219984310212521246238330607754018816 ∧ Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166870952336377673210092891251710063804416) ∧ (Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166890890756314446948186448357614268973056 ∧ Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166892199215122797724748838042689232437248)))) ∧ (((Valid f 15449310734422192577876353346496079502395519194280412169815324624102667321344 ∧ (Valid f 975299579770832186388549868747330774197229915115203551808195262020314988544 ∧ Valid f 975299579757668149933045211491822798453487805129642283250364101357893320704)) ∧ ((Valid f 14544685037255659801132770017197437000008564133134395881624299727285213200384 ∧ Valid f 70673882604299409644966539448688271810274853969187263617170365202860867584) ∧ (Valid f 15435175957917129539698256614827375907729358127145269105075420413399115235328 ∧ Valid f 15435175957903965503242751957571867931985616017159707836517589252736693567488))) ∧ ((Valid f 961165665970898460572356918085870210698791600328820121441541807725502005248 ∧ (Valid f 961164803252605111754948479823119203787326737994499218510459890654341234688 ∧ Valid f 14530550260750596762954673285528733405342403065999252816884395516581661114368)) ∧ ((Valid f 56539968804365683828773588787227708311836539182803833250516910908047884288 ∧ Valid f 7752925351613279130851030972100787716495319519704457692349302028383174000640) ∧ (Valid f 7752925351606697112623278643473033728623448464711677058070386448051963166720 ∧ Valid f 7752924920254132456442326752969412213039587088537297240883761069847593615360))))
def RootsRLRRL (f : Nat → Bool) : Prop := RootsRLRRLL f ∧ RootsRLRRLR f
def RootsRLRRRL (f : Nat → Bool) : Prop := (((Valid f 515919774281016916879376904598659364524303825129072749066821767010787000320 ∧ (Valid f 7300612503030012742479239307451466465301841989131449548253789579974446940160 ∧ Valid f 7745857963354165593534230277638681931290367931144105525700434342700187123712)) ∧ (Valid f 226156424291633194186662080095093570026582552797971684576017497295595503616 ∧ (Valid f 173505791824799800034975065337218727936 ∧ Valid f 3364608364485310808198434155697012736))) ∧ ((Valid f 3364608364330568303323790418353586176 ∧ (Valid f 173464253450086263918857493900947357696 ∧ Valid f 173464253449931521413982850163603931136)) ∧ ((Valid f 3323069989617032187206218982082215936 ∧ Valid f 170847335833384710794078123751020429312) ∧ (Valid f 170847335833229968289203480013677002752 ∧ Valid f 706152372915479062426848832155287552)))) ∧ (((Valid f 170805797458516432173085908577405632512 ∧ (Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667564829945691270290687136857162896113664 ∧ Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667564829945691192919434699535294224400384)) ∧ ((Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667479759353961035674821311219703463542784 ∧ Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667564809176503836151376640749576088715264) ∧ (Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667563500717695485374814251064501125251072 ∧ Valid f 1144916898029049191404255373830370212098044781334848632563075374064773103616))) ∧ ((Valid f 1144916897976393045582236744808338309123076341392603558331750731415086432256 ∧ (Valid f 59026830190989437078000696622197352915277308252375164238119897554045953376256 ∧ Valid f 59026826740168919828553081498168380790606417242980125700626894528410996965376)) ∧ ((Valid f 59026826740116263682731062869146348887631448803037880626395569885761310294016 ∧ Valid f 1130782121510822116779848958151353974838291686377046154367052437431900962816) ∧ (Valid f 58136335819520614126443099557793949858629365358954813745733605002959516598272 ∧ Valid f 58136335819467957980621080928771917955654396919012568671502280360309829926912))))
def RootsRLRRRR (f : Nat → Bool) : Prop := (((Valid f 240291200862516414669867017776923042861239802351734199473762911980420595712 ∧ (Valid f 58122201043002387051818693142114933621369612263997011267537582066326644457472 ∧ Valid f 226159875217462735315094355148910833247346156731215333002067643632191537152)) ∧ (Valid f 29633560695925976746329151837823674423635840639254847982062355276524452577280 ∧ (Valid f 29633560695899648673418142523312658472148356419283725444946692955199609241600 ∧ Valid f 29633558970489390048694334961298172409812910914586206176200191442382131036160))) ∧ ((Valid f 685538386596927890442535567815161015751777860953308208932434231034904576000 ∧ (Valid f 29626493307666863209016948629984166305005964091775946742964343808208016506880 ∧ Valid f 29181247847342710357961957659796950839017438149763290765517699045482276323328)) ∧ ((Valid f 904625697166532776746648320380374280106330211191886738304069989182382014464 ∧ Valid f 3489264053754611469713341427738476544) ∧ (Valid f 3489223489554374186015183670685466624 ∧ Valid f 3323110554900467005243055682652995584)))) ∧ (((Valid f 2824650056481123552904128035047866368 ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335157498478124573559785822319804416 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254252101031151170983173721828303568896)) ∧ ((Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254002870781941499257004258004501004288 ∧ Valid f 232771499702163465116621945937875056949176038509981544018772887383094899769344) ∧ (Valid f 1187335031023767850607550790010965796686974080918360280630829692317088088064 ∧ Valid f 1187321227741698852817090293895077298003410043338206130658817589777262444544))) ∧ ((Valid f 232714974399583250399202855287363008110720463927499468552886106309701983535104 ∧ (Valid f 232714960596301181401412394791247119612036899889919314402914094207162157891584 ∧ Valid f 1130795925161484135397999643383028459547835460856130664772036516384346210304)) ∧ ((Valid f 1130795924950859552109925127294900847647961701087150367846737945785599524864 ∧ Valid f 1130782121668790554319464631179012348964397663506996217874725843245773881344) ∧ (Valid f 232545357081364525503562858727291687933201025473399409132906432114377892036608 ∧ Valid f 232545343278082456505772398231175799434517461435819254982934420011838066393088))))
def RootsRLRRR (f : Nat → Bool) : Prop := RootsRLRRRL f ∧ RootsRLRRRR f
def RootsRLRR (f : Nat → Bool) : Prop := RootsRLRRL f ∧ RootsRLRRR f
def RootsRLR (f : Nat → Bool) : Prop := RootsRLRL f ∧ RootsRLRR f
def RootsRL (f : Nat → Bool) : Prop := RootsRLL f ∧ RootsRLR f
def RootsRRLLLL (f : Nat → Bool) : Prop := (((Valid f 961178606942759239758003083311708282028397006756071244792362321060254711808 ∧ (Valid f 961178606732134656469928567223580670128523246987090947867063750461508026368 ∧ Valid f 961164803450065658679468071107692171444959209406936797895051647921682382848)) ∧ (Valid f 232488817975502241788353307580663750596061886853337179517047638938445150158848 ∧ (Valid f 904639500869850941260377420595643332989384626924861332008270574528766148608 ∧ Valid f 116838069601411345737272604492537432113399041136134307579990029867557521981440))) ∧ ((Valid f 116838062699770311238377374244479487864057259117344230505004023816287609159680 ∧ (Valid f 1045980364200462605370176670547442287812726902812638635932994970898703319040 ∧ Valid f 116809800048480203879667828919223463444829471826103192772060633279591151042560)) ∧ ((Valid f 116724991389370841431847830639187803356069752599053163062070796181929105293312 ∧ Valid f 53169282093149344208086434539022319616) ∧ (Valid f 53169119833872514995299503713315454976 ∧ Valid f 180775169688501268006851912325935398912)))) ∧ (((Valid f 75988558562831251580066916405534783750177790895377780914098432395227479146496 ∧ (Valid f 18106648720691380942918090281196773171669418433732503846034613240881255284736 ∧ Valid f 18092569158143928192791723379237728039746418171429276257462081691464704720896)) ∧ ((Valid f 18092513944173153868477583330421663597412666982032738469872838998910415405056 ∧ Valid f 61528682184684954226757209659454738616645662683347715360831207243848678899712) ∧ (Valid f 61514602622137501476630842757495693484722662421044487772258675694432128335872 ∧ Valid f 61514547408166727152316702708679629042388911231647949984669433001877839020032))) ∧ ((Valid f 3632637566026856515167876584341618463880538770002672916605613847531615158272 ∧ (Valid f 3618558003479403765041509682382573331957538507699445328033082298115064594432 ∧ Valid f 14474011154664524427946373126085988481701283379070187812865119826918112231424)) ∧ ((Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718963881189434078341021064004212994605056 ∧ Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718963798112684341783780160437776333930496) ∧ (Valid f 18149273905286661131520829839818851859394393024193467390194904100452951916544 ∧ Valid f 246114949591252920871676206575673170445519675334673327842877022616031925895168))))
def RootsRRLLLR (f : Nat → Bool) : Prop := (((Valid f 246058410488550005906523371029982773938890649684177951089034702777728513343488 ∧ (Valid f 14530771119990523357928066532630731624857159837596842816779426160343617896448 ∧ Valid f 14530771116620530025318874275220689834459179681293158065974649030763670929408)) ∧ (Valid f 132103621341035236221373221381174887582067779757649078938251435453594573209600 ∧ (Valid f 132075462215940330721120487577256797318221779233042623761106372354761472081920 ∧ Valid f 130294480374643719316900523696507935454267675464991999851319793303858511347712))) ∧ ((Valid f 57896044618658097711785492504343953926805133516280751251460479307672448925696 ∧ (Valid f 170808393606790957091176844531043663872 ∧ Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874818394614025132754255672244086666952704)) ∧ ((Valid f 289707262941114510945278916250565234662458793344849927134762586416648925741056 ∧ Valid f 289706379531062095086689444499148370746710694939720061536553811854100084555776) ∧ (Valid f 289481106530302851084667574067803648635942690742868420119393307063435275534336 ∧ Valid f 61741587255148251205123539514710916076333511034370066682080467901069951762432)))) ∧ (((Valid f 58123084479962093431712266130522926499428639350387371267117704641374471585792 ∧ (Valid f 58123084466482120101275497100882759337836718725172632263898596123054683717632 ∧ Valid f 175610905174219369883594776452062013045713183705037654994387802821542396559360)) ∧ ((Valid f 175610463469193161954300040576353581087839134502472722195283415540267975966720 ∧ Valid f 175497826968813539953289105360681220032455132404046901486703163144935571456000) ∧ (Valid f 173801653786626290996889139759968018257260747863046307286906421191694656471040 ∧ Valid f 59818815943643161126811451392040858964198106707806377060565361933905169481728))) ∧ ((Valid f 231584178474632390847141970017375815707220534065123005005841917230689795702784 ∧ (Valid f 853364373293915990441137620847400321024 ∧ Valid f 850716301896063228350587067719498072064)) ∧ ((Valid f 725758485698564066642372143060487241728 ∧ Valid f 723110414300711304551821589932584992768) ∧ (Valid f 723100029865450559925093204127014453248 ∧ Valid f 683233574427163828364707378124174655488))))
def RootsRRLLL (f : Nat → Bool) : Prop := RootsRRLLLL f ∧ RootsRRLLLR f
def RootsRRLLRL (f : Nat → Bool) : Prop := (((Valid f 303954234247955012999428039118579119642505288593721813435780868909700034330624 ∧ (Valid f 290384848790457021348228314312873505440950212265717059837406933283772714450944 ∧ Valid f 289483756841339938661887908706055285644245877979169450181641348194392629837824)) ∧ (Valid f 289483756787420045340140832587494616997878195478310494168764914121113478365184 ∧ (Valid f 289480223147210381905782945581827161334885801857791031775929815870918113624064 ∧ Valid f 246962815326463448064389194934615539995973968016101848322610339280805290835968))) ∧ ((Valid f 246061723323426472056301713209236651552901951228695282653968320118146054750208 ∧ (Valid f 246058189683216808621943826203569195889909557608175820261133221867950690009088 ∧ Valid f 232492337865928480405101988403531037351346874900690529055594384492218734870528)) ∧ ((Valid f 232488804225718816970744101397863581688354481280171066662759286242023370129408 ∧ Valid f 231587712222681840962656619672484693245282464492764500994117267079364134043648) ∧ (Valid f 157608024785577916849116160400574455221245293795760316235181741497052390348815002322982189531855323235289816998346752 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640)))) ∧ (((Valid f 2521728396569246669585858566409191283526029650023687116312079345751795696638647639007838164824950261683687496416755712 ∧ (Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ Valid f 40347654345107946713373737062547060536402579349670515917542441013827688597275969825965533769514469276858050367111299072)) ∧ ((Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840 ∧ Valid f 645562469521727147413979793000752968582427374544019776737228227703041975007473124817288663444546773519647856298223992832) ∧ (Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440 ∧ Valid f 10328999512347634358623676688012047497318824097653607949852200814730470557570627604678458738245063641404284751196027092992))) ∧ ((Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040 ∧ (Valid f 165263992197562149737978827008192759957101171667407018719691762207169327878581099282457179935053333527558475069560876695552 ∧ Valid f 1652639921975621497379788270081927599571011707410703048211621988186014478090778364562973026099288212118978030062558395760640)) ∧ ((Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440) ∧ (Valid f 108307409926594330452281804068089207165485823256867834967596858617758644836157250899999000238442952269429344178179827024569303040 ∧ Valid f 1732918558825509287236508865089427314647773172109885359481549737884138317378516014399984003815087236310869506850877232393108848640))))
def RootsRRLLRR (f : Nat → Bool) : Prop := (((Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240 ∧ (Valid f 630432099142311667396464641602297820940561378016953038744041038792379757164829601931436228866360933264957570220556288 ∧ Valid f 10086913586276986678343434265636765134159698802928660239051631455811352982324160148670860130038740687058548287894192128)) ∧ (Valid f 40347654345107946713373737062547060536460938562646123280035920790272067302834017898237016613790355899198038584449826816 ∧ (Valid f 645562469521727147413979793000752968582485733756995384099721707479486353713031172889560146288822660141987844515562520576 ∧ Valid f 10328999512347634358623676688012047497318882456866583557214694294506914936276185652750730221089339528026624739413365620736))) ∧ ((Valid f 165263992197562149737978827008192759957101230026619994327054255686945772257286657330529451417897609414180815057778215223296 ∧ (Valid f 630432099142311667396464641602297821829844623359541419597066203659102889477943084163555760689395178445730405855264768 ∧ Valid f 2521728396569246669585858566409191284473672108341882859658584287062897534509809193511440540923871129204448549389991936)) ∧ ((Valid f 161390617380431786853494948250188242146555180846858563824826103292981647717186562378733762080619850992936772606307074048 ∧ Valid f 645562469521727147413979793000752968583375017002337972480574732644353076845344286371792265820645694387168617351197229056) ∧ (Valid f 10328999512347634358623676688012047497319771740111926145595547319671781659408498766232962340621162562271805512249000329216 ∧ Valid f 165263992197562149737978827008192759957102119309865336915435108712110638980418970444011683537429432448425995830613849931776)))) ∧ (((Valid f 157608024785577916849116160400574459014594137210238878311367210381668251621939699969367067464485775334523944002650112 ∧ (Valid f 10086913586276986678343434265636765137894688433367531438634337148251590138039236774045762163695484516817794197559967744 ∧ Valid f 161390617380431786853494948250188242149400887231954846643555783820555161740588525521876544582453560577515245680338141184)) ∧ ((Valid f 10576895500643977583230644928524336637254490104529220022062747282686639718522439677006457461875454337345910477590101898559488 ∧ Valid f 169230328010303641331690318856389386196071614015956712650378458148544029615237162675051867967407122700767801363595707891580928) ∧ (Valid f 10830740992659433045228180406808920716548582340863884217273194228334160630674466548143703453939135236722718868903172430622621696 ∧ Valid f 630432099142311667396464641602298063714887356543581011619911047407794878644810251300068416554709867615941698495971328))) ∧ ((Valid f 2521728396569246669585858566409191526358714841525922451681429130811589523676676360647953196789185818374659842030698496 ∧ (Valid f 40347654345107946713373737062547060779235264541172751252911790798887482424313998547605648801478704833549022712725241856 ∧ Valid f 2582249878086908589655919172003011874572539404357439646695592094893587485347142049511162793436614382653266207623398555648)) ∧ ((Valid f 10328999512347634358623676688012047497561656782845110185187570164515530351397665633400098853277027876960975723541641035776 ∧ Valid f 165263992197562149737978827008192759957344004352598520955027131556954387672408137311178820050085297763115166041906490638336) ∧ (Valid f 157608024785577916849116160400575426554765069946397246402746585376436208289408368515417690925744532015369114565476352 ∧ Valid f 10086913586276986678343434265636766105434859366103689806725716523246358094706705442591812787156743273498639368122793984))))
def RootsRRLLR (f : Nat → Bool) : Prop := RootsRRLLRL f ∧ RootsRRLLRR f
def RootsRRLL (f : Nat → Bool) : Prop := RootsRRLLL f ∧ RootsRRLLR f
def RootsRRLRLL (f : Nat → Bool) : Prop := (((Valid f 40347654345107946713373737062547061507736099125821152847710005857707072415216563192157969270908358485638129664678428672 ∧ (Valid f 2582249878086908589655919172003011875301040238942088048290390309952407075338044614155715113906044036305355314575351742464 ∧ Valid f 10328999512347634358623676688012047498290157617429758586782368379574349941388568198044651173746457530613064830493594222592)) ∧ (Valid f 165263992197562149737978827008192759958072505187183169356621929772013207262399039875823372370554727416767255148858443825152 ∧ (Valid f 42307582002575910332922579714097346549080065114265221364486945678580323244136483151661777932821836227357482506728061603414016 ∧ Valid f 173291855882550928723650886508942731464777565872606740841476051479537905148271651668073799055367443863075397264836229505998651392))) ∧ ((Valid f 630432099142311667396464641618212164446389000876419378627870961351146145169470496740723107338739754157307115861966848 ∧ (Valid f 2521728396569246669585858566425105627090216485858760818689389044754940790201336606088607887573215704916025259396694016 ∧ Valid f 40347654345107946713373737062562974879966766185505589619919750712830833690838658793046303492262734720090388130091237376)) ∧ ((Valid f 645562469521727147413979793000768882925991561379854850439605537402045120101035813784369433167295038962880194061203931136 ∧ Valid f 41315998049390537434494706752048205903618857798440125177522490402917245166866284629201283747329465884078355152631976951808) ∧ (Valid f 165263992197562149737978827008192775871444735854242853793394139516868331023674661971424260704776081793001707407323856633856 ∧ Valid f 157608024785577916849116160464231829480771647277750714434586241149841274388049350278036454061864078180830784029458432)))) ∧ (((Valid f 10086913586276986678343434265700422508360865943435043274757556179019763160805346424354431550292862819664101037586776064 ∧ (Valid f 40347654345107946713373737062610717910662105703152506315741845513480477481315204173920588034044478031803591334142410752 ∧ Valid f 645562469521727147413979793000816625956686900897501767135427632202694763891512359165243717709076782274593397265255104512)) ∧ ((Valid f 41315998049390537434494706752048253646649553137957772094218312497717894810656761174582158031871247627390068355836028125184 ∧ Valid f 165263992197562149737978827008192823614475431193760500710089961611668980667465138516805134989317863536313420610527907807232) ∧ (Valid f 10576895500643977583230644928524336891883971969239260292110091775562762791214530741445058696553000726859121862817462005792768 ∧ Valid f 157608024785577916849116161419092443387562000216084630876482254142717083918956967763727289696730312444894865052925952))) ∧ ((Valid f 2521728396569246669585858567427709271692346356444011430953379858397460390208789604448583264989825250893292544471334912 ∧ (Valid f 161390617380431786853494948251206760133773855094960692396120898864316210572885542789670904804685805114625616601388417024 ∧ Valid f 41315998049390537434494706752049208507263459928310710428134754393730887686466292082199643722706882493624332419917051592704)) ∧ ((Valid f 165263992197562149737978827008193778475089337984113439044006403507681973543274669424422620680153498402547684674608931274752 ∧ Valid f 157608024785577916849116421141179426034537999442909903072197788204937276325828923871634582380346032270324903436091392) ∧ (Valid f 2521728396569246669585858827149796254339322355670836703149095392459680582615661560556490557673440970718722582854500352 ∧ Valid f 40347654345107946713373737323287665507215872055317665504379457060535573483252983747514186162362959985893085453549043712))))
def RootsRRLRLR (f : Nat → Bool) : Prop := (((Valid f 2582249878086908589655919172263752479300520011871584560947059761155235576406081034711071330797498637805610270364222357504 ∧ (Valid f 165263992197562149737978827008453500562071984960112665869278599223216035763467076296378728587446182018267510104647314440192 ∧ Valid f 2644223875160994395807661232197833754186147171931969305456393684678957681268890782361601892003305505821009865288310998433792)) ∧ (Valid f 169230328010303641331690318860661360267913419003646035549209195819453291601209010071142521088211552372544631378451903899762688 ∧ (Valid f 2707685248164858261307045101706502153208987401586485917602260569673171529948644578039869089176718246187294885554541599788105728 ∧ Valid f 630432099142311667464816226751766943517916522924872814354459239183344436982260701232939291303139147853640834626879488))) ∧ ((Valid f 2521728396569246669654210151558660406161744007907214254415977322587139082014126810580824071537615098612358978161606656 ∧ (Valid f 40347654345107946713442088647696529659038293707554043055646338990663031982651448997538519676227134113786721848856150016 ∧ Valid f 645562469521727147414048144585902437705063088901903303875332125679877318392848603988861649351259438356576527779968843776)) ∧ ((Valid f 10328999512347634358623745039597196966441459812011491476990304712707305900956003083850031724151776306241213422677771943936 ∧ Valid f 661055968790248598951915376384356189297527319604975816710316462560950506649199984130520660750746509828088812759810140274688) ∧ (Valid f 157608024785577917122522500998450945766881735471564457340939352478634441639210168246901189919461652966165659089108992 ∧ Valid f 10086913586276986678616840606234641624646976031628857017663909290348556328056507242323296286150460394449435912646426624)))) ∧ (((Valid f 40347654345107946713647143403144937026948215791346320058648198624809270648566364991889452769902075606588926209202061312 ∧ (Valid f 645562469521727147414253199341350845072973010985695580878333985314023557058763519983212582444934379849378732140314755072 ∧ Valid f 10328999512347634358623950094352645373809369734095283753993306572341452139621917999844382657245451247734015627038117855232)) ∧ ((Valid f 661055968790248598951915581439111637704895229527059608987319464420584652887865899046515011683840184769581614964170486185984 ∧ Valid f 10576895500643977583230662426530134901349869907446316449525303549745939805480472939367878646659438152568845180505789917298688) ∧ (Valid f 42307582002575910332922597212103144813113294689731814975188445722917417784823417538976960747765771825253223357706911115902976 ∧ Valid f 173291855882550928723650886578934754657833698790908607215918857479715253526434399405623059786627219605466980228240144904048607232))) ∧ ((Valid f 630432099142311947364557413827824140561560899382981911892859848799123410842592990256612157598276822862592706795798528 ∧ (Valid f 10086913586276986958311527037862291453780698324294689112200450265818096636001923536996036058770656576656183424469434368 ∧ Valid f 161390617380431787133463041022413768465286897122882004317121896938121668238551212284826818477528732637353634907247607808)) ∧ ((Valid f 10328999512347634358903644780784273023638503456387949586087843113316921679929863416139055397018071443916222374549940862976 ∧ Valid f 661055968790248598952195276125543265354724363249352274819414000961560122428173844462809684423612804965763821711682309193728) ∧ (Valid f 676921312041214565326765754915041900392707510239985105436036609651985999525052618103195679074010812005824162868610462117789696 ∧ Valid f 2644223875160994395825579190068506592998078270101672431363568345075500361224445296108467176728302426953411868046266290143232))))
def RootsRRLRL (f : Nat → Bool) : Prop := RootsRRLRLL f ∧ RootsRRLRLR f
def RootsRRLRRL (f : Nat → Bool) : Prop := (((Valid f 630432099142383339228214331337035659034254018544347039343084203253048347995186211122506025228410838332690739272613888 ∧ (Valid f 10086913586277058350175183955371502972253391443456054239650674620272021573154516757861929926400790592126281456946249728 ∧ Valid f 40347654345108018385205486752281798374554631203173517280634963954732735893664374507428086410152405804265771753501884416)) ∧ (Valid f 2582249878086908661327750921692746612167858771019440412723315268049432738816492425470985231045288083623982956664175198208 ∧ (Valid f 2644223875160994396094348559129843098264971343769885744738165804743658305412443988224122201269921740399117167238859144036352 ∧ Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040))) ∧ ((Valid f 10576895500643977601578633856444908730141042089845195034926900637736741649681692248298410375743323022121607817281379225305088 ∧ (Valid f 169230328010303641350038307784309958288958166001272687663242611503594131546396415246343820881274991385543498703286985218326528 ∧ Valid f 43322963970637732180931069616163603438287215869909550682565115967016804183452801070714695478385888786236297819696811815320158208)) ∧ ((Valid f 157608024858969872560798448772120723869985739187351866325178169576585729946370374480488578877780256262750533930975232 ∧ Valid f 2521728396642638625297540854780737552174770095415278666402075773831329036236203011165344554170875194711148213349384192) ∧ (Valid f 40347654345181338669085419350918606805051319795062107467632437441907221936873525198123040158860394209885511084043927552 ∧ Valid f 645562469521800539369691475289124514851076114989411368287318224131121508347070680189446169833892698452675317015156621312)))) ∧ (((Valid f 41315998049390610826450418434336561535543942352049681695370203089646321555112319495606360483996063543568150275585929641984 ∧ (Valid f 661055968790248672343871019715059411374673332631063324774728448659401750839154206206721245271229143088184911549045328052224 ∧ Valid f 630432103839396832944131097381259014459949883078812244503812435882513491408373420011845147005556647022443453908779008)) ∧ ((Valid f 10086913590974071843891100721415726327679087307990519444811402852901486716567703966751269048177936400816034171582414848 ∧ Valid f 40347654349805031878921403518326021729980327067707982485795692187362201037077561716317425531929551612955524468138049536) ∧ (Valid f 645562469526424232579527459456531929776005122262057243305481478876576487447274716707640555206961855855745330399250743296 ∧ Valid f 41315998049395234519660254418503968950468871359322327570388366344391776534212523532124554869369132700971220288970023763968))) ∧ ((Valid f 661055968790253296037080855699226818789598261638335970649746611914147205818254410243239439656602212245587981562429422174208 ∧ (Valid f 630432174295674316159127934065676918140060704349288711753408557101242637374644173450098450916526598565504544866828288 ∧ Valid f 2521728471722609318348521858872570380783888189331630151814926640505037282406510282797983231151002549324222688401555456)) ∧ ((Valid f 161390617455585149502257611542651621242865396927848311116982445646423787465083263468020304770846982413056546745318637568 ∧ Valid f 41315998049465690797143469415340653368372551470143598046855615940512995263358489802877993122673043670922763350060981813248) ∧ (Valid f 661055968790323752314564070696063503207501941749157241126213861510268424547400376513992877909906123215539524623520380223488 ∧ Valid f 157608325399028511899769330254090844255458461169228046936736624150227243208744057115537828373011455813620500048904192))))
def RootsRRLRRR (f : Nat → Bool) : Prop := (((Valid f 10086913886890437273394087435490281523135552757326520607259706562020149129626041131191932924604010197296890753606221824 ∧ (Valid f 161390617681045237448545601420041758534641751555913835812181153234323720732175329879022715343362086257994342236384395264 ∧ Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440)) ∧ (Valid f 661055968790549212402510358685940893344793718103785306650909060217856324480667468580403880320478638319384462419011445981184 ∧ (Valid f 10576895500645180037033025131137016051320031067986515858019421784164294792758406024223886046558497971448632393976326083575808 ∧ Valid f 169230328010304843785492699059002065610137154979414008486335132650021684689473129022269296552090166334870523279981932076597248))) ∧ ((Valid f 693167423530203716097057348415973538538523334400094701808969360194715100753539383184484622384714417577761689913352468909594247168 ∧ (Valid f 630451338403149750638267512227346719130204089918887803643553528595570340200289108654997114700353418278121285456232448 ∧ Valid f 2521747635830084752827661437034240181774031574901229243705071611999364985232155218002881894934829369036839428990959616)) ∧ ((Valid f 40347673584368784796615539933172109434650581274548058044935433280075257885869477404960577499624348384211202299685502976 ∧ Valid f 2582249897326169427739160974873636923227954721090814953487615737374775260808697528368517722134760026203928387210358816768) ∧ (Valid f 41315998068629798272577948554918815038173541613529167645947506085484489591061315447813198021336827497742475966801571217408 ∧ Valid f 157684981828930249816327642900770048216032003447624414497316510127538054511323797935132483508318734664087462406520832)))) ∧ (((Valid f 10086990543320339011310645748136960727096126299604916974820286447997459940928620872011527579739317476147357715963838464 ∧ (Valid f 40347731302151299046340948545047256129397366059322380015804575782458174261438478621577684063490932688286848012519473152 ∧ Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840)) ∧ ((Valid f 2582249955043951941988886383485512069922701505875589275458484879877158177184266529585134828698626610508004032923192786944 ∧ Valid f 41315998126347580786827673963530690184868288398313941967918375227986872507436884449029815127900694082046551612514405187584) ∧ (Valid f 661055968867205642304248275244253540023997678677327585047276620797742301791478771160144699915133773626663312885973803597824 ∧ Valid f 10576895500951805756639976797370266638036846910280684971604892026483838702001651234542849324937118512677747795844175514042368))) ∧ ((Valid f 169230328010611469505099650725235316196853970821708177599920602892341228598716374232588259830468786876099638681849781507063808 ∧ (Valid f 676921312041522393500170607294403474785068767338276154010530877663084876268203487826333573448170125639049689517067720684732416 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640)) ∧ ((Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ Valid f 42307582007501161107471889615632226561535851435348965443025703731055507314654641354249260794568561512106452024702323430260736) ∧ (Valid f 2707685248169783512081594411603765059149663533147330841598729646277459657579461987721412157287500590017594218909596504113020928 ∧ Valid f 2644223894861997494004900838270604209385425634396994512371318515071769867068106269049362147465994266832822668503407428370432))))
def RootsRRLRR (f : Nat → Bool) : Prop := RootsRRLRRL f ∧ RootsRRLRRR f
def RootsRRLR (f : Nat → Bool) : Prop := RootsRRLRL f ∧ RootsRRLRR f
def RootsRRL (f : Nat → Bool) : Prop := RootsRRLL f ∧ RootsRRLR f
def RootsRRRLLL (f : Nat → Bool) : Prop := (((Valid f 693167423530223415897701743275377065379159340650856683662255127876989301098108528620879350131340601657475245198171296271238692864 ∧ (Valid f 1657154858142083721652648407726823933855744203821409116356608 ∧ Valid f 1766847064778384329583309192756017163056021823212815663588246534758596608)) ∧ (Valid f 5731291516022370147374679743644581496730222592 ∧ (Valid f 50216813883099177402202337755808706008414914184619329912832 ∧ Valid f 1657154858142083743953393606257447075391462476469736262664192))) ∧ ((Valid f 1606938044258995984532732916180686835670803158246242388017152 ∧ (Valid f 1606938044258995984532732916180686835670950732198797704691712 ∧ Valid f 1657154858142089430643419231566348166999622001801920304381952)) ∧ ((Valid f 102894251646458476789787031049059592126195919698538656576831488 ∧ Valid f 26959946717367453677766170188476769898901937057751478354954978066432) ∧ (Valid f 1766847064778384329583297506451909286656515717967297811122069832846016512 ∧ Valid f 1657154858142175065504981589159211664157788971510103520837632)))) ∧ (((Valid f 1606938044259355650951294818070713523735104431020611897131008 ∧ (Valid f 1657154858142449097061981133456374855063923274576289813495808 ∧ Valid f 24319387245186224558909315616398949447146220130664448)) ∧ ((Valid f 24331079258284871782254945095060679711303433231269888 ∧ Valid f 1532869685285045569505407170467484552076275774413340672) ∧ (Valid f 6130356307882712144580448251918412102946003939846258688 ∧ Valid f 6130367999895810791803793881397073833210161152946864128))) ∧ ((Valid f 1606938044633134694698673239401305919702293813298715082883072 ∧ (Valid f 1606938044644826707797320462746935398364024077455928183488512 ∧ Valid f 1606938044633134694698673239401305919702441387251270399557632)) ∧ ((Valid f 1657154858516228140809359554786967251031112656854392999247872 ∧ Valid f 102894251646832615499952971372280211210227410353591129271697408) ∧ (Valid f 26328072917139682510911762279288013852596982201309804346461913088 ∧ Valid f 1766847064778384329583671645162075226979736337051329154203169750224207872))))
def RootsRRRLLR (f : Nat → Bool) : Prop := (((Valid f 452312848583266388373324546026619395411535511368739206250752184856893980672 ∧ (Valid f 1538493543585494883934654949703776809135928261153390592 ∧ Valid f 98085712618136492960510517660173255377400219735244668928)) ∧ (Valid f 1606938050245300982049340445303455677332820608793988722327552 ∧ (Valid f 1606938050256992995147987668649085155994550872951201822932992 ∧ Valid f 1657154864128394428160026760689117008661639452349666638692352))) ∧ ((Valid f 6153927406289584946845237280900460315487084089131925504 ∧ (Valid f 1606938068215925114670122727535964380412236618536077469155328 ∧ Valid f 1606938068204233101571475504190334901750653928331419685224448)) ∧ ((Valid f 7662489396342542939015080765230207648380370856515207168 ∧ Valid f 1606939576754531141430820450688189752836108983508418651226112) ∧ (Valid f 1606939576766223154529467674033819231497839247665631751831552 ∧ Valid f 1657156390637624587541506766073851084164927827064096567590912)))) ∧ (((Valid f 1766847064778384331115793041608807374191023220884462969373379453792550912 ∧ (Valid f 1766847064778434547929676135054918060506408882215791788216935131708915712 ∧ Valid f 1606944174241153739097395525729271203763659853236584084144128)) ∧ ((Valid f 1606944174252845752196042749074900682425390117393797184749568 ∧ Valid f 1657160988124247185208081841114932535092478696792262000508928) ∧ (Valid f 27368163566285928130324041885185425574286549968071974444859392 ∧ Valid f 104501189690717461356338222317561230495578967260823773509582848))) ∧ ((Valid f 6583625167329083158895418692321743182552813201008419217029988352 ∧ (Valid f 6583675384142966252341529378637128843884142019851974894946353152 ∧ Valid f 26329679855183555664755048883009949242403672027952879777599193088)) ∧ ((Valid f 26329730071997438758201159569325334903735000846796435455515557888 ∧ Valid f 26959948324305497936750736739668038400540306440799040640071910817792) ∧ (Valid f 1766847064779991267627556491018460477925017356336680711110402394462093312 ∧ Valid f 1766847064779991267627556491018460477925017356336680858684354949778767872))))
def RootsRRRLL (f : Nat → Bool) : Prop := RootsRRRLLL f ∧ RootsRRRLLR f
def RootsRRRLRL (f : Nat → Bool) : Prop := (((Valid f 1766847064780041484441439584464571164240403017668009529953958072378458112 ∧ (Valid f 452312848583267995311368419180462682015257446758545896077395260288031260672 ∧ Valid f 452312848583267995311368430872475780662480792388024557807659417501131866112)) ∧ (Valid f 452312848583267995311368419180462682015257446758545896224969212843347935232 ∧ (Valid f 452312848583268045528182302273908792701572832419877224896238815965947625472 ∧ Valid f 7237005577332263820911230822033269782812734030697696433357920179155896369152))) ∧ ((Valid f 7237005577332263871128044705126715893499049416359027762176763734833812733952 ∧ (Valid f 28948022309329050513047604394255698616050974484964309481474443475210981081088 ∧ Valid f 452312848583292149598846187128041922132957949858915128776642800903155351552)) ∧ ((Valid f 26430967168785755145560303181142828147694197144493172191788007424 ∧ Valid f 1766847071360402558868121669362795246062078213684440061398290252171313152) ∧ (Valid f 1766847071360402558868121669362795246062078213684440208972242807487987712 ∧ Valid f 26986274740067779091341494593940548281796173730305003385367589552128)))) ∧ (((Valid f 1766847091106457246722594175222425436750284273535299035916703368057192448 ∧ (Valid f 1766847091106507463536477268668536123065669934866627707186306490656882688 ∧ Valid f 1766874024725051480223092167758005535463349910106738840586955429135777792)) ∧ ((Valid f 1766874024725051480223092167758005535463349910106738988160907984452452352 ∧ Valid f 454079695648044822919721340784376169255313167451008851756628687001088950272) ∧ (Valid f 7238772424397040598302769860543737159366474365728828060218310050191037693952 ∧ Valid f 7238772424397040598302769860543737159366474365728828060365884002746354368512))) ∧ ((Valid f 29400335157912315294482884295455610214142047249397650323701118204139691573248 ∧ (Valid f 5986316437798894375332440449485491319157198935883776 ∧ Valid f 23945248557321029434219319673903177064742074582106112)) ∧ ((Valid f 1532495546597180374380717174524988779693871628864782336 ∧ Valid f 1606938044258996006833478114711309977206521430894569534324736) ∧ (Valid f 6582018229284824174351168246251772167324965871718782427243544576 ∧ Valid f 1766847064778384329583297506474210031855046341108833381820765604675649536))))
def RootsRRRLRR (f : Nat → Bool) : Prop := (((Valid f 1606938044633134716999418437931929061238012085947042229190656 ∧ (Valid f 1766847064778384329583671645184375972178266960192864872475818077370515456 ∧ Valid f 1606938068204233123872220702720958043286224627027191514857472)) ∧ (Valid f 102844034856520620483015832520214202002482522323763927787307008 ∧ (Valid f 1606939576754531163731565649218812894371827256156745797533696 ∧ Valid f 1606944174241153761398140724259894345299378125884911230451712))) ∧ ((Valid f 102844040962557541120541752541753138304495675822621647502901248 ∧ (Valid f 26959948274088684053657312929726921545502116647698469732721140760576 ∧ Valid f 1766847064779991267627556491040761223123547979478216429383050721608400896)) ∧ ((Valid f 452312848583267995311368419180484982760455977381687431795667908615177568256 ∧ Valid f 128555043540719222065657712585823631343689747093901359947251712) ∧ (Valid f 26430916951971872052136493240025973109504404043922264841017950208 ∧ Valid f 1766847071360402558868121669385095991260608836825975779670938579317620736)))) ∧ (((Valid f 1766847091106457246722594175244726181948814896676834606615399139886825472 ∧ (Valid f 452312848609594461290463456864688947719281244298886049972900257033455992832 ∧ Valid f 1766874024725051480223092167780306280661880533248274558859603756282085376)) ∧ ((Valid f 7238772424397040598302769860543759460111672896351969595936582698518184001536 ∧ Valid f 1766847064778384329583297597795761619837948105697599708315805971933822976) ∧ (Valid f 1606938044633140403689444063240830152846171611279226270908416 ∧ Valid f 102844034832949527762833055880734074112042469308015962543357952))) ∧ ((Valid f 1606938050245306691040111269142979910476698406774499910352896 ∧ (Valid f 1606938068204238810562246328029859134894384152359375556575232 ∧ Valid f 1606944174241159448088166349568795436907537651217095272169472)) ∧ ((Valid f 6583625167329083164604409463145582706785957078806399728218013696 ∧ Valid f 26329679855183555670464039653833788766636815905750860288787218432) ∧ (Valid f 26959948274088684053662999619752546854403208255857995064905182478336 ∧ Valid f 1766847064779991267627556496727451248748856880569824588908382905650118656))))
def RootsRRRLR (f : Nat → Bool) : Prop := RootsRRRLRL f ∧ RootsRRRLRR f
def RootsRRRL (f : Nat → Bool) : Prop := RootsRRRLL f ∧ RootsRRRLR f
def RootsRRRRLL (f : Nat → Bool) : Prop := (((Valid f 452312848583267995311368419186171672786081286282779039955193240799219286016 ∧ (Valid f 7237005577332263820911230822038978773583557870221929577235718159667084394496 ∧ Valid f 26430916951971872057823183265651282010596012203447597025059667968)) ∧ (Valid f 454079695648044772702907457696639049339821621313910666815583111834360610816 ∧ (Valid f 1606938044633226038551006420833693650004338580987409487364096 ∧ Valid f 1606938050245392325901673626735843407634865376482683126808576))) ∧ ((Valid f 1606939576754622485283153632120577483138153751197113055707136 ∧ (Valid f 1766847064779991267627556582362312811106449744066982755878091088866574336 ∧ Valid f 452312848583267995311368419271806534348438879146276198122162948982435741696)) ∧ ((Valid f 1606938044633500070108005965130856840910472884053595780022272 ∧ Valid f 1538482216947805569437038871146323257942525928749924352) ∧ (Valid f 1606939576754896516840153176417740674044288054263299348365312 ∧ Valid f 1766847064779991267627556856393869810650746907257888890181157275159232512)))) ∧ (((Valid f 7237005577332263820911230822398645192145459760248617641536990934036593508352 ∧ (Valid f 1606938050619445401206051592363598994508189061826972605218816 ∧ Valid f 452312848583266388373330520645312804142665128032335350415736555901315710976)) ∧ ((Valid f 1606938068578377520728186651250478218925874807411848251441152 ∧ Valid f 1606939577128675560587531597748333070011477436541402534117376) ∧ (Valid f 1606944174615298158254106672789414520939028306269567967035392 ∧ Valid f 1766847064778384427663386260578962161913946074671116906090703911766720512))) ∧ ((Valid f 27317946752776979103370066716859907560133099577549280411385856 ∧ (Valid f 104450972877208512329384247149235712481425516870301079476109312 ∧ Valid f 6583625167329457303314575403468803325869988569461452200912879616)) ∧ ((Valid f 26329679855183929809174205594157009385720847396405912761482084352 ∧ Valid f 26959948274088684427801709785692870075022292287348650117377877344256) ∧ (Valid f 1766847064779991267627930635437617189072077499653856079563435378344984576 ∧ Valid f 452312848583267995311368793324881838726404506901863071445848293271914151936))))
def RootsRRRRLR (f : Nat → Bool) : Prop := (((Valid f 7237005577332263820911231196177688939523881090841013608726373212139779260416 ∧ (Valid f 28948022309329050462830790885306671662075806159446295328024052952516947607552 ∧ Valid f 128555043541093366462513678534353151519329397274286016683835392)) ∧ (Valid f 1766847064804095338291815489570746620457194938691759959967420315552710656 ∧ (Valid f 452312848583369232408157109712240982338222000145822267743545030008186601472 ∧ Valid f 7237005577332365058008019512565048083135698584084972805024069948876051709952))) ∧ ((Valid f 1766874024725051480223466312177162246610410053423914209039988413018669056 ∧ (Valid f 7238772424397040598302770234688156316077621425872145235586763083174920585216 ∧ Valid f 1606939582740841847938198803650482827642004232036676173561856)) ∧ ((Valid f 26329679855189541975461556261362911535478477923201408035121528832 ∧ Valid f 26959948274088690039967997136360075977172049917875445612651516788736) ∧ (Valid f 1766847064779991267633542801724967856277979649411486606358930651984429056 ∧ Valid f 452312848583267995311374405491169189393610409051620701972643788545553596416)))) ∧ (((Valid f 7238772424397040598302775846854443666744827328021902866113558578448560029696 ∧ (Valid f 1606944198186396565126908937578443502987240847349717252702208 ∧ Valid f 1766847064778384335737224907032503462677913474634614101237220752394027008)) ∧ ((Valid f 1766847064779991267651501733844489991336866528635904292104515527630651392 ∧ Valid f 7237005577332263820911254767276095812326145879869995656938914292289064927232) ∧ (Valid f 28948022309329050462830814456405078534878070948475277376236594032666233274368 ∧ Valid f 1766847064881228364439818121203633603154359772595100589801252263903100928))) ∧ ((Valid f 454079695648044772702931402933756088082409630961976746518779244456341143552 ∧ (Valid f 1606945706736694604986253884076298354072843476479271535378432 ∧ Valid f 104450974409329908776116394360522596314559332040510783044452352)) ∧ ((Valid f 6583625168861578699761307550680090209703122384631661904481222656 ∧ Valid f 26329679856716051205620937741368296269553981211576122465050427392) ∧ (Valid f 1766847064779991269160052031884349336283364383486989894733645081913327616 ∧ Valid f 452312848583267995312900914721328570873615793785696205261018502975482494976))))
def RootsRRRRL (f : Nat → Bool) : Prop := RootsRRRRLL f ∧ RootsRRRRLR f
def RootsRRRRRL (f : Nat → Bool) : Prop := (((Valid f 7237005577332263820912763317574135671671092377724846742541543421843347603456 ∧ (Valid f 1766847064881228365948368419243492948100857627446186192430381818185777152 ∧ Valid f 26966528685381457114376500852608218422763473180514108214939154907136)) ∧ (Valid f 452312848589848406604141479899672905641752854643043964611306390833191714816 ∧ (Valid f 7238772424397040598304302356084603048224832712755978369401933292878488928256 ∧ Valid f 26329679861313537828218604316443337351004908762445850630483345408))) ∧ ((Valid f 452312848583267995317498401343926237448690834867147132811888231140915412992 ∧ (Valid f 7237005577332263820917360804196733338246167418806297670092413150008780521472 ∧ Valid f 1766847064804095344421423508615145342743522903975821326007358184553971712)) ∧ ((Valid f 1766847071360402564998103832826350679495466322285676795891261105055465472 ∧ Valid f 454079695648044772709037439854393614002431169898278759672278102176056737792) ∧ (Valid f 7238772424397040598308899842707200714799907753837429296952803021043921846272 ∧ Valid f 1766847064805702276335700335427131871402475957977111516874652959790596096)))) ∧ (((Valid f 26432523890016131042389734456919783648965395251009882141992419328 ∧ (Valid f 452312848583370839346200994558097367589167281165107619300452262652424486912 ∧ Valid f 7237005577332366664946063397410904468386643865104258156580977181520289595392)) ∧ ((Valid f 28948022309329153306865623086539887190938568933709539875878656921897457942528 ∧ Valid f 32911698084468379833374925613239351262353958303601033263429189632) ∧ (Valid f 1766847071362009496912380659638337208154419376286966986758555880292089856 ∧ Valid f 452312848589850013540653243349082558745486848778496182353043413773861257216))) ∧ ((Valid f 452312848609596068228507715854942188936175054838347041179987874334430461952 ∧ (Valid f 7237005577358591893828370118707749289733651638777497578460512793202295570432 ∧ Valid f 452312875543214662462008213847477769034888120474918481132232078950825721856)) ∧ ((Valid f 7237005604292210488061870616700284869832364704414069018412756997818690830336 ∧ Valid f 454079695648046379640951716681205600531090122952280049863145396951293362176) ∧ (Valid f 7238772424397042205240814119534012701328566706891430587143670315819158470656 ∧ Valid f 29400335157912316851204114671352439645417824204898921521807634914089895985152))))
def RootsRRRRRR (f : Nat → Bool) : Prop := (((Valid f 452312848583394943416864879412230497020552398604145523180856247589632212992 ∧ (Valid f 454079695648070483711615601535338729962475240391317953743549381888501088256 ∧ Valid f 7237005604292311725158658933087644013444182197658028214710453734554963279872)) ∧ ((Valid f 454079695648147616737740033068564744142907616196239246160842133687565811712 ∧ Valid f 26992856758297063915510114470670777683816124016433077586298102874112) ∧ (Valid f 454079695654626790932192281859549935299227183809627809213433284809002582016 ∧ Valid f 7238772424403622616532054684712357036096703767748778346493958203676867690496))) ∧ ((Valid f 1766874051053124397362388842237512456380957989907883943179569475534979072 ∧ (Valid f 454079722607991439853547252357945145588628455506050107992621949985967046656 ∧ Valid f 7238772451356987265453409655210752246386105039445200645273146868853832155136)) ∧ ((Valid f 87112285931760246646623899502532662132992 ∧ Valid f 1393796574908163946345982392040522594127872) ∧ (Valid f 5575186299632655785383929568162090376511488 ∧ Valid f 356811923176489970264571492362373784096735232)))) ∧ (((Valid f 1427247692705959881058285969449495136386940928 ∧ (Valid f 23384026197294446691258957323460528314563640164352 ∧ Valid f 93536104789177786765035829293842113258254560657408)) ∧ ((Valid f 1496577676626844588240573268701473812132072970518528 ∧ Valid f 383123885216472214589586756787577295905810680452743168) ∧ (Valid f 100433627766186892221372630771322662657932835016603905032192 ∧ Valid f 401734511064747568885490523085290650631731340066415620128768))) ∧ ((Valid f 411376139330301510538742295639337626246892892228009595011858432 ∧ (Valid f 105312291668557186697918027683670432319204580410370456323035758592 ∧ Valid f 6901746346790563787434755862277025452471391381774038225586471475085312)) ∧ ((Valid f 110427941548649020598956093796432407239542262108384611609383543601364992 ∧ Valid f 441711766194596082395824375185729628958169048433538446437534174405459968) ∧ (Valid f 28269553036454149273332760011886696253322819099746460572002187161949437952 ∧ Valid f 113078212145816597093331040047546785013291276398985842288008748647797751808))))
def RootsRRRRR (f : Nat → Bool) : Prop := RootsRRRRRL f ∧ RootsRRRRRR f
def RootsRRRR (f : Nat → Bool) : Prop := RootsRRRRL f ∧ RootsRRRRR f
def RootsRRR (f : Nat → Bool) : Prop := RootsRRRL f ∧ RootsRRRR f
def RootsRR (f : Nat → Bool) : Prop := RootsRRL f ∧ RootsRRR f
def RootsR (f : Nat → Bool) : Prop := RootsRL f ∧ RootsRR f
def Roots (f : Nat → Bool) : Prop := RootsL f ∧ RootsR f
end Cert113356
namespace Cert113356
open Q7.Orbit113356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,17,18,20,24,33,34,39,43,51,53,54,57,58]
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
end Cert113356
namespace Q7.Orbit113356
open Cert113356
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
end Q7.Orbit113356
namespace Q7.Orbit113356
open Cert113356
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
end Q7.Orbit113356
namespace Q7.Orbit113356
open Cert113356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 44 48 = [1,1,3,3,5,6] := by decide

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
end Q7.Orbit113356
namespace Cert113356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩, ⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩, ⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 7, 11] (by decide)), (m.upC 3 0 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [7, 11, 19] (by decide)), (m.upC 3 0 [7, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [7, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩, ⟨(m.upC 4 0 [5, 6, 0] (by decide)), ⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 20] (by decide)), ⟨(m.upC 4 1 [5, 6, 0] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [5, 0, 20] (by decide)), (m.upC 4 1 [5, 0, 36] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [0, 12, 20] (by decide)), ⟨(m.lowC 4 1 [5, 6, 12, 20, 36] (by decide)), (m.sepC 5 (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [4, 7, 13] (by decide)), (m.upC 5 0 [4, 7, 37] (by decide))⟩, ⟨(m.upC 5 0 [4, 13, 21] (by decide)), (m.upC 5 0 [4, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [4, 21, 37] (by decide)), ⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.upC 5 0 [1, 13, 21] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [7, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [4, 7, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [4, 7, 21] (by decide)), ⟨(m.upC 5 1 [4, 7, 37] (by decide)), (m.upC 5 1 [4, 13, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [4, 13, 37] (by decide)), (m.upC 5 1 [4, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), ⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 4, 14] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 4, 22] (by decide)), (m.upC 6 0 [7, 4, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 2, 22] (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), ⟨(m.upC 6 0 [7, 22, 38] (by decide)), (m.upC 6 0 [4, 14, 22] (by decide))⟩⟩, ⟨(m.upC 6 0 [4, 14, 38] (by decide)), ⟨(m.upC 6 0 [4, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 4, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 4, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [4, 14, 22] (by decide)), (m.upC 6 1 [4, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [4, 22, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 7 0 [6, 5, 3] (by decide)), ⟨(m.upC 7 0 [6, 5, 39] (by decide)), (m.upC 7 0 [6, 3, 39] (by decide))⟩⟩, ⟨(m.upC 7 0 [5, 3, 39] (by decide)), ⟨(m.upC 7 0 [3, 23, 39] (by decide)), (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), ⟨(m.upC 7 1 [6, 5, 15] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [5, 3, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [9, 0, 24] (by decide)), (m.upC 8 0 [10, 0, 24] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩⟩, ⟨(m.upC 8 1 [9, 0, 40] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [0, 24, 40] (by decide))⟩⟩, ⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)), ⟨(m.upC 9 0 [8, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [11, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)), ⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [8, 13, 41] (by decide)), ⟨(m.upC 9 1 [8, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 14] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 26] (by decide)), (m.upC 10 0 [11, 8, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)), (m.upC 10 0 [8, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [8, 26, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩, ⟨(m.lowC 10 0 [11, 14, 2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [2, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 3, 43] (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), ⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [10, 15, 3] (by decide)), ⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)), ⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 3, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.upC 12 0 [13, 4, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 4, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 4, 44] (by decide)), (m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)), ⟨(m.upC 12 1 [4, 28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [15, 9, 5] (by decide)), ⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 14 (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), (m.upC 14 1 [15, 10, 6] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)), ⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 2] (by decide)), ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 3] (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [27, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)), ⟨(m.upC 19 1 [18, 17, 27] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 3] (by decide)), (m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)), ⟨(m.upC 19 1 [17, 23, 3] (by decide)), (m.upC 19 1 [17, 23, 51] (by decide))⟩⟩, ⟨(m.upC 19 1 [17, 27, 3] (by decide)), ⟨(m.upC 19 1 [17, 27, 51] (by decide)), (m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)), ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 28, 4] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [21, 4, 52] (by decide)), (m.upC 20 0 [22, 28, 4] (by decide))⟩, ⟨(m.upC 20 0 [28, 4, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 52] (by decide)), ⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 4] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 28, 4] (by decide)), ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [21, 4, 52] (by decide))⟩⟩, ⟨(m.upC 20 1 [22, 28, 4] (by decide)), ⟨(m.upC 20 1 [22, 28, 52] (by decide)), (m.upC 20 1 [28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), ⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)), ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)), (m.upC 21 1 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)), ⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)), ⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [31, 7, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 21, 31] (by decide)), ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 19, 31] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [25, 28, 8] (by decide)), ⟨(m.upC 24 0 [25, 28, 56] (by decide)), (m.upC 24 0 [25, 8, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [26, 28, 8] (by decide)), (m.upC 24 0 [28, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [25, 26, 28, 16, 8] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 0 [25, 26, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26, 28] (by decide)), (m.upC 24 1 [25, 26, 8] (by decide))⟩, ⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 8] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [26, 28, 8] (by decide)), ⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩⟩, ⟨(m.lowC 24 1 [25, 26, 28, 16, 56] (by decide)), ⟨(m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 25 0 [24, 9, 57] (by decide))⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 27, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 29, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)), ⟨(m.upC 25 1 [27, 17, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [24, 18, 58] (by decide)), (m.upC 26 1 [24, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [29, 24, 20] (by decide)), ⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [24, 20, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 24, 20] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [24, 20, 60] (by decide)), ⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 1 [28, 31, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)), ⟨(m.upC 29 1 [28, 31, 13] (by decide)), (m.upC 29 1 [28, 31, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)), ⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.pinC 31 0 (by decide))⟩⟩, ⟨⟨(m.pinC 31 1 (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 63] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 15] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 37, 41] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), ⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 33, 51] (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)), ⟨(m.upC 35 0 [34, 39, 3] (by decide)), (m.upC 35 0 [34, 43, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 43] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [33, 39, 3] (by decide)), ⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 43, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 43, 51] (by decide))⟩, ⟨(m.upC 35 0 [39, 43, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 33, 43] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)), (m.upC 35 1 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 43] (by decide)), (m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 51] (by decide)), (m.upC 35 1 [34, 43, 3] (by decide))⟩⟩, ⟨(m.upC 35 1 [34, 51, 3] (by decide)), ⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 3] (by decide)), ⟨(m.upC 35 1 [33, 43, 51] (by decide)), (m.upC 35 1 [33, 43, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 51, 3] (by decide)), (m.upC 35 1 [39, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [39, 43, 3] (by decide)), (m.upC 35 1 [39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 0 [37, 38, 44] (by decide)), ⟨(m.upC 36 0 [37, 44, 4] (by decide)), (m.upC 36 1 [37, 38, 44] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 44, 52] (by decide)), (m.upC 36 1 [37, 44, 4] (by decide))⟩, ⟨(m.upC 36 1 [38, 44, 52] (by decide)), (m.upC 36 1 [38, 44, 4] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 36 1 [44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)), (m.upC 37 1 [36, 33, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 33, 5] (by decide)), (m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [39, 33, 45] (by decide)), ⟨(m.upC 37 1 [39, 33, 53] (by decide)), (m.upC 37 1 [39, 33, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [39, 45, 53] (by decide)), (m.upC 37 1 [39, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [33, 45, 53] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [33, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 38 0 [39, 34, 6] (by decide)), ⟨(m.upC 38 0 [39, 54, 6] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [39, 34, 54] (by decide)), ⟨(m.upC 38 1 [39, 34, 6] (by decide)), (m.upC 38 1 [39, 46, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 54] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 47] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 55] (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 47] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), ⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 37, 35] (by decide)), ⟨(m.upC 39 1 [38, 37, 55] (by decide)), (m.upC 39 1 [38, 37, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 55] (by decide)), (m.upC 39 1 [38, 35, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)), (m.upC 39 1 [37, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)), (m.upC 40 0 [41, 42, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 40 0 [42, 44, 8] (by decide)), ⟨(m.upC 40 1 [41, 42, 44] (by decide)), (m.upC 40 1 [41, 44, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 44, 8] (by decide)), (m.upC 40 1 [42, 44, 56] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 8] (by decide)), (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [43, 33, 57] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)), (m.upC 41 0 [43, 57, 9] (by decide))⟩, ⟨(m.upC 41 0 [33, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [40, 43, 33] (by decide)), (m.upC 41 1 [40, 43, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 33, 57] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)), ⟨(m.upC 41 1 [43, 33, 57] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 57, 9] (by decide)), ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.upC 41 1 [33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [43, 34, 58] (by decide)), (m.upC 42 0 [43, 34, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), ⟨(m.upC 42 1 [43, 46, 58] (by decide)), (m.upC 42 1 [43, 46, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 58, 10] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)), ⟨(m.upC 42 1 [46, 34, 58] (by decide)), (m.upC 42 1 [46, 34, 10] (by decide))⟩⟩, ⟨(m.upC 42 1 [46, 58, 10] (by decide)), ⟨(m.upC 42 1 [34, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩, ⟨(m.pinC 44 0 (by decide)), (m.pinC 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [46, 40] (by decide)), ⟨(m.upC 44 0 [46, 36] (by decide)), (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [45, 46] (by decide)), (m.upC 44 1 [45, 40] (by decide))⟩, ⟨(m.upC 44 1 [45, 12] (by decide)), (m.upC 44 1 [46, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36] (by decide)), ⟨(m.upC 44 1 [40, 36] (by decide)), (m.upC 44 1 [40, 60] (by decide))⟩⟩, ⟨(m.upC 44 1 [40, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 37] (by decide)), ⟨(m.upC 45 0 [44, 41, 61] (by decide)), (m.upC 45 0 [44, 41, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 37] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 61] (by decide)), (m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [44, 41, 37] (by decide)), ⟨(m.upC 45 1 [44, 41, 61] (by decide)), (m.upC 45 1 [44, 41, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 37, 61] (by decide)), (m.upC 45 1 [44, 37, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), ⟨(m.upC 46 0 [44, 42, 38] (by decide)), (m.upC 46 0 [44, 42, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 14] (by decide)), (m.upC 46 1 [44, 42, 38] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)), ⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 38, 62] (by decide))⟩⟩, ⟨(m.upC 46 1 [44, 38, 14] (by decide)), ⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.sepC 47 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [52, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 49 0 [48, 53, 33] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 59] (by decide)), (m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [55, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 54, 48] (by decide)), (m.upC 52 0 [53, 48, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 36, 20] (by decide)), (m.upC 52 1 [53, 54, 48] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 20] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), ⟨(m.lowC 52 1 [53, 54, 60, 36, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)), ⟨(m.upC 53 0 [52, 55, 37] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 61, 37] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 37, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)), ⟨(m.upC 53 0 [55, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), ⟨(m.upC 53 1 [52, 55, 61] (by decide)), (m.upC 53 1 [52, 55, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)), (m.upC 53 1 [52, 61, 37] (by decide))⟩, ⟨(m.upC 53 1 [52, 61, 21] (by decide)), (m.upC 53 1 [52, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [55, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 62] (by decide)), (m.upC 54 0 [55, 52, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)), ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 38, 22] (by decide)), (m.upC 54 0 [52, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [52, 62, 22] (by decide)), (m.upC 54 0 [52, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), ⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [52, 62, 38] (by decide)), ⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [52, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 51, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)), ⟨(m.upC 55 0 [53, 51, 63] (by decide)), (m.upC 55 0 [53, 51, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)), ⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 58, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [57, 48, 24] (by decide)), (m.upC 56 0 [58, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 58, 48] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 48, 40] (by decide)), ⟨(m.upC 56 1 [57, 48, 24] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [58, 48, 24] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [48, 40, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)), ⟨(m.upC 57 0 [56, 59, 41] (by decide)), (m.upC 57 0 [56, 59, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [56, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)), ⟨(m.upC 57 1 [56, 59, 41] (by decide)), (m.upC 57 1 [56, 59, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)), (m.upC 57 1 [56, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 56, 62] (by decide)), (m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [57, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 57, 63] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 57, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)), ⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), ⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.upC 60 0 [61, 52, 44] (by decide))⟩, ⟨(m.upC 60 0 [61, 44, 28] (by decide)), (m.upC 60 0 [62, 52, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 62, 44] (by decide)), ⟨(m.upC 60 1 [61, 56, 44] (by decide)), (m.upC 60 1 [61, 52, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 44, 28] (by decide)), (m.upC 60 1 [62, 56, 44] (by decide))⟩, ⟨(m.upC 60 1 [62, 52, 44] (by decide)), (m.upC 60 1 [62, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)), ⟨(m.upC 60 1 [52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)), ⟨(m.upC 61 1 [57, 53, 45] (by decide)), (m.upC 61 1 [57, 53, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 46] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [58, 54, 46] (by decide)), ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)), ⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 47] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩⟩, ⟨⟨(m.conC 2 (by decide)), (m.bitC 0 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩⟩, ⟨⟨(m.conC 7 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.conC 6 (by decide)), ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨(m.bitC 3 2 (by decide)), ⟨(m.bitC 3 3 (by decide)), (m.bitC 3 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 5 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩, ⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 5 3 (by decide))⟩, ⟨(m.bitC 5 4 (by decide)), (m.bitC 5 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 0 (by decide)), ⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩⟩, ⟨⟨(m.bitC 7 0 (by decide)), (m.bitC 7 1 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), (m.bitC 9 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 (by decide)), ⟨(m.bitC 9 2 (by decide)), (m.bitC 9 3 (by decide))⟩⟩, ⟨⟨(m.bitC 9 4 (by decide)), (m.bitC 9 5 (by decide))⟩, ⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 10 2 (by decide)), ⟨(m.bitC 10 3 (by decide)), (m.bitC 10 4 (by decide))⟩⟩, ⟨(m.bitC 10 5 (by decide)), ⟨(m.bitC 13 1 (by decide)), (m.bitC 14 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 (by decide)), ⟨(m.bitC 17 1 (by decide)), (m.bitC 17 2 (by decide))⟩⟩, ⟨⟨(m.bitC 17 3 (by decide)), (m.bitC 17 4 (by decide))⟩, ⟨(m.bitC 17 5 (by decide)), (m.bitC 18 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 1 (by decide)), ⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩⟩, ⟨⟨(m.bitC 18 4 (by decide)), (m.bitC 18 5 (by decide))⟩, ⟨(m.bitC 19 0 (by decide)), (m.bitC 20 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 (by decide)), ⟨(m.bitC 20 2 (by decide)), (m.bitC 20 4 (by decide))⟩⟩, ⟨⟨(m.bitC 20 5 (by decide)), (m.bitC 24 0 (by decide))⟩, ⟨(m.bitC 24 1 (by decide)), (m.bitC 24 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.bitC 24 3 (by decide)), ⟨(m.bitC 24 5 (by decide)), (m.bitC 28 0 (by decide))⟩⟩, ⟨(m.bitC 31 1 (by decide)), ⟨(m.bitC 31 2 (by decide)), (m.bitC 33 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 (by decide)), ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩, ⟨⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩, ⟨(m.bitC 34 0 (by decide)), (m.bitC 34 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 2 (by decide)), ⟨(m.bitC 34 3 (by decide)), (m.bitC 34 4 (by decide))⟩⟩, ⟨⟨(m.bitC 34 5 (by decide)), (m.bitC 37 0 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 38 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 0 (by decide)), ⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩⟩, ⟨⟨(m.bitC 39 4 (by decide)), (m.bitC 39 5 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.bitC 43 0 (by decide)), ⟨(m.bitC 43 1 (by decide)), (m.bitC 43 2 (by decide))⟩⟩, ⟨(m.bitC 43 3 (by decide)), ⟨(m.bitC 44 0 (by decide)), (m.conC 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 0 (by decide)), ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 3 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 (by decide)), (m.bitC 48 1 (by decide))⟩, ⟨(m.bitC 48 2 (by decide)), (m.bitC 48 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 4 (by decide)), ⟨(m.bitC 48 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩, ⟨⟨(m.bitC 51 1 (by decide)), (m.bitC 51 2 (by decide))⟩, ⟨(m.bitC 51 3 (by decide)), (m.bitC 51 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 5 (by decide)), ⟨(m.bitC 53 0 (by decide)), (m.bitC 53 1 (by decide))⟩⟩, ⟨⟨(m.bitC 53 2 (by decide)), (m.bitC 53 4 (by decide))⟩, ⟨(m.bitC 53 5 (by decide)), (m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 54 1 (by decide)), ⟨(m.bitC 54 2 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨(m.bitC 54 5 (by decide)), ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 4 (by decide)), ⟨(m.bitC 57 0 (by decide)), (m.bitC 57 1 (by decide))⟩⟩, ⟨⟨(m.bitC 57 2 (by decide)), (m.bitC 57 3 (by decide))⟩, ⟨(m.bitC 57 4 (by decide)), (m.bitC 58 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 58 1 (by decide)), ⟨(m.bitC 58 2 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.bitC 58 3 (by decide)), (m.bitC 58 4 (by decide))⟩, ⟨(m.bitC 58 5 (by decide)), (m.bitC 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 (by decide)), ⟨(m.bitC 59 2 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 1 (by decide))⟩, ⟨(m.bitC 61 2 (by decide)), (m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 62 4 (by decide)), ⟨(m.poolC true [35] [16, 32] 0 1 (by decide)), (m.poolC true [55] [16, 32] 1 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 11] [32] 0 0 (by decide)), ⟨(m.poolC true [7, 11] [32] 0 1 (by decide)), (m.poolC true [7, 35] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 35] [16] 0 0 (by decide)), ⟨(m.poolC true [11, 35] [32] 0 0 (by decide)), (m.poolC true [11, 35] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 38] [32] 0 1 (by decide)), (m.poolC true [11, 47] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [11, 55] [32] 0 0 (by decide)), (m.poolC true [13, 35] [32] 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 35] [16] 0 0 (by decide)), ⟨(m.poolC true [14, 35] [32] 0 1 (by decide)), (m.poolC true [19, 22] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 22] [16] 1 0 (by decide)), (m.poolC true [19, 25] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 26] [16] 0 0 (by decide)), (m.poolC true [19, 26] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 35] [16] 0 0 (by decide)), ⟨(m.poolC true [19, 35] [16] 1 0 (by decide)), (m.poolC true [19, 35] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 35] [32] 0 1 (by decide)), (m.poolC true [19, 38] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [19, 42] [16] 1 0 (by decide)), (m.poolC true [19, 55] [16] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [19, 59] [16] 1 0 (by decide)), ⟨(m.poolC true [21, 25] [16] 1 0 (by decide)), (m.poolC true [21, 28] [16] 1 0 (by decide))⟩⟩, ⟨(m.poolC true [21, 35] [16] 0 0 (by decide)), ⟨(m.poolC true [21, 35] [16] 1 0 (by decide)), (m.poolC true [21, 35] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 26] [16] 0 0 (by decide)), ⟨(m.poolC true [22, 35] [16] 1 0 (by decide)), (m.poolC true [22, 35] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 26] [16] 1 0 (by decide)), (m.poolC true [25, 35] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 35] [16] 1 0 (by decide)), (m.poolC true [25, 35] [32] 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 55] [16] 0 0 (by decide)), ⟨(m.poolC true [25, 55] [32] 0 1 (by decide)), (m.poolC true [26, 35] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 35] [16] 1 0 (by decide)), (m.poolC true [26, 35] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [35, 37] [32] 0 1 (by decide)), (m.poolC true [35, 38] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 41] [16] 0 0 (by decide)), ⟨(m.poolC true [35, 41] [32] 0 1 (by decide)), (m.poolC true [35, 42] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 42] [32] 0 1 (by decide)), (m.poolC true [35, 47] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [35, 55] [16] 0 0 (by decide)), (m.poolC true [35, 55] [32] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [35, 55] [32] 0 1 (by decide)), ⟨(m.poolC true [35, 59] [16] 0 0 (by decide)), (m.poolC true [35, 59] [16] 1 0 (by decide))⟩⟩, ⟨(m.poolC true [35, 59] [32] 0 0 (by decide)), ⟨(m.poolC true [35, 59] [32] 0 1 (by decide)), (m.poolC true [35, 61] [16] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 61] [32] 0 1 (by decide)), ⟨(m.poolC true [35, 62] [32] 0 1 (by decide)), (m.poolC true [37, 59] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [38, 42] [32] 0 1 (by decide)), (m.poolC true [41, 55] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [41, 55] [32] 0 0 (by decide)), (m.poolC true [42, 47] [32] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [42, 55] [32] 0 0 (by decide)), ⟨(m.poolC true [42, 55] [32] 0 1 (by decide)), (m.poolC true [47, 55] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [47, 55] [32] 0 0 (by decide)), (m.poolC true [55, 59] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [55, 61] [16] 0 0 (by decide)), (m.poolC true [55, 61] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [59, 62] [32] 0 1 (by decide)), ⟨(m.poolC true [7, 11, 21] [] 0 0 (by decide)), (m.poolC true [7, 11, 22] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 11, 25] [] 0 0 (by decide)), (m.poolC true [7, 11, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 11, 41] [] 0 0 (by decide)), (m.poolC true [7, 11, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 19, 35] [] 0 0 (by decide)), ⟨(m.poolC true [7, 19, 55] [] 0 0 (by decide)), (m.poolC true [7, 22, 35] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 22, 38] [] 0 0 (by decide)), ⟨(m.poolC true [7, 25, 35] [] 0 0 (by decide)), (m.poolC true [7, 26, 35] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 26, 38] [] 0 0 (by decide)), ⟨(m.poolC true [7, 35, 47] [] 0 0 (by decide)), (m.poolC true [7, 35, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 35, 59] [] 0 0 (by decide)), (m.poolC true [7, 37, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 38, 42] [] 0 0 (by decide)), (m.poolC true [7, 41, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 42, 59] [] 0 0 (by decide)), (m.poolC true [7, 47, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 55, 61] [] 0 0 (by decide)), (m.poolC true [11, 13, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 19, 35] [] 0 0 (by decide)), (m.poolC true [11, 19, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 21, 35] [] 0 0 (by decide)), ⟨(m.poolC true [11, 22, 35] [] 0 0 (by decide)), (m.poolC true [11, 26, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 35, 41] [] 0 0 (by decide)), (m.poolC true [11, 35, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 35, 47] [] 0 0 (by decide)), (m.poolC true [11, 35, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.poolC true [11, 35, 59] [] 0 0 (by decide)), ⟨(m.poolC true [11, 35, 61] [] 0 0 (by decide)), (m.poolC true [11, 38, 42] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [11, 55, 59] [] 0 0 (by decide)), ⟨(m.poolC true [13, 19, 35] [] 0 0 (by decide)), (m.poolC true [13, 21, 35] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [13, 25, 35] [] 0 0 (by decide)), ⟨(m.poolC true [13, 35, 55] [] 0 0 (by decide)), (m.poolC true [13, 35, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 19, 35] [] 0 0 (by decide)), (m.poolC true [14, 21, 25] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 25, 35] [] 0 0 (by decide)), (m.poolC true [14, 35, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 35, 61] [] 0 0 (by decide)), ⟨(m.poolC true [19, 21, 35] [] 0 0 (by decide)), (m.poolC true [19, 21, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 22, 35] [] 0 0 (by decide)), (m.poolC true [19, 25, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 26, 35] [] 0 0 (by decide)), (m.poolC true [19, 28, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 35, 37] [] 0 0 (by decide)), ⟨(m.poolC true [19, 35, 38] [] 0 0 (by decide)), (m.poolC true [19, 35, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 35, 42] [] 0 0 (by decide)), (m.poolC true [19, 35, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 35, 55] [] 0 0 (by decide)), (m.poolC true [19, 35, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [19, 35, 61] [] 0 0 (by decide)), ⟨(m.poolC true [19, 35, 62] [] 0 0 (by decide)), (m.poolC true [19, 37, 38] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [19, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [19, 38, 59] [] 0 0 (by decide)), (m.poolC true [19, 38, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [19, 55, 61] [] 0 0 (by decide)), (m.poolC true [21, 25, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 35, 42] [] 0 0 (by decide)), (m.poolC true [21, 35, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 35, 55] [] 0 0 (by decide)), (m.poolC true [21, 35, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [22, 26, 35] [] 0 0 (by decide)), (m.poolC true [22, 26, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 35, 55] [] 0 0 (by decide)), (m.poolC true [22, 35, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 35, 62] [] 0 0 (by decide)), (m.poolC true [22, 38, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 55, 59] [] 0 0 (by decide)), ⟨(m.poolC true [25, 26, 35] [] 0 0 (by decide)), (m.poolC true [25, 35, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 35, 41] [] 0 0 (by decide)), (m.poolC true [25, 35, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 35, 55] [] 0 0 (by decide)), (m.poolC true [25, 35, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [25, 35, 61] [] 0 0 (by decide)), ⟨(m.poolC true [25, 38, 55] [] 0 0 (by decide)), (m.poolC true [25, 41, 47] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [25, 41, 59] [] 0 0 (by decide)), ⟨(m.poolC true [25, 55, 61] [] 0 0 (by decide)), (m.poolC true [26, 35, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [26, 35, 59] [] 0 0 (by decide)), ⟨(m.poolC true [26, 35, 61] [] 0 0 (by decide)), (m.poolC true [26, 37, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 41, 55] [] 0 0 (by decide)), (m.poolC true [26, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 55, 61] [] 0 0 (by decide)), (m.poolC true [35, 37, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 38, 42] [] 0 0 (by decide)), ⟨(m.poolC true [35, 38, 59] [] 0 0 (by decide)), (m.poolC true [35, 38, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 38, 62] [] 0 0 (by decide)), (m.poolC true [35, 41, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 41, 55] [] 0 0 (by decide)), (m.poolC true [35, 41, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 42, 59] [] 0 0 (by decide)), ⟨(m.poolC true [35, 42, 61] [] 0 0 (by decide)), (m.poolC true [35, 47, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 47, 61] [] 0 0 (by decide)), (m.poolC true [35, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 55, 61] [] 0 0 (by decide)), (m.poolC true [35, 59, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [37, 38, 59] [] 0 0 (by decide)), ⟨(m.poolC true [37, 55, 59] [] 0 0 (by decide)), (m.poolC true [38, 47, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [38, 55, 59] [] 0 0 (by decide)), (m.poolC true [41, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [41, 55, 59] [] 0 0 (by decide)), (m.poolC true [41, 55, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [42, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [47, 55, 59] [] 0 0 (by decide)), (m.poolC true [47, 55, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [3] [] 0 0 (by decide)), (m.poolC false [5] [] 0 0 (by decide))⟩, ⟨(m.poolC false [6] [] 0 0 (by decide)), (m.poolC false [9] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [10] [] 0 0 (by decide)), ⟨(m.poolC false [17] [] 0 0 (by decide)), (m.poolC false [18] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [20] [] 0 0 (by decide)), (m.poolC false [24] [] 0 0 (by decide))⟩, ⟨(m.poolC false [33] [] 0 0 (by decide)), (m.poolC false [34] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [39] [] 0 0 (by decide)), ⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [51] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [53] [] 0 0 (by decide)), (m.poolC false [54] [] 0 0 (by decide))⟩, ⟨(m.poolC false [57] [] 0 0 (by decide)), (m.poolC false [58] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
end Cert113356
namespace Q7.Orbit113356
open Cert113356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 31, 44, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit113356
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
namespace Packed113356
open Replay
def leaf (v : Nat) : Store := .tip (readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 58638879653990817760051331)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 7305658333200028598407) (leaf 1122313))) (.fork (.fork (leaf 13745036271623) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)) (.fork (leaf 92918464454791) (leaf 92919001325703))))) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7379454317793767399558) (.fork (leaf 7379454317793767399556) (leaf 1138699))) (.fork (leaf 8247209713667) (.fork (leaf 23640372502531) (leaf 14844413698051)))) (.fork (.fork (leaf 23640506720259) (.fork (leaf 78624544874627) (leaf 85221614641283))) (.fork (.fork (leaf 94017707663491) (leaf 111609893707907)) (.fork (leaf 85221748859011) (leaf 94017841881219))))) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 7453250302387237781643) (leaf 1155085))) (.fork (.fork (leaf 15944059559947) (leaf 42332338626571)) (.fork (leaf 24740957888523) (leaf 42333143932939)))) (.fork (.fork (leaf 42334217674763) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 81000834017453136398098436) (leaf 86321394720907)))) (.fork (.fork (leaf 95117487743115) (.fork (leaf 112709673787531) (leaf 95118293049483))) (.fork (.fork (leaf 112710479093899) (leaf 112711552835723)) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 7527046286980976582788) (.fork (leaf 1171471) (leaf 17043571204107))) (.fork (.fork (leaf 25839664226315) (leaf 43431850270731)) (.fork (leaf 25839664226311) (leaf 25840603766799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750411))) (.fork (leaf 43432789794827) (.fork (leaf 43433863536651) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044590043142)) (.fork (leaf 81605370723245044522893318) (leaf 87420906365067))))) (.fork (.fork (.fork (leaf 113809185431691) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 96217938911371) (leaf 113810124955787)) (.fork (leaf 113811198697611) (leaf 113811198828687)))) (.fork (.fork (leaf 6420178585566483398790) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574581174410) (leaf 7600842271574581174406)) (.fork (leaf 7600842271574514024582) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 9346855575561) (.fork (leaf 44531361898509) (leaf 44531361898505))) (.fork (leaf 44531361882121) (.fork (leaf 44533509398537) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 88520417992845) (leaf 114908697059469))) (.fork (.fork (leaf 88520417992841) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 88520417976457))))) (.fork (.fork (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 114910844559497))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 28038955950083) (leaf 28039090167811))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043))) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 98416425328771)))) (.fork (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116010490421379))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 29138736029715))))) (.fork (.fork (.fork (leaf 46730922074131) (.fork (leaf 29139004465171) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 83418980840616371656237060) (leaf 86321931657363)))))) (.fork (.fork (.fork (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 117110136348821) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074))))) (.fork (.fork (.fork (leaf 7822230218758660702340) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (leaf 47830433718291)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47830836371475)) (.fork (leaf 47832446984211) (leaf 47832447049751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (leaf 84023517546408279848181766) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))) (.fork (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782145171))))) (.fork (.fork (.fork (leaf 118209782145159) (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622))) (.fork (.fork (leaf 7896026205551489900690) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (.fork (leaf 48929945346057) (leaf 18143619751945)) (.fork (leaf 31337759285257) (leaf 48929945329673)))))) (.fork (.fork (.fork (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 88520954929289) (.fork (leaf 101715094462601) (leaf 119307280507017)))) (.fork (.fork (leaf 88520954912905) (.fork (leaf 119307817394325) (leaf 101715094446217))) (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 119307817394313) (leaf 119309428007049))))) (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 50029725442059)))) (.fork (.fork (leaf 50031738707979) (.fork (leaf 120407194837147) (leaf 120407060603027))) (.fork (.fork (leaf 120407060603019) (leaf 120409073885339)) (.fork (leaf 120407194820747) (leaf 120409073901723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120409073868947) (.fork (leaf 120409073868939) (leaf 6862900449933387776138))) (.fork (leaf 1286173) (.fork (leaf 33537050976269) (leaf 85837127663781805736280076)))) (.fork (.fork (leaf 88521223348365) (.fork (leaf 103914386137229) (leaf 121506572181645))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 86441664369572614550798358) (leaf 88521357582479))) (.fork (.fork (leaf 87421577519247) (leaf 105014031999119)) (.fork (leaf 122606218043535) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 106113677910173) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 29140078338053) (leaf 88253503491431971867082756)) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 88255274414894044227608580))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))))) (.fork (.fork (.fork (leaf 8412490009117514285188) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540203047) (leaf 88858040197222780681601030))) (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 6715398561535624495238))) (.fork (.fork (leaf 8486322024707362447522) (leaf 8486285992611741450374)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670))))) (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 97318121824421) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 101716168335497) (leaf 128105521160359)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128104447402121) (.fork (leaf 97318121808009) (leaf 128104984289445))) (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 128104447385737)))) (.fork (.fork (leaf 128104984289417) (.fork (leaf 128105521160329) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))))) (.fork (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 58827026571307) (leaf 32438613270539))) (.fork (.fork (leaf 58826892337163) (leaf 32438747488267)) (.fork (leaf 58827831861259) (leaf 90067113590792198824411146)))) (.fork (.fork (leaf 90068884532267570048622626) (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)) (.fork (leaf 96218878664843) (leaf 129204361732267)))))) (.fork (.fork (.fork (.fork (leaf 102815948431499) (.fork (leaf 129205167038635) (leaf 129204227498123))) (.fork (leaf 102816082649227) (.fork (leaf 129205167055019) (leaf 129205167022219)))) (.fork (.fork (leaf 6862972516324592599178) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 24741897609229) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 59926403964941) (.fork (leaf 59926403915789) (leaf 97318390292645))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 97318390243469))) (.fork (.fork (leaf 130304007577765) (leaf 130304007577741)) (.fork (leaf 103915460010125) (leaf 130304812884133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (.fork (leaf 61026049810471) (leaf 61026049810447)) (.fork (leaf 61026049777679) (leaf 97318524510375))))) (.fork (.fork (.fork (leaf 97318524477583) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 131403384971407)) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 35737416622097)))))) (.fork (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 32439150206995) (.fork (leaf 63225878454323) (leaf 63225475784723))) (.fork (.fork (leaf 32439284424723) (leaf 63225878437907)) (.fork (leaf 92484965266054652776169490) (leaf 92487031319406406334308386)))) (.fork (.fork (leaf 92487031301390908245950482) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (.fork (leaf 102816619602099) (leaf 100617462112403)) (.fork (leaf 133602945179827) (leaf 102816485367955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102816619585683) (.fork (leaf 133603213598867) (leaf 6863008549520194945170))) (.fork (leaf 8929061901273753084066) (.fork (leaf 8929043885775664726162) (leaf 8929061900174174208146)))) (.fork (.fork (leaf 8929061901273685835922) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (.fork (leaf 64324987412517) (leaf 64324987412501)) (.fork (leaf 64324987297813) (leaf 101716973740181))))) (.fork (.fork (.fork (leaf 134702591025331) (.fork (leaf 103915996995749) (leaf 103915996995733))) (.fork (.fork (leaf 134702859460787) (leaf 99517816152213)) (.fork (leaf 134702322573477) (leaf 134702322573461)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 134702591025317) (leaf 103915996881045))) (.fork (.fork (leaf 134702859460773) (leaf 134702859460757)) (.fork (leaf 134702322458773) (leaf 6936804533563976614036)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 30239992635415)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 65424633159703))) (.fork (.fork (leaf 101717107859607) (leaf 135802102669479)) (.fork (leaf 135802102669463) (leaf 105015642841255))))) (.fork (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375))) (.fork (.fork (leaf 135801968418983) (leaf 135801968418967)) (.fork (leaf 105015642742935) (leaf 135802505322663)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 33539064487979) (.fork (leaf 34638576115755) (leaf 32439015923739))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 103916399648939) (leaf 102816351084699)))) (.fork (.fork (leaf 138001260109995) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224227823600260169882) (leaf 35738221977645)) (.fork (leaf 68723839311901) (leaf 106115557187765)))))) (.fork (.fork (.fork (.fork (leaf 106115557187757) (.fork (leaf 106115557187741) (leaf 139101174472891))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 1564735) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 106115691405495))))) (.fork (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 64))) (.fork (.fork (leaf 192) (leaf 4362543137)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (.fork (leaf 77378373754336014710997152) (leaf 1597507))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 97926681115943860034904130)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 98531217821735768226848834) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768226848774)) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 118211393151111) (leaf 8486466157489772093634))) (.fork (.fork (leaf 7896134315035445444742) (leaf 8486430125394151096454)) (.fork (leaf 8486466154191170060422) (leaf 8486466157489704943750))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 48933703852103)))) (.fork (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 48933703852101) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 44535120437257) (.fork (leaf 57730333745221) (leaf 48933166948361))) (.fork (.fork (leaf 57729259970569) (leaf 57730333810761)) (.fork (leaf 48933703852041) (leaf 57729796874249)))) (.fork (.fork (leaf 57730333745161) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271)))))) (.fork (.fork (.fork (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (leaf 128106595147913) (.fork (leaf 119311039013061) (leaf 128107132035269)))) (.fork (.fork (leaf 114912455598217) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (.fork (leaf 128106595131529) (leaf 128107668971721)) (.fork (leaf 119311039013001) (leaf 128107132035209))))) (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 8560262142083443769540) (leaf 7969930299079227113608))) (.fork (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288)) (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 50033081294923) (.fork (leaf 50032947060747) (leaf 120410416455883))) (.fork (.fork (leaf 129207314784459) (leaf 120410282221707)) (.fork (leaf 129207314800843) (leaf 120410416439435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129207314768011) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59928820162573)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947084) (leaf 114912724082885))) (.fork (.fork (leaf 130306155323595) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 114912724033677))) (.fork (.fork (leaf 130306960662733) (leaf 130306155323533)) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 8707854109071898132676) (leaf 8117504253868195217548))) (.fork (.fork (leaf 8707800064226900869260) (leaf 8707854109071898132620)) (.fork (leaf 1695823) (leaf 61028331806791)))))) (.fork (.fork (.fork (.fork (leaf 44535523106831) (.fork (leaf 61028331806735) (leaf 43435743043599))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465358) (leaf 114912858300615)))) (.fork (.fork (leaf 131405666967751) (.fork (leaf 114912858267791) (leaf 131406606508239))) (.fork (.fork (leaf 131405666967695) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 8781650092566125297862))) (.fork (.fork (leaf 8191291231262545068174) (leaf 8781587041621250719886)) (.fork (leaf 8781650092566125297806) (leaf 8781650092566125265038)))) (.fork (.fork (leaf 8781650092016033906830) (.fork (leaf 1712209) (leaf 53331750412365))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (leaf 62128917192783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192781))) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298487312)) (.fork (leaf 101553901350691461298454544) (leaf 101553901350691461164236816))))) (.fork (.fork (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353681)))))) (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072))) (.fork (.fork (leaf 8855446076609906966672) (leaf 8855446076609906933904)) (.fork (leaf 8855446076609772716176) (leaf 50033618231379)))) (.fork (.fork (leaf 50033618214931) (.fork (leaf 120410953392339) (leaf 133605361361107))) (.fork (.fork (leaf 120410819158163) (leaf 133605361377491)) (.fork (leaf 120410953375891) (leaf 8929188018558074372242))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327403610181))) (.fork (.fork (leaf 48933972254741) (leaf 64327403610133)) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530437) (leaf 119311307530389))) (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 134704470319253) (leaf 134705007239381))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510599237781) (.fork (leaf 134704738771141) (leaf 119311307415701))) (.fork (leaf 134704738771093) (.fork (leaf 134705007206597) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 65426915254343) (leaf 48934106488855))) (.fork (.fork (leaf 65426915254295) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))) (.fork (.fork (leaf 122610110881991) (.fork (leaf 135804653084887) (leaf 122610110881943))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 135804250415255) (leaf 135804116164807)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 9076798002144061571270)))) (.fork (.fork (leaf 8191327264458147414166) (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734))) (.fork (.fork (leaf 9076798002144061472918) (leaf 9076798001593970114710)) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 103972048137830297584173080)) (.fork (leaf 103972048106303450790821912) (leaf 103972048137830297584074776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103972048137830297449857048) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 90) (leaf 218)))) (.fork (.fork (leaf 6376087635) (.fork (leaf 6376087627) (leaf 856691382891383663476418887706))) (.fork (.fork (leaf 14967087323) (leaf 14832853203)) (.fork (leaf 14832853147) (leaf 14967070931)))))) (.fork (.fork (.fork (.fork (leaf 14967070923) (.fork (leaf 14698569931) (leaf 16846119123))) (.fork (leaf 14698569883) (.fork (leaf 75566055071195379099320474) (leaf 1810525)))) (.fork (.fork (leaf 51133398294605) (.fork (leaf 68725718605909) (leaf 51133398294557))) (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 139103322218715) (leaf 123709890977949))))) (.fork (.fork (.fork (leaf 121510733455565) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766861) (leaf 121510733389981)) (.fork (leaf 139103053766813) (leaf 53332690034767)))) (.fork (.fork (leaf 69825498701915) (.fork (leaf 52232909938767) (leaf 69825364451415))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 122610245099727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612367))) (.fork (leaf 122610245034143) (.fork (leaf 140202699612319) (leaf 1843297)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 123710025179345))) (.fork (.fork (leaf 123709890961617) (leaf 141302345441489)) (.fork (leaf 123709622460577) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 73148646198864834995962018) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751456828358694338600))) (.fork (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)) (.fork (leaf 132506789404841) (leaf 136904835915945))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))))) (.fork (.fork (.fork (leaf 8855486620552901755048) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084387) (leaf 59930565173291)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 61030076801067) (leaf 67627146567723))) (.fork (.fork (leaf 58830516477995) (leaf 131407546245347)) (.fork (leaf 138004616012003) (leaf 130307900334283)))))) (.fork (.fork (.fork (.fork (leaf 130307900334251) (.fork (leaf 138004750229731) (leaf 131407411962027))) (.fork (leaf 138004481728683) (.fork (leaf 9224444023324234301610) (leaf 1941613)))) (.fork (.fork (leaf 68727060930667) (.fork (leaf 62129722712141) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478797) (leaf 68726792478765)) (.fork (leaf 59930564993069) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792233005))) (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956)) (.fork (leaf 110016382146554406048989228) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 110016824881924623227781164) (.fork (leaf 139104396091627) (leaf 132507057873101))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639757)) (.fork (leaf 139104127639725) (leaf 130307900154029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))) (.fork (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 62129856929839) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 69826438324303)) (.fork (leaf 69826438324271) (leaf 61030076637231)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 110621361578709332299202606) (leaf 110621361574202983892762670)))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 131407411798191))) (.fork (.fork (leaf 140203773255855) (leaf 9372026984762366017742)) (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (leaf 70926084202601)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 70926084186217) (leaf 62129722695761))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 132507192107241)) (.fork (leaf 132507192107217) (leaf 132507192107185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (leaf 141303419363537) (.fork (leaf 141303419347177) (leaf 132507057856721)))) (.fork (.fork (leaf 132507057856689) (.fork (leaf 132507057660081) (leaf 141303419314385))) (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))) (.fork (.fork (.fork (leaf 9445818463007429755056) (.fork (leaf 1990771) (leaf 65428794531939))) (.fork (.fork (leaf 64329148555315) (leaf 65428660183091)) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 133605898215603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 68727329415253) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (leaf 112434676557187076642734132))))) (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (.fork (leaf 134705544077493) (leaf 9298276040563618513108)) (.fork (leaf 9298276040563618513076) (leaf 9298276040563618382004))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9150688575524852891828) (.fork (leaf 9298262528114529304756) (leaf 9298276040562678857908))) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440148023) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213253971785714155574)) (.fork (leaf 113039213249465437307715638) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775308983)) (.fork (leaf 140204310421719) (leaf 140204310421687)))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 9372063017957968363734) (.fork (leaf 9372063017957968363702) (leaf 9372063017957968232630)))) (.fork (.fork (leaf 9150697582724241866934) (.fork (leaf 9372063017957162926262) (leaf 9372058511608756486326))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300021)) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 136905775456473))) (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 141303956283625) (leaf 141303956283609)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641))) (.fork (leaf 141303956185305) (.fork (leaf 136904835801273) (leaf 9445854497302812360888)))) (.fork (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 68727732002907)) (.fork (leaf 68727731871803) (leaf 69827243630683))))) (.fork (.fork (.fork (leaf 140204713140443) (.fork (leaf 139105067229403) (leaf 139105067163867))) (.fork (.fork (leaf 139105067032763) (leaf 140204578857179)) (.fork (leaf 140204578791643) (leaf 140204578660539)))) (.fork (.fork (leaf 138005018534075) (.fork (leaf 138004481663163) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672121417788)) (.fork (leaf 139105067245805) (leaf 141304224719085)))))) (.fork (.fork (.fork (.fork (leaf 141304224653533) (.fork (leaf 139104664527069) (leaf 139104664527037))) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69826975227967) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358887647) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204310388959) (.fork (leaf 140204310388927) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304359002305) (.fork (leaf 141304358969537) (leaf 141304358904033))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (leaf 3318163) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3211529))) (.fork (leaf 3227913) (.fork (leaf 3260681) (leaf 3293449)))) (.fork (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3244301) (leaf 3260685)) (.fork (leaf 3293453) (leaf 3326221))))) (.fork (.fork (.fork (leaf 3162383) (.fork (leaf 3211535) (leaf 3244303))) (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3178773)))) (.fork (.fork (leaf 3195157) (.fork (leaf 3227925) (leaf 3277077))) (.fork (.fork (leaf 3293461) (leaf 3326229)) (.fork (leaf 3162391) (leaf 3211543)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3227927) (.fork (leaf 3277079) (leaf 3293463))) (.fork (leaf 3326231) (.fork (leaf 3391773) (leaf 3490079)))) (.fork (.fork (leaf 3178789) (.fork (leaf 3195173) (leaf 3227941))) (.fork (.fork (leaf 3260709) (leaf 3309861)) (.fork (leaf 3326245) (leaf 3162407))))) (.fork (.fork (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3260711))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3375401) (leaf 3162411)))) (.fork (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3162419)) (.fork (leaf 3195187) (leaf 3227955)))))) (.fork (.fork (.fork (.fork (leaf 3277107) (.fork (leaf 3326259) (leaf 3359035))) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3178821)))) (.fork (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3260741))) (.fork (.fork (leaf 3293509) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3375437)) (.fork (leaf 3391821) (leaf 3490127)))) (.fork (.fork (leaf 3178833) (.fork (leaf 3211601) (leaf 3244369))) (.fork (.fork (leaf 3293521) (leaf 3342673)) (.fork (leaf 3424597) (leaf 3359063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3178841) (.fork (leaf 3211609) (leaf 3227993))) (.fork (leaf 3277145) (.fork (leaf 3359067) (leaf 3318163)))) (.fork (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3473761))) (.fork (.fork (leaf 3162467) (leaf 3195235)) (.fork (leaf 3228003) (leaf 3260771))))) (.fork (.fork (.fork (leaf 3309923) (.fork (leaf 3342691) (leaf 3178857))) (.fork (.fork (leaf 3211625) (leaf 3228009)) (.fork (leaf 3260777) (leaf 3309929)))) (.fork (.fork (leaf 3342697) (.fork (leaf 3178861) (leaf 3195245))) (.fork (.fork (leaf 3244397) (leaf 3309933)) (.fork (leaf 3342701) (leaf 3162479)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3285391))) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3506545) (.fork (leaf 3178869) (leaf 3195253))) (.fork (.fork (leaf 3228021) (leaf 3277173)) (.fork (leaf 3309941) (leaf 3162487))))) (.fork (.fork (.fork (leaf 3211639) (.fork (leaf 3228023) (leaf 3252619))) (.fork (.fork (leaf 3277175) (leaf 3309943)) (.fork (leaf 3342711) (leaf 3375481)))) (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3391869)) (.fork (leaf 3441021) (leaf 3359103))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3506559) (.fork (leaf 109964249595939) (leaf 131952334995523))) (.fork (leaf 684626312694005776) (.fork (leaf 878285499884830736) (leaf 900827137522073616)))) (.fork (.fork (leaf 900803493189935128) (.fork (leaf 900803493190197272) (leaf 900827138058944536))) (.fork (.fork (leaf 927848735823216664) (leaf 1008913529116033048)) (.fork (leaf 1080947480969371672) (leaf 900827138327379996))))) (.fork (.fork (.fork (leaf 900806791724818462) (.fork (leaf 900827138461597726) (leaf 783718697226534947))) (.fork (.fork (leaf 783718705078321192) (leaf 810740295393411107)) (.fork (leaf 819747494782369827) (leaf 819747502097350696)))) (.fork (.fork (leaf 900812289282998307) (.fork (leaf 900812295390167080) (leaf 900812289283219496))) (.fork (.fork (leaf 900827139132686376) (leaf 927848736896958504)) (.fork (leaf 963862690173468712) (leaf 1080956277062172707)))))) (.fork (.fork (.fork (.fork (leaf 1116985077504344104) (.fork (leaf 810742501865848876) (leaf 837764099630121004))) (.fork (leaf 900814488306286627) (.fork (leaf 900814494413422636) (leaf 900827139401121836)))) (.fork (.fork (leaf 819750793317302307) (.fork (leaf 900815593925050414) (leaf 900815587818102830))) (.fork (.fork (leaf 819754099167117364) (leaf 900818886352863267)) (.fork (leaf 900818892459933748) (leaf 900827139937992756))))) (.fork (.fork (.fork (leaf 1080962874132037667) (.fork (leaf 1080971125033140276) (leaf 900819985864507427))) (.fork (.fork (leaf 900819991971561526) (leaf 900827140072210486)) (.fork (leaf 918844288233209928) (leaf 927851487487967304)))) (.fork (.fork (leaf 954873077803057187) (.fork (leaf 954873085252239432) (leaf 963880277192015907))) (.fork (.fork (leaf 963880284506996808) (leaf 1008916280780783688)) (.fork (leaf 1080973869248479267) (leaf 1080973869248479299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1080973874818842696) (.fork (leaf 1117002666804314147) (leaf 1117002669690388552))) (.fork (leaf 1117002666804314179) (.fork (leaf 1117002671837872200) (leaf 1135017065582231587)))) (.fork (.fork (leaf 1135017070347386952) (.fork (leaf 1144024269602144328) (leaf 1117004870861127756))) (.fork (.fork (leaf 963883583041880142) (leaf 1080980466318344227)) (.fork (leaf 1080980466318344259) (leaf 1008923970718318659))))) (.fork (.fork (.fork (leaf 1080981565829988419) (.fork (leaf 1080981571400237142) (leaf 1080987063388209187))) (.fork (.fork (leaf 1080987063388209219) (leaf 1117024662070427760)) (.fork (leaf 1135039055815114787) (leaf 1135039055815114819)))) (.fork (.fork (leaf 1144050657881211000) (.fork (leaf 6346364587667236257808) (leaf 6420151563962208682000))) (.fork (.fork (leaf 6641512492847125954576) (leaf 7379382255796850196496)) (.fork (leaf 7822104113566684741648) (leaf 8855121781696298680336)))))) (.fork (.fork (.fork (.fork (leaf 7379454313390888255504) (.fork (leaf 8855193839290336739344) (leaf 7379481334988652527632))) (.fork (leaf 7600842263873569800208) (.fork (leaf 7379508356586416799760) (leaf 7379517363785671557136)))) (.fork (.fork (leaf 7600878292670588829712) (.fork (leaf 8265042144118633463824) (leaf 8855337954478412857360))) (.fork (.fork (leaf 9150485859658302554128) (leaf 7600977371862391160848)) (.fork (leaf 7896134284241535614992) (leaf 8855391997673941401616))))) (.fork (.fork (.fork (leaf 8855401004873196158992) (.fork (leaf 9150548910053085855760) (leaf 8855446040869469945872))) (.fork (.fork (leaf 9298239956233342550032) (leaf 8855139800492854706200)) (.fork (leaf 7379454317788934766616) (leaf 7600815246673852039192)))) (.fork (.fork (leaf 7379472332187444281368) (.fork (leaf 7379481339386699038744) (leaf 7379517368183718068248))) (.fork (.fork (leaf 7822320290746845429784) (leaf 7896107267041817853976)) (.fork (leaf 8265042148516679974936) (leaf 8855337958876459368472)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9150485864056349065240) (.fork (leaf 9298059816646293913624) (leaf 7896134288639582126104))) (.fork (leaf 9150666008041444212760) (.fork (leaf 7379454319987958022172) (leaf 7379472334386467536924)))) (.fork (.fork (leaf 7379508363183486566428) (.fork (leaf 8855337961075482624028) (leaf 9150485866255372320796))) (.fork (.fork (leaf 7379454321087469649950) (leaf 6641602572536254922782)) (.fork (leaf 7379508364282998194206) (leaf 8855337962174994251806))))) (.fork (.fork (.fork (leaf 9298059819944828796958) (.fork (leaf 7379472340983537303592) (leaf 9150359772062875484200))) (.fork (.fork (leaf 7379481348182792060968) (leaf 7379508369780556333096)) (.fork (leaf 7379517376979811090472) (leaf 8855274917277769089064)))) (.fork (.fork (leaf 7527172394363048755240) (.fork (leaf 7600959370658021179432) (leaf 7822320299542938452008))) (.fork (.fork (leaf 7896107275837910876200) (leaf 8265042157312772997160)) (.fork (leaf 8855337967672552390696) (leaf 9150485872852442087464)))))) (.fork (.fork (.fork (.fork (leaf 9298059825442386935848) (.fork (leaf 9371846801737359360040) (leaf 7600977385056530694184))) (.fork (leaf 8855355982071061905448) (.fork (leaf 9150512894450206359592) (leaf 9298086847040151207976)))) (.fork (.fork (leaf 8855446054063609479208) (.fork (leaf 9298239969427482083368) (leaf 7379508371979579588652))) (.fork (.fork (leaf 7896107278036934131756) (leaf 8265042159511796252716)) (.fork (leaf 8855337969871575646252) (leaf 9150485875051465343020))))) (.fork (.fork (.fork (leaf 9298239971626505338924) (.fork (leaf 7379517380278345973806) (leaf 8855256906177794457646))) (.fork (.fork (leaf 8855337970971087274030) (leaf 9298059828740921819182)) (.fork (leaf 9371846805035894243374) (leaf 8855364992568851546158)))) (.fork (.fork (leaf 9150666020136072118318) (.fork (leaf 7379517383576880857140) (leaf 7600959377255090946100))) (.fork (.fork (leaf 7822320306140008218676) (leaf 7896107282434980642868)) (.fork (leaf 8855337974269622157364) (leaf 9150485879449511854132))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9298059832039456702516) (.fork (leaf 8855364995867386429492) (leaf 8265096207105371308084))) (.fork (leaf 9150539922645040398388) (.fork (leaf 9298239976024551850036) (leaf 7896107283534492270646)))) (.fork (.fork (leaf 9150485880549023481910) (.fork (leaf 9298059833138968330294) (leaf 8855355989767643299894))) (.fork (.fork (leaf 8855392018564662329398) (leaf 9150666024534118629430)) (.fork (leaf 9298239977124063477814) (leaf 8855355999663247949896))))) (.fork (.fork (.fork (leaf 7896134315027861192776) (.fork (leaf 9150512912042392404040) (leaf 9298086864632337252424))) (.fork (.fork (leaf 9371873840927309676616) (leaf 7896161336625625464904)) (.fork (leaf 8855392028460266979400) (leaf 9150539933640156676168)))) (.fork (.fork (leaf 9150548940839411433544) (.fork (leaf 9298122893429356281928) (leaf 9150593976835685220424))) (.fork (.fork (leaf 9298167929425630068808) (leaf 9150666034429723279432)) (.fork (leaf 9298239987019668127816) (leaf 9372062992111659581512)))))) (.fork (.fork (.fork (.fork (leaf 9150512914241415659596) (.fork (leaf 9150666036628746534988) (leaf 9298167932724164952142))) (.fork (.fork (leaf 9150666037728258162766) (leaf 8265105231896812109908)) (.fork (leaf 9150666041026793046100) (leaf 9298239993616737894484)))) (.fork (.fork (leaf 8855446079352376918102) (.fork (leaf 9150666047623862812768) (leaf 9298240000213807661152))) (.fork (.fork (leaf 1114120) (leaf 1146892)) (.fork (leaf 1163278) (leaf 1212436))))) (.fork (.fork (.fork (leaf 1228822) (.fork (leaf 1343524) (leaf 1359910))) (.fork (.fork (leaf 1392682) (leaf 1458226)) (.fork (leaf 1605700) (leaf 1622086)))) (.fork (.fork (leaf 1704016) (.fork (leaf 1769560) (leaf 1900648))) (.fork (.fork (leaf 1933420) (leaf 1949806)) (.fork (leaf 1998964) (leaf 2015350))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem exactSeed (f : Nat → Bool) : Claims f s0 ↔ Cert113356.Roots f := Iff.rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem start {f : Nat → Bool} (c : Cert113356.Roots f) : Good f s0 := init ((exactSeed f).mpr c)
def a0 : List Nat := [1879214080,5100439553,9395406850,17985341443,17985406980,5100636165,2555188035206958122131335022598,36243146759,37316888584,39464372233,43759339530,52349274123,37316954124,39464437773,43759405070,52349339663,39464568848,52349470737,52349732882,52350257171,234555518615963271040206868,28589718407189,46181904451606,81366276540439,151735020718104,46182978193433,81367350282266,151736094459931,81369497765916,151738241943581,151742536910878,310099059050527,327691245094944,362875617183777,433244361361442,327692318836771,362876690925604,433245435103269,362878838409254,433247582586919,433251877554216,32987764983849,50579951028266,85764323117099,156133067294764,50581561641005,85765933729838,156134677907503,85768081213488,156136825391153,156141120358450,314497105627187,332089291671604,367273663760437,437642407938102,332090902284343,367275274373176,437644018550841,367277421856826,437646166034491,437650461001788,32988838856765,94561490012222,94562026883135,314498179500096,376070830655553,376071367526466,50583172646979,112155823802436,112156360673349,332092513290310,340888606312519,393665164445768,393665701316681,393666775058506,49665837140,47518353493,309513052259448694554757206,302264220284761723038926940,486041322948701,556412214872158,486039173892191,560811335452768,490439906396257,490439904823394,560810798057571,490437757339748,27652163685,30873389158,27114178663,27113130088,30873454697,27650001002,62014982251,62013933676,65237518445,63088724078,63087675503,292594584795459331124430960,230924556077169,230924555028594,222119872071795,230925093013620,230925091965045,226518455519350,543221297154167,512434433656952,543222907766905,525628573190266,525628572141691,543220759234684,543220758186109,508027796162686,525630184982655,521231599503488,525629646014593,543224518772866,538825933293699,543223979804804,560818852563077,552017925605510,565217435093127,3260986606606223496,4269863299399026825,292586910049096981746976906,2446447596985187087692897388683,87251126413,2892026210363397217009197516942,104966949010,290177471098002230509537428,477242004179095,3206888404357908633,35273255500558524156061,109799704734,555407291192741704581584957090048296224930,33945864616764679358628,2367219437570443992480469911724,33650770754780317518001,349686847080626,411258960840883,354085430528180,354085430397109,354083819522230,494823455623351,9933260984,10470131897,11543873722,13691357371,44297193660,44834064573,45907806398,48055290047,389274097977536,389273561106625,389273560320194,389272486578371,406868431505604,406868430981317,406867894634694,406867894110407,547606457125064,406864672884937,547606456731850,415663987787979,415661839780044,420063644977357,560802207467726,420062570711247,18524244176,19061115089,52888176850,53425047763,56646273236,455252849821909,455252310853846,2891954883740039947284109199576,23691528313909096198004120246946010,185446697376521520190168556165306452201,33650680682787769551082,3909460963891972333,10170054597210425396438627323282259497131346170,26449272380167453095670386950080763,288958951854499596549294332,288958656039788960440355073,34240201799234918549765,2446389568545791531298377500935,2446369012379098837631810373900,2446389568692824816607749179665,36454045306051040086291,296218852596222130827528470,1344958763000263912758990187596020272302512,19392330914899052602070902512257457,87335294625215271313040216556777570948941685688780,14452320355691009482321473432224959184895085018,1263279692931679363062721720146876398963164,27279004546013416323870058349424365921876032425490686809119780282445269503]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 2048 (Replay.Compact.unpack 512 2048 70340125238852658819303533228239830253327382429660489288237492286502630807258107041645308967888702097009984479032332387220301162000472419970446092985190672300413715185492309356411054508049539980382438739326798718511686351372546995535277580372635719175247405665752316520259681948309019345933309312582202293683458095503110340466609300613738861197541199917322619396209093927217592442224109506050687152961919551102970516000001732311549185489227728763789768158782542166151412104487931723746779826987868880644938721828887355199801745987478014030183363700605245662997150476048685972222946665451409985127456869109151522033457954627990359509701606384961046664992248215984085188646527485609316449157927566416173077643437473245015573723124427280014078915757254742815483105345525812724173401623626106866662434624270761757571307932515493123220233707959100984496678086775419936680249766798824316772970877171057803898123729473749482199105329555162163992562706180955265201571017044734331914116344259926528583487261222931645826746420949805247165115874305902291907353762223017829955045910763235537012701841918777265324132511169004933355690906301959415716400811547433049808161841234662113254252310060039949313385368299300596094557106171112671458718925080729977516767652052118994309951527480018258905747057096348357391655458435110339801866542901001339637163052570124143705656946811564872956101643430120117693837756478825187415946968333962403276967577915503296432271918667521867535797160072317410021241349374846057064306415105034793833042201549956446146908594727552216382335616586796510980886996541491247373380202556203927438995126352013698396695525035714202851337373280052922630490145553114624568040837819349483585237343434475196493175093845995214737890784843241006165340227897797741470020400880982576441689555552763156199424477976657036352186605032620595843225476074606374258397271078813776653997410086361240437337360442057149815389579627114958003014310982261951192482113801237645867405382603933010791755159730105765035890915852220161945497895073166974351340224779098495960364879786398587927074963920644185085881135084441639292065544117823343126691128927243748629212290163184779859628004130189038369719173028897867669034772504831212330459751360589919433146878440455933260081367864761337677921333613103711360866986958602932323749485339709103069769590821972960272119885340643642354222962520337602984965108889944625334986686646312641080092457780127829408875221336741327692379862663499493029699109364756355288830662198131836563424213592256792083519644937956659144882486301738675044628194519862823128583169710801555476306994382510480818786146595123400391913441343701908633843401646469079213652517458701235216175436609299544083707600290840112258350706568474004842670362630378808985024731526205172142861590155324941768699711062095770804546627736431111307059955257460396201924516359244423137659908065425806585465746115791094171307068386165205485437401454173585440525852329105600999027051047321439692557314392159121396856516486778146161048402414148358337223062468607594949563308537917548007777641154941466383242891775909693618649482890550031843183145677040568758200371186128238385347367122782180642619472886407303383046567846558740805617192642575887270158279476656689681065447362203987104622289279713716161832467581580655085039848521366614530661996647798991027013914719867818592016054897784664101511129595610066719496074423743942391831544401323954349259770623748702375179014056832865504843029046404524450005572347449037330167409113070942165907619176564764342796895040837689071241157071830087441239788227714572760974452176431447748531672676564994)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3228674574721333779561200159295,3228674574721477894751423498852,2149316603214059266042115557996,1355849129349626915031207873321827619277572,3565568351168081944859624344429,26288152167763954188042936883743600,2426638144113368356215053257587,2624733921311156845566351379319,103893207928,87787080569,6008065038544567989648897195354637207333956086201290263435,90989494826042521091568942964516559486521488575455,8311330979260804010671974355686047668889782862745397805963052249284230270045266418868691593726975]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 2560 (Replay.Compact.unpack 512 2560 149477280308604888474959386230565909175100038512367767574508860552491518142722127435489909091649475235038554344159749945983589652331544465800526085602863761993077190984888578572803181289988406355179301136331676357171683538033826629505747361126764668647235646412046563618627555926617937570348529246311837040950596504044863347795523737279635028279800227886231877352535599955431129137043208295054840405798631140584245355619158952056505445907825547065369609842250381560116581063789357160092462392757009645257731204345403000284094551190528075376616613927886857637953264068564596611563022878997007515435545032870120287275006785077325707677828489162207188650520322805774332226328898581018134507116961780110116987773396254698910771966906908068191856045336741603795658113144495016470172869166353222011974373626612735907275565553559748278621765417409087524301945625716398556222063088424145260574711875808309857422301474862262739955974579874073230415072789494045719117129991661005741221457370770191768973273053608023016684082382032142826556145153294298582235313884344252771640918703147546079252895494760959701880606341664022576857694954499830955204988660115227950458117668817013401792856957166689004775214838283326682485001178683222688948969405858069601081529675996967356868375421325113393065887641475506026281778002100763574925889860934330815252539429741784157777770182113785320263010182875230010834184923025938303605361533274704637752155462033128959521533780655124486295928559487057477228087942008695022898011544005716478354003752304024828431318233473652132781292810267919558269025684663834164977551087362056628614051236176770999304648401609831821030903041890880981521772460731322195511487748570999082063809628761184747534097099816934400633466369644241327189319672591674417664146089322974099906568183268933923755047731046021688695174880181119705858138429547782153440164519934714682013660858404750693233039936015680167346849447787486529307226070814991247093630309742981923895126056196960413695030333019114819304035739179985225064783837204290779041219072258708466518114703498385398525363625749359759844995115995936974469988807871930123632428804195575543453897517026311535159037137603579329648763531102669014746531479868074335322290158667594447427216800987522272087889874601464255952869324587817506855340359418135624021524278687204391052962565488600517008808517482420852659969175874094300830212340952501027603124954052796339962131736273756987247822687690146980155965899627397197882673085749122441756529221873300157341393119537846790949909768582735159372986958362022206752798172227475901666862577528312258022951132961711885983169665175425471382426500770273003222918829349083992999494935166630055033033201225915083339494537188087657968267815338583293462128664994092470414894315633479659300656)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [165508926922561879276270492348855913546,296896328600654,296221803859063737367563386,165508926922561879276270417574008884415,78660668612,78660275397,21419561603747154527073034465053900,30697994538735456488694,104970095863,1355849129349626915031208738149303571483985,184782569968251547751742806074083970392,296886930247002,1355849129349626915031208413753782905376122,109798788475,745385941614940332782131968561794124171462318831734147,2624733925738465556822110768519,2432174707228970378,2558147953983458699,1355849129349626915031208377724985886772734,2990702426494176767]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 3072 (Replay.Compact.unpack 512 3072 195947618115309628523181838893621461435853159325462677450505780599425384516980870935031356054992210399783065890335606640391539130933012459848366281447823017628939034507346576482651057352301347045524535257564529464498718536045294494785636876943234758804169484402736416058105251260476230423725351958821093974744927072723890277741090941577819169353484214709425547427202669916560137739415107143930918146173888004610201846578815899996460747584765691430976788071199018368044183535960266278478596769409871368519605206915083050185751486159621606185066433365899007898905083630144483601997803081146529231335825440312074930800609981571274613278820162547165485486965438986930961082369294369777974357206283947143098594403298906869742160891948078679346488844158077494775390757590428565732343287331229970328247877085590334904555218518692716769160449748936786780904001438858869573835305374744565572486941223686028212306534448037597686785544297731592587592478592324108221694281798027679452812669068116581581059099752422571285968230672266979168891492627068824917395467968825761699585943657214232474554193933347435614123625712032450966486353588294369585402488091086411132562704955992605555358691702766704371645243495277261042818426215339727999360478749587742329092258115797730035586607893445865850115949533314477375027677866205028431487400311065695438344533551729566623088690718547196594745561752140097498544692359024326098665208081919450706633645792188512617449620824042613421989747414486001912401073593042263956112013751551202855033116767559543103622287308822870342441527586565766281244431756470846726948694766672123702192453505599734440737279524898934456967172111631056161904366489612574182587912185819037179006672403489382041843300193031779756649534861707781586998564604326475117670976527538003510395836993813745833822630756248774237457893381988665597928531675251683809841552693566214349289665382519796605658202539688950935595846842341341917143494944828288489104057178451490966934133214579999081562466903094713232129866842970474786076987282498683164463688779099285755978800256067280683801426769468490955563657630089572681322482949074697060566443748580734079759948213165277217508459535432879641753889933414882627811493651281363416443236898028324580004485502079918048266074863920204873227917286660231183073166054082426955378341012844513244882893103873521669890379837468963343479221687276403376016506431253097805833209210102125032928236956869060882859412209109337832729273588879495929875475447860989010423063658199131625730128057999815196797058030358235820357930629961597370777194874404292975740829121746741168063846783599201609332373270291367529491546909955533741009624173217874081703039464675084072584383849778925842347592759569089445120461896967397525933968848894010215175452945201163088160457057315143777525501)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4413925702324850216,296213539663574369187302953,3116853785004445247,3260968975228046915,165508926922561879276270417574280597379,312272845377412,198074363019526883380413760126726803338,298631096209113188197928844,52347146125,394125314297037814887845779,745385941614940332782132424198693198258554203445399485,2446447602593573817230238617534,688487121766447405785041006340532637467708888069771206,100853783204677348055930888993755453357097778024394,34979134416093670936526,2347409980418512540864501387215,107114893305,1355849129349626915031207296797303642558460,311923081488068887469068285,23853153686845767434767815980584959]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 3584 (Replay.Compact.unpack 512 3584 3300972151196267795123066452748508375670062716037249518564862935861395819868578604087097118721051782832768234001187408126996966865493524621592924605043261835102901288487784922511659920779925678461184167979194260279676245289791394377639759128175581014807543948080246543360048434065022764554752483359599116336209057081987654207320481353413328318857585534692152664875817019307599440407029529880647148394181443806281749266875328816622086011050923426391261485086394770438477516319203611884515415800507327509958734270513944486762539561429508177189210707809799127983579227583439203990670512233296118633069088253024693055578774638480285897629663750109960219162330804088270630204398510333645366037770801670178118432502670316645014285627605267369694010686274463945268765111440217749240809141701902978791513518608649307643794141853478284964132322073170701319430779696171015630212817057984516958918451087063456350304367973246213506845806040496116669007477657915847347284537701342985480706998424368765535492505108281480829854175590486775183484455628834460965933370662102646088046932545612153281580508226830341159945478499056971632083133304684733073603855650499387438957304894366123632027971629976566141739685959560206639042882763361134176443816283486730917356441492841580065926880399679452756171653581291337670656079384415807543842928178256828875521004781246495817437214310429010120958960697303317696967288906912547772784567928393201251499158555863794202744725775298706493963155200352218894937910267418665717672444521935168782249465227772225095482524877763657869760702145127968661859781158607537982267296745664412144756713142510939997365650429743011751496799144908348254108247922415668963862707876263002307636374467353898294879879632528238022198483611979916256941316248569664708898397860070061368599591411980335136021102683170947195142658595443451633606586091798679784124556564606426834365103868304552904537768565056004528705562207244517682665041758750158555208707555921296232699017512206226111896005657019947323760727100187865792217761794965037514959529180408645215359513749503834669548941728193791470877654380314054823934326422118639628161580115966926656030991100265111743589987926688523540025675965051051809475543417296020961725735745639100458301447607485993595352071047832383814467120737495261727105836364487437210244820647402839452830096065199834031434073448061748642506532197742180508552763369768835055574847527560554641850648849123147015130303846496721874074953451381210615448965694568926440774233637935838052514760081881502776192720776636531541243769461973822154992527756315695607239180228406636595062993459216489140214716494225857012451552854143719452487348651414347317115621270758273505982875215983750704777369376243702847922216737456305126156019246408726657475199974189960935521750525789498519453260982657229020)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2446458477760267451725772951614,2317634130544311225575425871969,296213687507940869270999142,19878415495339391358145279480729706,3238555118360467493234254483640,11107116067632143687935650175849902407175803148,141776230648490414279977404590867516705595069698323,874092352644903282053586357767897284168202284457234826,1155413510153762635064541458302577831401330912782389648,11107116067632143687935650175363511430141874586,5203679487015066675142483110409682789838138210878170721865190724538803,2720497445578641889,5244119407015792634834483633040212235848593927511981580586846139912674,874092352644903282053586357799333930288872457550074357,32248315852054418266465348823611486026228481169405031129013895310196511231]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 4096 (Replay.Compact.unpack 512 4096 7387855574843024547295154854861239946999808677345169806221155310469127403350155291218030134613590103205439582318583811280735039156765292681568462072361787311249370406731559679706228880400713805967370735512747336839597303691319779101894365582315482577279625254491423485085567379863180465311912284537465052752244371989456789550157059581595539598608004521291919300740089737598906873467789578325610910589574720234621616238716449375766516123916147139781418267931040617981607726059957509353560618515352615192134156329935084515918146892452586106839866698108199737805999810441384151359589586992617979681443493073091243927809629197770442778486456865527185024622657268970630831749805037963909020400630894551745574172596850747439382731775347826391218931384826615725964034683370587277654691862962197768449852643199734686441944270276478089203030894167098402625166377343232048099950526008991972052149276478261448961754868935270510912912888558224830096439514806813890398801629770170247677601067279887764602665057241411814034916587347341444398842814410599492685209538114776034566847118742969841155501240861872438528119366713197596227708319911067213583735430148029239717601644587823371822905140036497248970519576776935053397587867047045780836061875505848197578652847349336307129558391035002194600661818326243173601406657112218825141366983822431948278739061580134208668314868138110433047637475927316358896349868909923580489856352923221974666542951731346565110571839584335712770532213393508612264350002086763038530251586773104286503119885159137142313239932608040656783663422445766007659009114174733611133059241567608489968463995620719798662346096736633382796239554375014790121561371934017877391745120364664557194854115222565884129693331452030893721696743387454816711115897235534003797727872092829451163140951211979027152716783752282146765160011511168364859538442626404404547780182244580998886362733018035755253954427576982924724645417078491819022422171498767298008594840893043235449779703617225378744482233196293969469695795063389042960399893248062557628665166355047882509652337392877256137553334428454591067163474974465861889915170849472288904975947114913301029448412088236557384678965886789155046415370311395462503755493265148470352570719979215345093536403428866950453016367321692802913662585576190038575628910136056334802587642983731077125747716289755987384363523305210681048363284536404246277323666822259865447293297777674191955755841187733399787755881387559124118071547521001430151361404687011624989014030080190881541486536519341973826480701646057774568243476419142603078212333778401026218029513196764483019295615503533993827953847321744689860807872074267766353926625367309482580042558030556966736194146882727620165595534707305903474800835130953091756573122826311312119810961777386022560541710845)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [394124871286929878497301034,308312980876996041423786539,11107116067632143687935650175363511430679794228,1775108241766910312234232387266286883770943,3765464539714753088,3729418118565925441,12252031338997525883699255844180554,1764138115328677732523982995327233860702803,286549069875300093470577237,2446465738990165726419318018646,20041447339853099782671899183616599,20041447339853099746568326782095960,2367227905069398514990589547097,1775077005395212779718905030972651456336488,29209056866622395376002743049392747,2060182498991431284111830258286,2446428252400897556985166369402,2446410118513603337547545776763,2347409974367349903759895564926,1921478809240039057486973637247,4449958893632819844,3565568351168081944859624346260,96915854005,653411937234085191091254871156250667848378,20203726430976791903841595919864744,296220476270087547799638955,1355849129349517931568197986903626184168392,745385207295528704017604308975541377268009950212494297,298636704595842725539156971,745385940365695650843383609297856048150638157665342456,225279077599015967644287220628291816052821911502083304179500935472838014637055]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 4608 (Replay.Compact.unpack 512 4608 837680038183455613808881851331362251970495467169741787677108628688145699073838115925044515915601653100619671191386245295058778602850039548991364964972940385004359162355897114368798516084791273609887455020032502714723460639545342506289649065904966171481495049864622069042920297209566455044581177083290500179424974269902452508810383459685308914008779913877257282678907803065035544604904496159265609497817496652827122750932310402104286729681553011694506693357907536094949313330253616832463588409251692157801064018419412428752160241134899335326961378211250944072833866794725009284409741272135084275435777619259796973652286101798814418818406045823668434288431344186205111022935776458487168757365326721749886605834392249482830404573084826837768840803931001864702866490872628902165219892856933367652473444567952942417453257289786784351650584897539966476428202090583086383086103292763561308845371002258541296079684407472080628350479717596707751776353961431174245171358277316948880864861692703266600452957556422371746754939533193183445741113159970991598456223979802100470196210934438687137968102084561658110083545738096302331897316728544870212348622326848254260954427573192509115439002718551764526674790796546730767617156900300405451523368517018867360026342942201415732917739263346101290913970581725481827710217830004645779115073652670362683406474346261307276010426262931177871839628130315098207151420778094328775421709293092931437496306417648335919583962951401267861599453936005946225710387042589645574862724948338507577325467802978912386301888376241836037526248674843593364253563237588741743534287624046929607369851026406956998892659694659963843438527128506673912750773828868230316342926031982976789223343011102580175839313747456650307337677511054054621772859828647332996425708150458222168732425701766918621520692469886894277995679327217409019150558051182177000304190370181268913276406275339710223357999064084168751860799510333961570587522038651342933563367154347863263693700607492619534383753711814120751169342100490416790142074674305758211981663751168383487502895132961322806557645108492608975335713219595709825009778706057950509323334677314261655206394723093414190663430341559566818984023534313547457207944544691601638444744495735268897324090799299549258605271071592537682028394926936953508674656518976847657465305262043672331636875061141410392319965728277894110303705583567971338373720953459720903589884578126119004068883314182932354011030344823266051065272639447375747087106862894122200784144230385946612864680216626561955996327649813763823037323720459055970246310530804161187762800218573763549015939851237121504983742722112607842655172754585034145739731306489961919768632206237617605955046836498919223722043349663072002013056903370136546737122287188966194717376256332750934091974941666171546258802826634871920750047198831813186972446212413384304282628187329877250180523609728430561894767628285159780594913289232821912176150693560304)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [162848928715105153209712740948711281752,50022003783348971160790816634459778594955121771276296303973505,4449958897927263362,39867843818911200687793319296858836133956969146794063045069562417219146940,409780254993194771749198446093410608909335933709548468183295530231,35273201455155111073082,409780254993194771749198446093409310676645632160998826305330025823,50022003783348971160790816634216389679711301203733985091589477,2101684931683417080534322957117435418973544,34978720148659898717548,11107116067632143687935659473585470874880120174,1268724212100627241182593802856002228622712,428833427985788,745385941614918544740790815414525599487897192823887233,3356919848904251570170899989594473605699239674266795076155702049478083,27499887402223628862828022918425486525661804798890173675018579854965806552,15118222980637809106475459109134012972605242880305130126905763927585979420739845658111]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 5120 (Replay.Compact.unpack 512 5120 162646864037820657828196167226991704284346745087027535969053299427118698391898049461994776508283825443031407611113501834377138234360759113990849965163013822407694251830295902974089767996949496721180212999172196056724250729024072199394518792772864036358660508199162887761791068633577160680029695822171276990815473759357956007910612934646271145615148074003427891588791969847747377804461141674982691171441852187746374378295992655931575527327036889437340021167144345621023432849291006984394137309991684933411457933593727212799189280988678433016303580582058972438803714843321927677299315046002809875481728423761852547970468187270020616209652006805777894375358252633932784809846700481409763090179267497771498469911824217287744063384807483137035160186722133172350775493881761174297596704408041044169964416984935992563759887017039570572644802549563727546782792473539039883089453593411970494312276881348781945548323062829256557266758050091697473005685676243197278301172334828500835361427654934766582638815068296976791893556654822371909852635362367556095345050034780003753383805656195194588895376588760357221516975246014136089790527926700158290462797296334594260464895358113136670990376921457178051363455662263272757467144045285566560293280098125939049459309463262834590443520047505944735479967110544160292867768096383150858021207986033997839583773872200838003740033029242317604385732005384303815942012109795531793816499574265492892876593898273652553829996784858908233416796119183346051046315128018260316020566928614455666716004848630354698037382547664949837022023876358924860602248821794516812326623213991077342967764114861212165083653021978803958478130366459631487010031325465902223941384272897311495697330686199802455147548631650477560530266401553213112808515828710731560808135021871618235869758967399423855951568550329443138392369573954649768927832884246288792449929684768042847938936470243481904178266483060915254843628988904360124449283597948245621289939091334380772891296129620496803024396564855703264704941655231248238092036389026626125002356223057529080671489296877541731180456294567948728168428279834031288538824590487738885282589714432047137305751270803248226019109636837042455500725308302546924834103989247360922318522172218602456114195388643632537008050916098955208945452304544607936263673294333182095631133766248271576594886125519484442907445282410587239639901807330320225473201530814799107870678944437273376628618288025403620494160176950700051112990654084356933946494550884641515188055281153768827590810584116379818553868121656814569003202773304615533863680666890026383452882580997038604152241660057403449054912371444435495809290948216971300462432088545394651787615800030341166604084362129414911581546210994051843112098397534371788342875643643210405754320999650013282787776794303111668613118348001887430082848855792393423299012)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [7945202269790382782062453120428562512889524926123755607569,19635739715776519719428851730814589,6106201633709591206151231658899890429886284617485228709502,298634195820623295871653626,6106201633709591206151227764350395294084154843682656491339,2446447595361855583809878300505,298629472877609305178838874,50022003783348971160812675797856950838764075079908545052022783]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 5632 (Replay.Compact.unpack 512 5632 9445539811036358888643827900655098082640195776135658583934527095731658213453169396113002329224476082702873555036539710380874831521415018445904077576165444453991338790703149856981537149836780491151604170969194653601776454220781878312012750543568070566385332874791006143977351039505170258765348918817896239881883435996720991437333824242174438872431220064501845308773278446268381418400223991617955246658932883850787838833120937603781988024569073717408593658330371193289970194239418607746853155138708060919171628066247177897781343736531295463557646617930407555140656399175771751464831525541486454260261662245189536876492420831838693872647641345928172617954116597846666459033363242276755640272115598612434276833613501789382537732453984632333168770446122403685510602299421331587537673451187607894266582636028955324803903164461294299203152946712226777818519556338685146388170104849714130561678115092470131455431022929796554037317652567284090604394282239090406405246196592817708791744739886140594186930093776463509893776577227912632091744034535170801714481016503579304141635310115808050104745314899873172180741557489331978699671578543400447864953805058417734886969374579687030472895876241371287824171793004131460893000610339161237772261851822038770145881727595106571267539426122439712100640477246726469147661166133826044007044079048051326121620413937471867571205735142222972557776169250577500824521087379569454703308102734269057381789374977605762646375211925544187307063927312932907342278562564965399472850379138863466439312528602817663351830416325111355897704692176103196624214226366062222261366181864841017522885217372026782467381183066367452593238659944973621355105425584526808029991158116800467560191825737893361854797709935208222551126754970660777678102801878368735202806756479411977084762382990912626828399698337663288314086043140603926751681258182030849926340826214098156355734947012941184600234561311998485883357069890038353283516476932936298393938322585782450259711924054368959560371958601505553893391089557342771328497167645532804914740078452265644954945882119724995449226546008626829659397865123147261067596204962592510851496343962682639246392569094529856057438726733626548717896719499720172558396584967281624705078695040875284387074755071032312191955904285757323896341482045184912496067230599162635686173080798355945266123720884475469370444918747606397074587171458930760424896783751303373981807655876951848738499176748265425618459540440464062896020656454991324953730009413619387905188587625726451739083893284430491204086903428216127162353163024983158649986234388416959738310087522097123086925167277891864329165467725076877757727087017031306148243719172544962414886610888633582956633613799463473477042133453342152549478871719603417985616189074187995741982968158192265178399119869)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1355849129349626915031208431834159897712755,533196511633732938046894106048859587523112959490753896442845403256,36750364228476966508666,141041554370489308574871083927358462447086693718149,969873323949021335700983046927314021914374644778997894,969873323949021335700983046927311660587018021880535175,969873323949021335700983046927314021770259456703142024,772325070634277850053227375458714460298294817242421385,874092352644903282053586357730419697217557131928082570,802256624166814741818038840832745412460513800340445323,790284002753799985112114254683133031595624447130933388,790284002753799985112114254683133031307394070979221645,790284002753799985112114254683133031595642039316977806,533193498575854106629370806009083630655604870247191005469754955919,826201866992844255229888013131970174190310098945513616,874092352644903282053586357730419697361672320003938449,874092352644903282053586357730420436096152785119385746,3842866919968007126437028173978,394125314297055407074154713,3950041966992561924690466908863275945202251300553898397434699273410860,327690167392584,790284002753799985112114254683135540929332004249704779,35273904087034317019476,7945202269790382782062453527285065064804640337305672948054,296211473375957356861102423,90989494826042521091568941755591190306629629581663,90989494826042521091568941755591280433597758380487,6106201633709591206152561860609799903311875721341466614271]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 6144 (Replay.Compact.unpack 512 6144 1441306709253655761031234341179652574573802473936903424837796864424743257812914733061663952637090435237757885714275403240162665389626351838240106608407879363769959787974840544099962619270404324195634068096612991798051523578329565166918876758019880238040743038334170831458509369953259349522812917053678991014159685206362029928604431626184474277882722612938539454862104362691620611371923515976503762121462916867536109421129016678552899462710711153861323579223658390945841080468494720901224797062725327478193862453769113201339698599498710479295134185353536452280829254669177896093504373747136685675980902181818027420763234643168652911214648440769685979183761607593603695061324970742837935663545057393614809917369021418454918828655748142917170633168010914671416562813454688938843234864463028172293365461421864796642593906776645139207090319600737944699641043553293298479548459905926784462820178309148428968303208586694211659332462350576371968037525601730789182677394536623702384019614354202502170188572270398804647340236019707482135269579452823936153265270530454850133733789224480034441923604890602678802435066416177045438250657728796584591784589798243168718392418288729785631154448323058753326639948780645603496557475982940565225810220957248982910144789758060171071155848118726575428023135111907999369831681719800837230887708785382761008148836932425199985919441463368843013990350608271202435014316792419481388746296621140685798451229691981053894717713384513407310916130822260162058241190683514134602845537529107229640726743186350263161520443180073506400097464813730086828345634975948620098613638256800222858185052306998166140834728322648817107010924322640843700333956867274955971886299139412587413378610329664860043841445142303820509019140575888331691240527222919326569375318985662045241364190241495905765452645609013372110262962820266674827100008464267732786436999691723789236687482005974023887433306046850089349390007751485525664266443204828637370380744300452007614422503252521530326394957202231562189928394852817364835602143392077860519432243293743496651117394727127799516811590515528253042932127933684766365960439081872887510382306380341948934663700538032562542714929329492942118658799134845624506296729190514113717710412162428014628597859732902856933038179444341646383090914141482161327381185576195689853630420951879865372283640749529213883695551707840900902257692838322235434608591162218937562900043209114976770232147647885129486438183973701026840188483244227892283930648153795183473940418550384652961270168298336835787752078840743051610975919257243955602716482894455824837415172530077709702808608550124840606127303364377135376041342518350381916773434143807990529555146038429358174372866824576676650958859594371178275347455301437921576369609030134586287955141804433106515422564445598503996692215678821346573522467267176603803252010655811392229835157323753580966285485705549684008850810450594637978472715497598726017991454324006454258764176458267081950826686205005554)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3565568351167541449123807009284,336094070185617725424179783,20041417542238428361253429279627945,50022003783348971160790816634216310451548786939378799361596169,20203726430976791903841621156109068,290177471098055007870098191,20203726430976791903841595922094864,77942601348194737954991312706310716806949686387546341800745831,275661653210383425504680809,275659882268902519476951915,288959099356385788574407534,275659882268902517329206129,11107116067632143687935661982955059882110295029,90989494826042521091588763302443121091778761104376,20041447339853099782671899183619066,6106201633709591206151227683200915988925957853878373587963,11107116067632143687938081457817695635156245503]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 6656 (Replay.Compact.unpack 512 6656 31295564357287822174141419126189869918606749137447603029827470742445824325814009691238016611444768673275233137662433732847105166990867172888970755903459794973136525114937705866086866829696006861407620003896296601995384524127183203119517528222766195458902239329542657050497496904604537193251001131538530292444067569276749224305572819577065861002214040023644005731067192887575086353210226322190891350690515610346046386291317952404670247658287396354905310984458301637170574272366034529382133698247730380795055657425739973805465381022175453942668783842571404308768131727310104698379833482639730033102499681281961142377893485666536928144511288740630892626181535390520224028181637593147352837729757378329356126894722023649882439486573081168758893229533251206304256656120541815926172366338312827613722930063180475015566084080218283364036388259782907486137160573121622905538236803509989176532294632692992590058951746080899729333167507180960157368485123924424511949358279151455260792209957281431292716087023998124653854177816210276171663686243016143518228433514777267781324026769598384454854174148258890682956762238292378597231124675164556178999848984528827960427061931020109877235307445361936587201803962755557027056871875546805731952549365943509703236053146343794498356338473675779672135530044232030558951152838726109525514844372679921809373055758577642048808940176818698942252137226420069608829134640044268655113121364780993410946834652288131205065521835254090496294348552982000974590000325205985049038093930140274947640104795161911820545052772081885042511943400379133728424649438390980641545312198725699081694377733816042835194437978652664464577863931497837458261070125764320602793153629908365720321278166820133331916571693152397745183466713423005287109980615909206056139858988566904156567466140818599401752003305398102952381059406359949159412665601676376681193676731444370337714370557387420610496527732957116538082770973290577960237944791535143698140263620812985943951991730905175170761792655612957596021361458947488714172274545076434376251723128695117319696669003823099176253421599188357648962564543775536840717696902384519487471831994342163269410432975240728711910666222150984583514939094840444426056470942581511075269960739280279904639091676203161574886888661731397347450568766281231877647980114912664514212617880804171484022676531342295787858636565113409038498211569434747540160887547701985718060709521382378573524868800412369481535692416056385620415543149615814740016727496868374882645462033009769971124885062279695983467783126132704958106765272279936727259889814405780594632193284438685234062619029454351953968787848908222087752400907301280338243858046925485453502531803470412378285268714006559803019006510700047393201847593406732498608543962029036339897129868003531718645698391601488074191576986986832727203499223556580)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [826201866992844255229888013222651565124487523772701708,53035061662180388684090900277132037288372015770827970836634656,19879019617334183865053014646758434,7945202269790382782062453121042653310433512061388240002267,802256624166814741818038840952433495820939778928745784,203121971404318632514723147,20203726430976791903841620887674241,35273183436326610247047,20203726430976791903841595921997192,20203726430976791903841595921898889,969873323949021335700983047008321644531816287160147342,246646252515617659527765391,4486128453374713239,2860753051596258307711541900728567829957499932893739122037579164894525462637911482,1355849129349626915031206738205796595834335,11107116067632143687935650175363500435832020474,141776765937165215209445364419079915726618588585471]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 7168 (Replay.Compact.unpack 512 7168 520460259041931765143504398535260134430158060728616309078186429125335811367878007161834156669387544833504896461316458469579300795246020999440809725484383739988538268039673714328857819142081707288764080834202956302550959258990459014721676301114892677899130621905516396151099255788274264676427153723463996802378535623488944375645539210810830666217060075332279636627188214079366518859073677340957375898576676303979306918180310294934900136084285509907558858205932637582215375725135268052531202202255261864738131965145510598221515444090843472009768820149416347821631434300733848655807306600603932423084505376695884857917980151788043913227654824868400044938844243222488485977385352545094823078374807600971689756798942712665710257983855617513249331295903346619962982461378446023218749813880341522990936095819252196231973033743399571679574855121134254215599402625849268477470774306965334850636040416948609195362272171551666685403487708471228297394938201075076883992154258236176967445850436873946972034806748776918333086505625467444662142760371952987906284290216503269786631483651133533449913702668128414959266843977349662731641372300486842207053302136419173873361949180972500132989639825716944458604691788921879515985074203269000045920796689527357005001484077410197531223942572206042244110018558333908028264712405776291935311144530581448815655882045964660996882660151416141870453491267124164743070388479229677102377973411527878303146812853996762309126648293004307348564571395585743583574725553434742392597788366178037258104515366655430037244548774899676952104733646439151721631201094074502684382669502608504193274055054003640928068519587281333343969560890265283842955757181484075470511083701334735578682394240979424402709688345153486719866729690707938035056660948561971177056898953529526688000487017173503579001707519077805416005141481831065778803776207645606013692621151727461249458164237338313490546418045247921636152486738935182792406488144710031608962507892856760140699118868148020717777613534798695890036910396165512578824376759351838406603376252000130342387375778207966993446754080665608353976358636070435490122064175552330064891870654180968597930801873223880993962677153616072283434306292669848303554195006031949043666894075285819511558920441367824639560534661802702826114042316748388074189149858881394802868974588900619274068703100991628185101634847475089025119083542124891955043787888333646679657842213488430037285843926195934722889378025949869927908777380322237212702255948169932044520395312388943360859697288191671702180940177854152882924847243712954990969921610783589820543469115183391826679877755645201888330376247329654586170508128873867357747739096033354431944728807502382963820827195964015329458407151178192807317260251131058234406049317604172073266235895178320237315775299893774398782186863945957648639783669234612313793008)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [165508926922561879276270353784887287323,165508926922561879276270597894185393735,165508926922561879276270353802337689160,165508926922561879276270353801798721097,14452238737777193422630176647414476003799637579,14541441718571315915196319520505073850552360525,14541441718571315915196319520505073848404876880,14541441718571315915196319520505038664032788051,94277962723910870367825607355799528520942868438612,1077626916666154146054304322290745983684255933529333333,1355849129349626915031206738295967286009430,96470215179907224745131134604874061132419509198423,96470215179907224745131134604873772902043357486680,1355849129349626915031946806070636094758490,65087096994122815750655615967905716632764266387596558284791388,1355849129349626915031946806114616559869533,1355849129349626915031208738149304108392030,1355849129349626915031946806114635887222367,1355849129349626915031946806097040479952481,1355849129349626915031946806097024373825122,1355849129349626915031208738175692387458659,11107116067632143687940499309853439581131972198,11107116067632143687940499309709324393056116328,1355849129349626915031208594056124518702697,11107116067632143687940499309853465985517166187,1355849129349626915031208594034116032536172,119123490558536219977288249511977619062124907568750,165508926922561879276270353776564739695,165508926922561879276270353778175352432,1355849129349626915031206738313561619799665,1355849129349626915031207585113450292256370,131546254475848894944298665358244370967183435767411,745385941614940332782132295452929113047382183064641144,119123490558536219977288249511977619062127055314553,745385941614940332782131681356077051354272604165971579,969873323949021335700983047002277015433778327806189180,24178999392032090256398164077977271,20203726430976791903841603170934465,96470215179907224745131134613139391614668313370317,2367227905069344430014156185349,14496840228174254668913248085058664220364808097,1155448955850750064642814132320042134355782333865893830,7945202269790382782062453121032721984825431950096369622995,77942601348194737954991312706229002788300101304813432754118655]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 7680 (Replay.Compact.unpack 512 7680 330954229730969273832518637054616024874540144480529749340607283146908068089401383240432019092581284910102587541256406787050449527970151689637158036977577472748783858734383741797779627169497268309757117630214561337766297111580445494014987011421454464606807092979406567093175397339534099767358215433974980859073674736682674747585842419477037075740071121122299909177680962146462374775234478898757109768603285406844784144503387944169726767952989315291754736343691586506646566107097947654243524370627617919349562398625924170986899089172094311121820416501673605779729577419959426802095088221514798391424699553631474428958181653934432912651072934842463969504636802201579327277160616064979099355417469826911135484310242662589868508425209498107010979381159788197926101753879192286559595959054675615115614589534613395880574815106657000559833789026031949188416671925282789853868530458161001801570516007561779820207883850676336011448838841354651457966422409840502858255642808943233730469709128169903957568063946823486176643623635171500282497267153452165174629189747787074015566846651647689710978534926457249672548236743163351220673676478745522599984740188616714547261463419788251934399953782049977046101515524238647909311306980390504775142482756724919432663380294210148703124780537171877722390779473751265467490836802433387848031366316742726952520358642921989573279398281540114448719323180588093188052871564787542280379730755211402449490945962821478876602703382266613055180085673523423704095397591127276726577672102337862510006220558455528635188084816134840073364016405915019814174324062542579631099507889571607091414795001618919889761764067829118930228245568564255458183537872153142978164640878768121369578868001544257342833954793369714796577085408416547233811031819441516290546080424459165567890028719299682703184742856658337911579382473519657501307317457766514686999518643864090879195078141594585312488397383074651022033370079048686443731592059610147816450520010026861242927867309915396910989198226290318438644448481645732381849366108745431459312405368512316285361256030963394457575155780627436236932453183811207094910238479420150883564251208699394515704490056350049551679363266409565189435595713080330334624772875276147893406931253228096196059919646929893071304378067744755017605672124876228666806704517611468209881084677856106460777750956929762519653613089953153459982164936706509322798626331346051131066787763986414510096297878645779059118678149558778472717228410326385241588569732348032234937765052310002824677945955450757704977035795788696022889265830530671125713718563753963564327508886877529979944263848886817176930183688698847266911812077319635350483664510326995596709176894624549623454206405609095424252356746487850742561226439221124907086771487293192614035622661292887076325933220684707112275081430642368889821787916553966120578865734805324193679175697608915041058589841466085150974985601084128713410190764639942815542547399400380112427460465479660684473889)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [165508926922561879276270487943022551233,11776149313953518645645890454696505481206472898,772325070634277850053227425123819888495349899786002878,165508926922561879276270487943024681461,739396707235820108767597477628793455444786940474696191]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 8192 (Replay.Compact.unpack 512 8192 130654973778931396867064722532336768105220062815323341862287693641854875446334346536793982834420955680415559461686425016649239462026609787947233971168666554381787066234078349274827227973039963733715560215074582041266560947072257941415614651174912927874143301365095853150561142029052243908438363117473691589205816834913624640438202524242242707423092889861320674881577770004695146835614785572383686017942243538739482923890964970438019258596455570238808327839883203987072535165754917219730294724198180685382997670827218483832626134738127088406263211048244160027038720964141461034974010447242539323464025684483797829379003359558126353908005472272948539258085247048271508408604456811329850922648541719451981527478472122256398528041092836998080903108847078958741792609868845183638317866351547055130513572075380302800782670034647534454602047061643595508100557364584458124762975763171820315599853830413838653278672059284646272780185141024759901011579186215922672245801088991272836841824966121694780409615027332147375394272302852241084588342681419232789570092942288131123323939582784852176177298219262268487657076035063987503874696330054222849157227846911366697246708173073280502181250708620331715744968614870327640328010425218187343979174136199928382858297043346519625346099947480238927053182856826405306950236791924708976689704309691032528469074624339928617293617686891641688162928411469726212859907832748713529903952405893829770737637352092661423192115605530096149998595243612620099103868575674108723072602388830074587462838282027581566687549532546598070330644009158597157634279308297935008089390419458365280620266312176542074700744325994817430429155668147684696397997208428314396228680678832039067206426718204207239850214403577489407422594315884914891366476785174010133077509864590718584852270471653424300959168323855498385735515762054829026818369645989635603585867042197184540383589515986820818606013204049933752637837451207023285384048314980543689986984034427131025719867214202541714815797993717873030943244766906401590666619362176290933770049692672879185338179641661904034084045528381853758361873399864849340801335760906839570060624144779065380206873113476848991746836235588049107913012828473154673568556352594887182146978029723063627257871167349043597251410313383593826832262964810196293003023270467637586944407936357410813384677492983959067183548446525206058612622199261783119958911701272424561096321781648702730904197579014805567480365685016706772318972692927874050044132161764565087193963416508892989868203503966618739106146340843906402377067325398891622559328068013169231637510025557970731492490129285697302389527506748280893114122897506172333774825825200866535911387213375369355809373818493399362539553098113173129975778096275514452150319325889139273200936307114364990053591307357147094762068780810060)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2466275199093846667949413573479]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 360 s13 8704 (Replay.Compact.unpack 360 8704 119916847582766117577790264032990525634924831849319716192472199280525890544925940329529386965387584718040141630835108234233046053210151049963321100360367588919191253634871772013616222199556584936564394492247442515612282661438691013952474738225290684528285404537916416417618557305439036027341207522800396132124192985623204718003862003575946087791197412891104167383972382992701616340738176780355107356103723508830422540803757378466955898429781121066481347159356493856868734277435258677222881978151306884279345957723201754167118158837214420168587429028466332498741296779186302161334162109863809253996486581076767955763318799814387616798357680098814803071988232542895784911605557155655565046693202469543247820651353095850000763936878475172082724780701544161495909025973294292092426198942034940954185722722576310360914351871225703841947636756292975028711012347670811899616026484752714130598147635796139233906237302560413866754330766927258349300417617789634936675634047600683909554446932074699474984760926983044050628606541005367718319173248630205774534896022227904040703995718708412506717095257379247013327337033438055919746165169096671364349522455777969140695510541924072924791280324375299476875374577874879755713679644899364549827770372111475997379479601040037860634641172787983421455072844393865337931337302174213819253818813481597541969387190675870946689954891171291385387489064522702753286917780424487167640690605455072409957529500286460711899352894735016343458515378572866825241272024801301693872154703785157375708707282043319189486184187903246519795454746812932751914971973191388213481892386176707168669755366352311640254205654283900603334074127016806255875316131003805768486816757640423383889138534093853909890194031738390694959414561077169811131044973798264180429831731331106306413715055030008751827168765593794312289407714650780214250855947888134696985602442266806170298232351591732138766531353696301604926230867909278000141668243735908)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert113356.Roots f) : Sat f 1188425938305707434096202196109446959022552215459912376962386764591217508352 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 9063
  rw [show get s14 9063 = 1188425938305707434096202196109446959022552215459912376962386764591217508352 by decide +kernel] at h
  exact h
end Packed113356
open Q7.Orbit113356
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed113356.last (assign z) (Cert113356.linkRoots (h.model cut))
  have bit0 : assign z 55 = false := by
    have eq : assign z 55 = true ↔ Seen z 54 0 := cell (x:=54) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 53 = false := by
    have eq : assign z 53 = true ↔ Seen z 52 0 := cell (x:=52) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 119 = true := by
    have eq : assign z 119 = true ↔ Seen z 54 1 := cell (x:=54) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 118 = true := by
    have eq : assign z 118 = true ↔ Seen z 53 1 := cell (x:=53) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 114 = false := by
    have eq : assign z 114 = true ↔ Seen z 49 1 := cell (x:=49) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 122 = true := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 123 = true := by
    have eq : assign z 123 = true ↔ Seen z 58 1 := cell (x:=58) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (1188425938305707434096202196109446959022552215459912376962386764591217508352 : Nat).testBit i → i=106 ∨ i=228 ∨ i=237 ∨ i=239 ∨ i=245 ∨ i=247 ∨ i=249 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1188425938305707434096202196109446959022552215459912376962386764591217508352 : Nat) < 2^k := lt_of_lt_of_le (show (1188425938305707434096202196109446959022552215459912376962386764591217508352 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1188425938305707434096202196109446959022552215459912376962386764591217508352 : Nat).testBit i.val → i.val=106 ∨ i.val=228 ∨ i.val=237 ∨ i.val=239 ∨ i.val=245 ∨ i.val=247 ∨ i.val=249 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
