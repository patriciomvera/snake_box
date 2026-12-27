import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit112256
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
def fstPort (b : Bool) : Nat := if b then 0 else 19
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [3,17,18,23,27,51]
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
    (degree : ∀ p ∈ [0,19,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112256
namespace Q7.Orbit112256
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
    (ports : Ports p a b c d e len = [0,19,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit112256
namespace Cert112256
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
end Cert112256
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
namespace Cert112256
open Q7.Orbit112256
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,19,44,48]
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
  if b then [7,11,13,14,21,22,25,26,28,31,35,37,38,41,42,47,55,59,61,62]
  else [5,6,9,10,15,20,24,29,30,33,34,39,43,53,54,57,58,63]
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
end Cert112256
namespace Q7.Orbit112256
open Cert112256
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
end Q7.Orbit112256
namespace Q7.Orbit112256
open Cert112256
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
end Q7.Orbit112256
namespace Q7.Orbit112256
open Cert112256
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 19 44 48 = [1,1,2,2,5,6] := by decide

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
end Q7.Orbit112256
namespace Q7.Orbit112256
open Cert112256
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 19, 44, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit112256
namespace Cert112256
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 2348900355) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))))))
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 4] (by decide))⟩, ⟨(m.upC 0 1 [1, 8] (by decide)), ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩⟩
def trieLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 37934023614467)))) (.fork (.fork (leaf 81922811273347) (leaf 90719709601923)) (.fork (leaf 1105927) (.fork (leaf 39033669476355) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 22541666230281)))) (.fork (.fork (leaf 40134926082057) (leaf 92918464454791)) (.fork (leaf 110512261111943) (.fork (leaf 110512261111941) (leaf 110512261177481))))))
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkLLLLLL m, linkLLLLLR m⟩
def trieLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 8247209713667) (.fork (leaf 23640372502531) (leaf 23640506720259)))) (.fork (.fork (leaf 85221748859011) (leaf 94017841881219)) (.fork (leaf 111610027925635) (.fork (leaf 94018647187587) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))))))
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 6, 0] (by decide)), ⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [6, 0, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 36] (by decide)), ⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 0 [7, 13, 21] (by decide)), ⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
def trieLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000834017453136398098436) (leaf 1171471)) (.fork (leaf 43431850270731) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536651)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)) (.fork (leaf 81605370723245044590043142) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))))
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 5 0 [7, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [7, 4, 38] (by decide)), ⟨(m.upC 6 0 [7, 14, 22] (by decide)), (m.upC 6 0 [7, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [7, 22, 38] (by decide)), (m.upC 6 0 [4, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 2, 14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩⟩
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkLLLLRL m, linkLLLLRR m⟩
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkLLLLL m, linkLLLLR m⟩
def trieLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113810124955787) (leaf 113811198828687)) (.fork (leaf 6420178585566483398790) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574581174410) (leaf 7600842271574581174406)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 18143082831885))))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 44532435656719)) (.fork (leaf 44532435656717) (.fork (leaf 82209907429036952849072136) (leaf 88520417992841)))) (.fork (.fork (leaf 114908697059465) (leaf 97317584773263)) (.fork (leaf 114909770817679) (.fork (leaf 114910844559503) (leaf 114909770817673))))))
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨(m.upC 6 1 [4, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 5, 39] (by decide)), (m.upC 7 0 [6, 15, 39] (by decide))⟩, ⟨(m.upC 7 0 [5, 15, 39] (by decide)), ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.upC 7 1 [6, 3, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 15, 39] (by decide)), ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [3, 15, 39] (by decide))⟩⟩⟩⟩⟩
def trieLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114910844690577) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 98416425328771) (leaf 116008611373187)))) (.fork (.fork (leaf 98416693764227) (leaf 116010490421379)) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074))))))
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)), ⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 0, 24] (by decide)), (m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [0, 24, 40] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩⟩
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkLLLRLL m, linkLLLRLR m⟩
def trieLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 7822230220957885309060)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 6715326495144419672198)) (.fork (leaf 7895918115861830975622) (.fork (leaf 7896026205551489900690) (leaf 7896026202252887867526))))) (.fork (.fork (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 120407194837147)) (.fork (leaf 120407060603019) (.fork (leaf 120409073885339) (leaf 120407194820747))))))
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 26] (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 12 1 [13, 14, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 4, 44] (by decide)), ⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 4, 44] (by decide))⟩⟩⟩⟩⟩
def trieLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 1286173)) (.fork (leaf 33537319477261) (.fork (leaf 121506840682645) (leaf 8117414157133615939724)))) (.fork (.fork (leaf 1302559) (leaf 34636831121423)) (.fork (leaf 34636696870927) (.fork (leaf 52231030431759) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 88521357582479) (leaf 105014166282391)) (.fork (leaf 122606352326807) (.fork (leaf 105014166282383) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 105014031999119)) (.fork (leaf 122606218043535) (.fork (leaf 8191210140627843104910) (leaf 1318945))))))
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [15, 5, 29] (by decide)), ⟨(m.upC 13 1 [15, 9, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 6, 30] (by decide)), ⟨(m.upC 14 0 [6, 30, 46] (by decide)), (m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)), (m.upC 14 1 [15, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 46] (by decide)), ⟨(m.upC 14 1 [15, 6, 30] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [10, 6, 46] (by decide)), ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩⟩⟩
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkLLLRRL m, linkLLLRRR m⟩
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkLLLRL m, linkLLLRR m⟩
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkLLLL m, linkLLLR m⟩
def trieLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 87046201075363972919820304))))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 8264866511433774596240) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624741008))))))
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 7, 47] (by decide)), ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 47] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), ⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩⟩
def trieLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265006124671490523280) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 8412526040113556504708) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 8486322024707295297670)) (.fork (leaf 40) (.fork (leaf 168) (leaf 3825606697)))) (.fork (.fork (leaf 3288670217) (leaf 7046832169)) (.fork (leaf 7046897705) (.fork (leaf 12416524455) (leaf 15637749927))))))
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.pinC 19 0 (by decide)), ⟨(m.pinC 19 1 (by decide)), (m.upC 19 0 [23, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [23, 3] (by decide)), (m.upC 19 0 [23, 51] (by decide))⟩, ⟨(m.upC 19 0 [27, 51] (by decide)), ⟨(m.upC 19 1 [18, 27] (by decide)), (m.upC 19 1 [18, 51] (by decide))⟩⟩⟩⟩⟩
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkLLRLLL m, linkLLRLLR m⟩
def trieLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11879653541) (leaf 12416524453)) (.fork (leaf 11342749833) (.fork (leaf 15637749925) (leaf 12416589993)))) (.fork (.fork (leaf 11879653513) (leaf 15637815465)) (.fork (leaf 12416524425) (.fork (leaf 15637881001) (leaf 15637749897))))) (.fork (.fork (.fork (leaf 70124486732194071539122312) (leaf 1400875)) (.fork (leaf 58827026571307) (.fork (leaf 58827831894059) (leaf 90067113590792198824411146)))) (.fork (.fork (leaf 90068884532267570048622626) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643))))))
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 19 1 [17, 23] (by decide)), (m.upC 19 1 [17, 27] (by decide))⟩, ⟨(m.upC 19 1 [17, 3] (by decide)), ⟨(m.upC 19 1 [17, 51] (by decide)), (m.upC 19 1 [23, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [23, 3] (by decide)), (m.upC 19 1 [23, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3] (by decide)), ⟨(m.upC 19 1 [27, 51] (by decide)), (m.upC 19 1 [3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 52] (by decide)), ⟨(m.upC 20 0 [22, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩
def trieLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815948431499) (leaf 129205167038635)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913991695816810658) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59927477723179))))) (.fork (.fork (.fork (leaf 59926403964941) (leaf 59927477723149)) (.fork (leaf 130304007577771) (.fork (leaf 130303739125925) (leaf 6936768500368374268044)))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 34637770743823) (leaf 61027123585067))))))
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 28, 4] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), ⟨(m.lowC 20 1 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 29, 5] (by decide)), (m.upC 21 0 [20, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)), (m.upC 21 0 [29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 53] (by decide)), ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.upC 22 0 [20, 30, 6] (by decide)), (m.upC 22 0 [20, 30, 54] (by decide))⟩⟩⟩⟩⟩
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkLLRLRL m, linkLLRLRR m⟩
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkLLRLL m, linkLLRLR m⟩
def trieLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585039)) (.fork (leaf 105015240155307) (.fork (leaf 97318524510351) (leaf 131403519221931)))) (.fork (.fork (leaf 131404458762415) (leaf 131403519221903)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715618958) (.fork (leaf 62126769446953) (leaf 62125695639569))))))
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)), (m.upC 22 0 [30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 30] (by decide)), ⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)), (m.upC 22 1 [23, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 30] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩
def trieLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783081)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132503030800529))))) (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 102816619602099)) (.fork (leaf 102816619585683) (.fork (leaf 133603213631667) (leaf 6863008549520194945170)))) (.fork (.fork (leaf 8929061901273753084066) (leaf 8929043885775664726162)) (.fork (leaf 8929061900174174208146) (.fork (leaf 8929061901273685835922) (leaf 1482805))))))
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)), (m.upC 23 1 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 7] (by decide)), ⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.upC 24 1 [25, 26, 28] (by decide))⟩, ⟨(m.upC 24 1 [26, 28, 8] (by decide)), ⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [25, 26, 28, 16, 56] (by decide)), (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩⟩⟩
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkLLRRLL m, linkLLRRLR m⟩
def trieLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716973740181) (leaf 134702591025331)) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322573461)))) (.fork (.fork (leaf 134702322458773) (leaf 1499191)) (.fork (leaf 105015777091763) (.fork (leaf 101717107957911) (leaf 105015777091735))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 105015642841239)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 35737953558569)))) (.fork (.fork (leaf 31339772715033) (leaf 31339638497305)) (.fork (leaf 66524279021593) (.fork (leaf 106115288719529) (leaf 136901614297257))))))
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)), (m.upC 25 1 [24, 27, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 30] (by decide)), ⟨(m.upC 26 1 [27, 24, 10] (by decide)), (m.upC 26 1 [27, 30, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [19, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩
def trieLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 34638710399019)))) (.fork (.fork (leaf 105015911276715) (leaf 105015911211163)) (.fork (leaf 138001528610987) (.fork (leaf 102816351084699) (leaf 138001260109995))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 1548349)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724))))))
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [30, 20, 60] (by decide)), ⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [24, 20, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 21] (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.upC 29 0 [25, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [21, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩⟩
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkLLRRRL m, linkLLRRRR m⟩
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkLLRRL m, linkLLRRR m⟩
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkLLRL m, linkLLRR m⟩
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkLLL m, linkLLR m⟩
def trieLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95509714830349899919622172) (leaf 95509714816837451367415836)) (.fork (leaf 95509714830349899516968988) (leaf 1564735))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 34638576148511) (leaf 69823216705591))))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705567)) (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216607263)))) (.fork (.fork (leaf 96114251527134608856891438) (leaf 96114251527134608856891422)) (.fork (leaf 96114251527134608856825886) (.fork (leaf 96114251527134608588390430) (leaf 106115691405495))))))
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.lowC 29 0 [31, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [26, 22, 14] (by decide)), ⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)), ⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩⟩⟩
def trieLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117023) (.fork (leaf 140200551866551) (leaf 140200551866527))))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)))) (.fork (.fork (leaf 9371806279240076607646) (leaf 1581121)) (.fork (leaf 35738356260897) (.fork (leaf 70922862583869) (leaf 70922862583841))))))
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 15] (by decide)), ⟨(m.upC 31 0 [30, 29, 63] (by decide)), (m.upC 31 0 [30, 15, 63] (by decide))⟩⟩⟩⟩⟩
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkLRLLLL m, linkLRLLLR m⟩
def trieLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862567457) (leaf 96718788228421268019740704)) (.fork (leaf 106115691323553) (.fork (leaf 141300197744801) (leaf 141300197695649)))) (.fork (.fork (leaf 141300197630113) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))))) (.fork (.fork (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 55531042086981))))))
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 31 0 [29, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 15] (by decide)), ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
def trieLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 97926681115943860034904130)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 98531217821735768226848834) (leaf 98530627489893313900199942)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 48933703852103) (leaf 48933703852101))))))
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 43] (by decide)), ⟨(m.upC 35 0 [34, 39, 43] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩⟩⟩⟩⟩
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkLRLLRL m, linkLRLLRR m⟩
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkLRLLL m, linkLRLLR m⟩
def trieLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107668971721) (leaf 119311039013001)) (.fork (leaf 8560262142083443769540) (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320)))) (.fork (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480)) (.fork (leaf 8560262142083443753096) (.fork (leaf 50033081294923) (leaf 120410416455883))))) (.fork (.fork (.fork (leaf 120410282221707) (leaf 129207314800843)) (.fork (leaf 120410416439435) (.fork (leaf 8634004080183119200394) (leaf 1679437)))) (.fork (.fork (leaf 42336231399437) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59928820162573) (leaf 59928551661581))))))
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 36 0 [37, 38, 44] (by decide)), (m.upC 36 1 [37, 38, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 36 1 [37, 44, 4] (by decide)), (m.upC 36 1 [38, 44, 52] (by decide))⟩, ⟨(m.upC 36 1 [38, 44, 4] (by decide)), ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 53, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩⟩⟩
def trieLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 130306960662733)) (.fork (leaf 8707854109071898132676) (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260)))) (.fork (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 61028331806791))))) (.fork (.fork (.fork (leaf 44535523106831) (leaf 61028331806735)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465358) (leaf 131405666967755)))) (.fork (.fork (leaf 114912858300559) (leaf 131405666967751)) (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 131405666967695))))))
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)), (m.upC 37 1 [39, 45, 53] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 34, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [39, 54, 6] (by decide))⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [39, 34, 54] (by decide))⟩, ⟨(m.upC 38 1 [39, 46, 54] (by decide)), ⟨(m.upC 38 1 [39, 46, 6] (by decide)), (m.upC 38 1 [39, 54, 6] (by decide))⟩⟩⟩⟩⟩
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkLRLRLL m, linkLRLRLR m⟩
def trieLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 131406606491791)) (.fork (leaf 8781650092566125297862) (.fork (leaf 8191291231262545068174) (leaf 8781587041621250719886)))) (.fork (.fork (leaf 8781650092566125297806) (leaf 8781650092566125265038)) (.fork (leaf 8781650092016033906830) (.fork (leaf 1712209) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))))))
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 37, 47] (by decide)), (m.upC 39 0 [38, 37, 55] (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 7] (by decide)), ⟨(m.upC 39 0 [38, 35, 47] (by decide)), (m.upC 39 0 [38, 35, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 55, 7] (by decide)), ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩
def trieLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298487312)) (.fork (leaf 101553901350691461164236816) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))))))
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [47, 55, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 37, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 37, 55] (by decide)), (m.upC 39 1 [38, 37, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 47] (by decide)), ⟨(m.upC 39 1 [38, 35, 55] (by decide)), (m.upC 39 1 [38, 35, 7] (by decide))⟩⟩⟩⟩⟩
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkLRLRRL m, linkLRLRRR m⟩
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkLRLRL m, linkLRLRR m⟩
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkLRLL m, linkLRLR m⟩
def trieLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)))) (.fork (.fork (leaf 8855446076609906933904) (leaf 8855446076609772716176)) (.fork (leaf 50033618231379) (.fork (leaf 8929188018558074372242) (leaf 64327135158341))))))
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 7] (by decide)), ⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))⟩, ⟨(m.upC 40 0 [41, 42, 44] (by decide)), ⟨(m.lowC 40 1 [41, 42, 32, 56, 8] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩⟩⟩⟩
def trieLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 64327672045637)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 1761367) (leaf 65426915254343)))) (.fork (.fork (leaf 119311441748119) (leaf 122610110881943)) (.fork (leaf 9076798002144061571270) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))))))
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 41 0 [43, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 40, 10] (by decide)), (m.upC 42 1 [43, 46, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), ⟨(m.upC 43 0 [41, 47, 11] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkLRRLLL m, linkLRRLLR m⟩
def trieLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103972048106303450790821912) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930377)))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))))) (.fork (.fork (.fork (leaf 90) (leaf 218)) (.fork (leaf 6376104027) (.fork (leaf 8255152219) (leaf 856691382891383663476418887706)))) (.fork (.fork (leaf 14967087323) (leaf 14832853203)) (.fork (leaf 14832853195) (.fork (leaf 16846135515) (leaf 14832853147))))))
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 44 0 (by decide)), (m.pinC 44 1 (by decide))⟩, ⟨(m.upC 44 0 [45, 46] (by decide)), ⟨(m.upC 44 0 [45, 60] (by decide)), (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 46] (by decide)), (m.upC 44 1 [45, 40] (by decide))⟩, ⟨(m.upC 44 1 [45, 36] (by decide)), ⟨(m.upC 44 1 [45, 60] (by decide)), (m.upC 44 1 [45, 12] (by decide))⟩⟩⟩⟩⟩
def trieLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14967070923) (leaf 16846151899)) (.fork (leaf 14967070875) (.fork (leaf 16846119123) (leaf 14698569883)))) (.fork (.fork (leaf 16846119115) (leaf 14698504347)) (.fork (leaf 16846119067) (.fork (leaf 75566055071195379099320474) (leaf 53332555817045))))) (.fork (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766861)) (.fork (leaf 121510733389981) (.fork (leaf 139103053766813) (leaf 9298167940976408625308))))))
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36] (by decide)), (m.upC 44 1 [46, 60] (by decide))⟩, ⟨(m.upC 44 1 [46, 12] (by decide)), ⟨(m.upC 44 1 [40, 60] (by decide)), (m.upC 44 1 [40, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [36, 60] (by decide)), (m.upC 44 1 [36, 12] (by decide))⟩, ⟨(m.upC 44 1 [60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide)), (m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 47, 37] (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 41, 61] (by decide)), ⟨(m.upC 45 1 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 13] (by decide)), ⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkLRRLRL m, linkLRRLRR m⟩
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkLRRLL m, linkLRRLR m⟩
def trieLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825364451407)))) (.fork (.fork (leaf 69825364451359) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 122610245099727) (leaf 140202699612375)) (.fork (leaf 140202699612367) (.fork (leaf 122610245034143) (leaf 140202699612319)))) (.fork (.fork (leaf 1843297) (leaf 70925010214945)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))))))
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 62] (by decide)), ⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [44, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 1 [47, 44, 42] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 38] (by decide)), ⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [44, 42, 38] (by decide)), (m.upC 46 1 [44, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [44, 38, 62] (by decide)), ⟨(m.upC 46 1 [44, 38, 14] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 47 (by decide)), (m.upC 47 0 [39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
def trieLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025179345) (leaf 141302345490649)))) (.fork (.fork (leaf 141302345490641) (leaf 123709890961617)) (.fork (leaf 141302345474265) (.fork (leaf 123709890961569) (leaf 123709890896033))))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 123709622460577)) (.fork (leaf 141302345441441) (.fork (leaf 141302345375905) (leaf 9445746397716005191888)))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))))
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 63] (by decide)), ⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [43, 63, 15] (by decide)), ⟨(m.upC 47 1 [39, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkLRRRLL m, linkLRRRLR m⟩
def trieLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 7718396003) (.fork (leaf 7181459491) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 16309379299) (.fork (leaf 16309313731) (leaf 73148646198864834995962018))))))
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.upC 48 0 [52, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
def trieLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 1892455))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 131407277777123) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 9076870068535266164902)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 62129453998121))))))
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 33] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkLRRRRL m, linkLRRRRR m⟩
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkLRRRL m, linkLRRRR m⟩
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkLRRL m, linkLRRR m⟩
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkLRL m, linkLRR m⟩
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkLL m, linkLR m⟩
def trieRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030211084387) (.fork (leaf 59930565173291) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801067) (leaf 67627146567723)) (.fork (leaf 131407546245347) (.fork (leaf 138004616012003) (leaf 130307900334283))))))
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 54, 48] (by decide)), ⟨(m.upC 52 0 [53, 48, 20] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 54, 48] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
def trieRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900334251) (leaf 138004750229731)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 62129722712141) (leaf 68727060930637)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 110016824881924623227781164) (leaf 139104127639757)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))))
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 20] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 20] (by decide)), ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 37] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 61, 37] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 37] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRLLLLL m, linkRLLLLR m⟩
def trieRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (leaf 69826572574799) (leaf 62129856700463)) (.fork (leaf 69826438324303) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 110621361578709332299202606) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090831) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))))
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [52, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩⟩
def trieRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485263) (.fork (leaf 140203773452495) (leaf 140203773452463)))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 9372026984762366017742) (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 70926084202605)))) (.fork (.fork (leaf 62129856946257) (leaf 70926084202577)) (.fork (leaf 70926084186193) (.fork (leaf 111225898279995991999184976) (leaf 111225344864161882050265136))))))
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.upC 54 1 [52, 62, 38] (by decide)), ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 63, 39] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 39] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRLLLRL m, linkRLLLRR m⟩
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRLLLL m, linkRLLLR m⟩
def trieRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107241) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 132507191877809))))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 141303419347153)) (.fork (leaf 132507057660081) (.fork (leaf 141303419117745) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 1990771) (.fork (leaf 65428794531939) (leaf 138005152948451))))))
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), ⟨(m.upC 55 1 [54, 63, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 39, 23] (by decide)), ⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 58, 48] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩
def trieRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028083)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 9298276040563618513108) (.fork (leaf 9298276040563618513076) (leaf 9298276040563618382004))))))
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 48, 40] (by decide)), (m.upC 56 1 [57, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [48, 40, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))⟩⟩⟩⟩⟩
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRLLRLL m, linkRLLRLR m⟩
def trieRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150688575524852891828) (leaf 9298262528114529304756)) (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 66528440377431)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 65428660084791) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213253971785714155574)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 2039929)) (.fork (leaf 70926621139061) (.fork (leaf 66528440393817) (leaf 70926621139033))))))
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), ⟨(m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 63] (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [58, 63, 43] (by decide))⟩⟩⟩⟩⟩
def trieRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926621122649) (leaf 113643749955257345633878072)) (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 136905641238745)))) (.fork (.fork (leaf 136905641107641) (leaf 141303956185305)) (.fork (leaf 141303956054201) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 69827377979483) (leaf 140204713140443)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067163867)) (.fork (leaf 139105067032763) (.fork (leaf 140204578857179) (leaf 140204578791643))))))
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 59 0 [57, 63, 43] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 51] (by decide)), ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [63, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 60 0 [61, 62, 44] (by decide)), (m.upC 60 1 [61, 62, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)), (m.upC 60 1 [61, 52, 44] (by decide))⟩, ⟨(m.upC 60 1 [61, 44, 28] (by decide)), ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 52, 44] (by decide))⟩⟩⟩⟩⟩
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRLLRRL m, linkRLLRRR m⟩
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRLLRL m, linkRLLRR m⟩
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRLLL m, linkRLLR m⟩
def trieRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578660539) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 70926889558125))) (.fork (.fork (leaf 70926889558077) (leaf 70926889492541)) (.fork (leaf 68727329366077) (.fork (leaf 114852675792889672658419804) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 141304224719085)) (.fork (leaf 141304224653533) (.fork (leaf 139104664527069) (leaf 9445872513900345131228)))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))))))
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨(m.upC 60 1 [62, 44, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [63, 57, 53] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 57, 29] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩, ⟨(m.upC 61 0 [57, 53, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [63, 53, 45] (by decide)), ⟨(m.upC 61 1 [57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
def trieRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023792239)) (.fork (leaf 70927023792191) (.fork (leaf 70927023726655) (leaf 69826975227967)))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 141304358985967)) (.fork (leaf 141304358887647) (.fork (leaf 141304358887615) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 2105473) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609))))))
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 58, 54] (by decide))⟩, ⟨(m.upC 62 0 [63, 58, 30] (by decide)), ⟨(m.upC 62 0 [63, 54, 30] (by decide)), (m.upC 62 0 [58, 54, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 46] (by decide)), ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), ⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRLRLLL m, linkRLRLLR m⟩
def trieRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 116061638510497148659695680) (.fork (leaf 116061638510497148659564608) (leaf 141304359002361)))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537))))))
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 55, 31] (by decide)), ⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [61, 55, 31] (by decide)), ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)), (m.upC 63 0 [55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 0 [62, 61, 59, 55, 31] (by decide)), ⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 59, 55] (by decide)), ⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩
def trieRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358772929)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686305) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)))) (.fork (.fork (leaf 3219847) (leaf 3285391)) (.fork (leaf 3318163) (.fork (leaf 3326211) (leaf 3350935))))))
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 55] (by decide)), ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 47] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩⟩⟩⟩⟩
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRLRLRL m, linkRLRLRR m⟩
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRLRLL m, linkRLRLR m⟩
def trieRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3244301) (.fork (leaf 3260685) (leaf 3293453)))) (.fork (.fork (leaf 3326221) (leaf 3162383)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3260687))))) (.fork (.fork (.fork (leaf 3293455) (leaf 3326223)) (.fork (leaf 3457297) (.fork (leaf 3424531) (leaf 3424537)))) (.fork (.fork (leaf 3522841) (leaf 3178785)) (.fork (leaf 3211553) (.fork (leaf 3277089) (leaf 3162411))))))
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩, ⟨(m.bitC 5 2 (by decide)), ⟨(m.bitC 5 3 (by decide)), (m.bitC 5 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 5 (by decide)), (m.bitC 6 0 (by decide))⟩, ⟨(m.bitC 6 1 (by decide)), ⟨(m.bitC 6 2 (by decide)), (m.bitC 6 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 4 (by decide)), (m.bitC 6 5 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), ⟨(m.bitC 8 2 (by decide)), (m.bitC 11 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 5 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 15 1 (by decide)), ⟨(m.bitC 15 3 (by decide)), (m.bitC 20 0 (by decide))⟩⟩⟩⟩⟩
def trieRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3260715) (.fork (leaf 3309867) (leaf 3326251)))) (.fork (.fork (leaf 3178813) (leaf 3195197)) (.fork (leaf 3244349) (.fork (leaf 3277117) (leaf 3309885))))) (.fork (.fork (.fork (leaf 3326269) (leaf 3162431)) (.fork (leaf 3244351) (.fork (leaf 3277119) (leaf 3326271)))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3506497) (.fork (leaf 3547567) (leaf 3178821))))))
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.bitC 20 1 (by decide)), (m.bitC 20 2 (by decide))⟩, ⟨(m.bitC 20 3 (by decide)), ⟨(m.bitC 20 4 (by decide)), (m.bitC 20 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 (by decide)), (m.bitC 29 1 (by decide))⟩, ⟨(m.bitC 29 2 (by decide)), ⟨(m.bitC 29 3 (by decide)), (m.bitC 29 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 5 (by decide)), (m.bitC 30 0 (by decide))⟩, ⟨(m.bitC 30 2 (by decide)), ⟨(m.bitC 30 3 (by decide)), (m.bitC 30 5 (by decide))⟩⟩⟩, ⟨⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩, ⟨(m.bitC 31 4 (by decide)), ⟨(m.conC 11 (by decide)), (m.bitC 33 0 (by decide))⟩⟩⟩⟩⟩
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRLRRLL m, linkRLRRLR m⟩
def trieRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (.fork (leaf 3293509) (leaf 3342661)))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511))))) (.fork (.fork (.fork (leaf 3342663) (leaf 3359055)) (.fork (leaf 3178833) (.fork (leaf 3211601) (leaf 3244369)))) (.fork (.fork (leaf 3293521) (leaf 3375445)) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3211609))))))
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.bitC 33 1 (by decide)), (m.bitC 33 2 (by decide))⟩, ⟨(m.bitC 33 3 (by decide)), ⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 (by decide)), (m.bitC 34 1 (by decide))⟩, ⟨(m.bitC 34 2 (by decide)), ⟨(m.bitC 34 3 (by decide)), (m.bitC 34 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 5 (by decide)), (m.bitC 38 0 (by decide))⟩, ⟨(m.bitC 39 0 (by decide)), ⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 4 (by decide)), (m.bitC 41 0 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), ⟨(m.bitC 41 4 (by decide)), (m.bitC 43 1 (by decide))⟩⟩⟩⟩⟩
def trieRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440987) (leaf 3318163)) (.fork (leaf 3440993) (.fork (leaf 3473761) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3162467) (.fork (leaf 3195235) (leaf 3228003))))) (.fork (.fork (.fork (leaf 3260771) (leaf 3309923)) (.fork (leaf 3342691) (.fork (leaf 3178861) (leaf 3195245)))) (.fork (.fork (leaf 3244397) (leaf 3309933)) (.fork (leaf 3162479) (.fork (leaf 3211631) (leaf 3244399))))))
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.bitC 44 2 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 47 2 (by decide)), ⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩, ⟨(m.bitC 48 0 (by decide)), ⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 3 (by decide)), (m.bitC 48 4 (by decide))⟩, ⟨(m.bitC 48 5 (by decide)), ⟨(m.bitC 53 0 (by decide)), (m.bitC 53 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 2 (by decide)), (m.bitC 53 4 (by decide))⟩, ⟨(m.bitC 54 0 (by decide)), ⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRLRRRL m, linkRLRRRR m⟩
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRLRRL m, linkRLRRR m⟩
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRLRL m, linkRLRR m⟩
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRLL m, linkRLR m⟩
def trieRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3342703))) (.fork (.fork (leaf 3375473) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3506545) (leaf 3178869))))) (.fork (.fork (.fork (leaf 3195253) (leaf 3228021)) (.fork (leaf 3277173) (.fork (leaf 3309941) (leaf 3342709)))) (.fork (.fork (leaf 3162487) (leaf 3211639)) (.fork (leaf 3228023) (.fork (leaf 3252619) (leaf 3277175))))))
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩⟩, ⟨⟨(m.bitC 55 0 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 55 4 (by decide)), (m.bitC 57 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 (by decide)), (m.bitC 57 2 (by decide))⟩, ⟨(m.bitC 57 3 (by decide)), ⟨(m.bitC 57 4 (by decide)), (m.bitC 57 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 0 (by decide)), (m.bitC 58 1 (by decide))⟩, ⟨(m.bitC 58 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 58 3 (by decide))⟩⟩⟩⟩⟩
def trieRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342711) (leaf 3375481)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3506553)))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3441021) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3178881) (leaf 3211649)) (.fork (leaf 878307490117713936) (.fork (leaf 927848735286345744) (leaf 963877532305375248)))) (.fork (.fork (leaf 864785690750451747) (leaf 864785697394393132)) (.fork (leaf 864785690951942188) (.fork (leaf 878307491996762156) (leaf 927848737299611694))))))
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.bitC 58 5 (by decide)), (m.bitC 59 0 (by decide))⟩, ⟨(m.bitC 59 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 59 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 61 2 (by decide)), ⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 63 0 (by decide)), (m.bitC 63 1 (by decide))⟩, ⟨(m.poolC true [7, 31] [32] 0 1 (by decide)), ⟨(m.poolC true [7, 38] [32] 0 1 (by decide)), (m.poolC true [7, 42] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 31] [16] 0 0 (by decide)), (m.poolC true [21, 31] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [21, 31] [32] 0 0 (by decide)), ⟨(m.poolC true [21, 31] [32] 0 1 (by decide)), (m.poolC true [22, 38] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRRLLLL m, linkRRLLLR m⟩
def trieRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1008913530592428078) (leaf 927848738507571264)) (.fork (leaf 1008911880586788928) (.fork (leaf 1008913531800387648) (leaf 1135012670153392192)))) (.fork (.fork (leaf 1135014321366990912) (leaf 1144021520621748288)) (.fork (leaf 1144024267454660680) (.fork (leaf 1144024269602144328) (leaf 1080976068271767587))))) (.fork (.fork (.fork (leaf 1135019269370642508) (leaf 1008919577168183374)) (.fork (leaf 1008919579315667022) (.fork (leaf 1144027568137027662) (leaf 6420151563962208682000)))) (.fork (.fork (leaf 7600743184681767469072) (leaf 7895891089861657165840)) (.fork (leaf 6346382602065745772560) (.fork (leaf 9150287701274697891856) (leaf 9297861653864642740240))))))
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 47] [32] 0 1 (by decide)), (m.poolC true [31, 38] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [31, 47] [16] 1 0 (by decide)), ⟨(m.poolC true [31, 47] [32] 0 1 (by decide)), (m.poolC true [31, 61] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 61] [32] 0 1 (by decide)), (m.poolC true [31, 62] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [35, 62] [16] 1 0 (by decide)), ⟨(m.poolC true [35, 62] [32] 0 1 (by decide)), (m.poolC true [37, 55] [16] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [37, 61] [32] 0 1 (by decide)), (m.poolC true [38, 47] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [38, 47] [32] 0 1 (by decide)), ⟨(m.poolC true [38, 62] [32] 0 1 (by decide)), (m.poolC true [7, 11, 22] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 11, 38] [] 0 0 (by decide)), (m.poolC true [7, 11, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 13, 21] [] 0 0 (by decide)), ⟨(m.poolC true [7, 13, 59] [] 0 0 (by decide)), (m.poolC true [7, 13, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371648630159615164432) (leaf 7084261372214724771856)) (.fork (leaf 7526983229984559317008) (.fork (leaf 7822131135164449013776) (leaf 9150296708473952649232)))) (.fork (.fork (leaf 9297870661063897497616) (leaf 6420241635954756255760)) (.fork (leaf 6862963493724590800912) (.fork (leaf 7084324422609508073488) (leaf 7527046280379342618640))))) (.fork (.fork (.fork (leaf 8855211853688846254096) (leaf 9297933711458680799248)) (.fork (leaf 9371720687753653223440) (.fork (leaf 7084333429808762830864) (leaf 7527055287578597376016)))) (.fork (.fork (leaf 7600842263873569800208) (leaf 8855220860888101011472)) (.fork (leaf 9150368766067990708240) (.fork (leaf 9297942718657935556624) (leaf 9371729694952907980816))))))
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 13, 62] [] 0 0 (by decide)), (m.poolC true [7, 14, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 14, 37] [] 0 0 (by decide)), ⟨(m.poolC true [7, 14, 41] [] 0 0 (by decide)), (m.poolC true [7, 14, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 14, 61] [] 0 0 (by decide)), (m.poolC true [7, 21, 22] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 28] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 31] [] 0 0 (by decide)), (m.poolC true [7, 21, 37] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 21, 55] [] 0 0 (by decide)), (m.poolC true [7, 21, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 62] [] 0 0 (by decide)), ⟨(m.poolC true [7, 22, 31] [] 0 0 (by decide)), (m.poolC true [7, 22, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 22, 38] [] 0 0 (by decide)), (m.poolC true [7, 22, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 59] [] 0 0 (by decide)), ⟨(m.poolC true [7, 22, 61] [] 0 0 (by decide)), (m.poolC true [7, 22, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRRLLRL m, linkRRLLRR m⟩
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRRLLL m, linkRRLLR m⟩
def trieRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7379535378184181071888) (leaf 7379562399781945344016)) (.fork (leaf 7527136352371890192400) (.fork (leaf 7600923328666862616592) (leaf 7822284257551779889168)))) (.fork (.fork (leaf 7896071233846752313360) (leaf 8265006115321614434320)) (.fork (leaf 8855301925681393827856) (.fork (leaf 9150449830861283524624) (leaf 9298023783451228373008))))) (.fork (.fork (.fork (leaf 9371810759746200797200) (leaf 8265060158517142978576)) (.fork (leaf 8855355968876922372112) (.fork (leaf 9150503874056812068880) (leaf 9298077826646756917264)))) (.fork (.fork (leaf 9371864802941729341456) (leaf 7896134284241535614992)) (.fork (leaf 8265069165716397735952) (.fork (leaf 8855364976076177129488) (leaf 9298086833846011674640))))))
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 28, 35] [] 0 0 (by decide)), (m.poolC true [7, 31, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 37] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 38] [] 0 0 (by decide)), (m.poolC true [7, 31, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 31, 42] [] 0 0 (by decide)), (m.poolC true [7, 31, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 59] [] 0 0 (by decide)), (m.poolC true [7, 31, 61] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 31, 62] [] 0 0 (by decide)), (m.poolC true [7, 37, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 37, 59] [] 0 0 (by decide)), (m.poolC true [7, 37, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 37, 62] [] 0 0 (by decide)), (m.poolC true [7, 38, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 38, 47] [] 0 0 (by decide)), ⟨(m.poolC true [7, 38, 55] [] 0 0 (by decide)), (m.poolC true [7, 38, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371873810140984098832) (leaf 8265105194513416765456)) (.fork (leaf 8855401004873196158992) (.fork (leaf 8855446040869469945872) (leaf 9298167898639304491024)))) (.fork (.fork (leaf 9371954874934276915216) (leaf 9298239956233342550032)) (.fork (leaf 9372026932528314974224) (.fork (leaf 9298275985030361579536) (leaf 9372062961325334003728))))) (.fork (.fork (.fork (leaf 6862963498122637312024) (leaf 7084324427007554584600)) (.fork (leaf 8855220865286147522584) (.fork (leaf 9298023787849274884120) (leaf 9371810764144247308312)))) (.fork (.fork (leaf 7896134288639582126104) (leaf 8855401009271242670104)) (.fork (leaf 9298239960631389061144) (.fork (leaf 7084261378811794538524) (leaf 7084324429206577840156))))))
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 38, 62] [] 0 0 (by decide)), (m.poolC true [7, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 47, 55] [] 0 0 (by decide)), (m.poolC true [7, 47, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 47, 62] [] 0 0 (by decide)), (m.poolC true [7, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [7, 59, 61] [] 0 0 (by decide)), (m.poolC true [7, 59, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 21, 28] [] 0 0 (by decide)), (m.poolC true [11, 21, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 22, 55] [] 0 0 (by decide)), ⟨(m.poolC true [11, 31, 61] [] 0 0 (by decide)), (m.poolC true [11, 31, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 38, 42] [] 0 0 (by decide)), (m.poolC true [11, 42, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [13, 14, 31] [] 0 0 (by decide)), (m.poolC true [13, 21, 31] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRRLRLL m, linkRRLRLR m⟩
def trieRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7379472334386467536924) (leaf 7084387479601361141788)) (.fork (leaf 7379562406379015110684) (.fork (leaf 8265006121918684200988) (leaf 9298023790048298139676)))) (.fork (.fork (leaf 9371810766343270563868) (leaf 6420241643651337650206)) (.fork (leaf 7084324430306089467934) (.fork (leaf 8855220868584682405918) (leaf 9371729702649489375262))))) (.fork (.fork (.fork (leaf 7527136360068471586846) (leaf 7822284265248361283614)) (.fork (leaf 8265006123018195828766) (.fork (leaf 9150449838557864919070) (leaf 9298023791147809767454)))) (.fork (.fork (leaf 9371810767442782191646) (leaf 9371846796239801221150)) (.fork (leaf 8855355976573503766558) (.fork (leaf 9371864810638310735902) (leaf 8265069173412979130398))))))
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.poolC true [13, 21, 35] [] 0 0 (by decide)), (m.poolC true [13, 28, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 31, 35] [] 0 0 (by decide)), ⟨(m.poolC true [13, 31, 47] [] 0 0 (by decide)), (m.poolC true [13, 31, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [13, 31, 62] [] 0 0 (by decide)), (m.poolC true [14, 21, 22] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 21, 31] [] 0 0 (by decide)), ⟨(m.poolC true [14, 22, 55] [] 0 0 (by decide)), (m.poolC true [14, 22, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 31, 37] [] 0 0 (by decide)), (m.poolC true [14, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [14, 31, 59] [] 0 0 (by decide)), (m.poolC true [14, 31, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 31, 62] [] 0 0 (by decide)), (m.poolC true [14, 35, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [14, 37, 62] [] 0 0 (by decide)), (m.poolC true [14, 38, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855364983772758523934) (leaf 9298239963929923944478)) (.fork (leaf 9372026940224896368670) (.fork (leaf 6862972516317008347180) (leaf 7084333445201925619756)))) (.fork (.fork (leaf 7527055302971760164908) (leaf 7600842279266732589100)) (.fork (leaf 8855220876281263800364) (.fork (leaf 9297942734051098345516) (leaf 9371729710346070769708))))) (.fork (.fork (.fork (leaf 7084360466799689891884) (leaf 7084369473998944649260)) (.fork (leaf 7084387488397454164012) (.fork (leaf 7600896322462261133356) (leaf 8264979109117012951084)))) (.fork (.fork (leaf 8855274919476792344620) (leaf 9297996777246626889772)) (.fork (leaf 7379562415175108132908) (.fork (leaf 7527136367765052981292) (leaf 7600923344060025405484))))))
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.poolC true [14, 38, 55] [] 0 0 (by decide)), (m.poolC true [14, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 28] [] 0 0 (by decide)), (m.poolC true [21, 22, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 22, 37] [] 0 0 (by decide)), (m.poolC true [21, 22, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 55] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 61] [] 0 0 (by decide)), (m.poolC true [21, 22, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 25, 31] [] 0 0 (by decide)), (m.poolC true [21, 26, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 28, 31] [] 0 0 (by decide)), ⟨(m.poolC true [21, 28, 38] [] 0 0 (by decide)), (m.poolC true [21, 28, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 28, 55] [] 0 0 (by decide)), (m.poolC true [21, 28, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 35] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 37] [] 0 0 (by decide)), (m.poolC true [21, 31, 38] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRRLRRL m, linkRRLRRR m⟩
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRRLRL m, linkRRLRR m⟩
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRRLL m, linkRRLR m⟩
def trieRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822284272944942678060) (leaf 7896071249239915102252)) (.fork (leaf 8265006130714777223212) (.fork (leaf 8855301941074556616748) (leaf 9150449846254446313516)))) (.fork (.fork (leaf 9298023798844391161900) (leaf 9371810775139363586092)) (.fork (leaf 8265042159511796252716) (.fork (leaf 8855337969871575646252) (leaf 7600977387255553949740))))) (.fork (.fork (.fork (leaf 8265060173910305767468) (leaf 8855355984270085161004)) (.fork (leaf 7896134299634698403884) (.fork (leaf 8265069181109560524844) (leaf 8855364991469339918380)))) (.fork (.fork (leaf 9298086849239174463532) (leaf 8855446056262632734764)) (.fork (leaf 9372026947921477763116) (.fork (leaf 7600869301964008489006) (leaf 7084387489496965791790))))))
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨(m.poolC true [21, 31, 41] [] 0 0 (by decide)), (m.poolC true [21, 31, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 55] [] 0 0 (by decide)), (m.poolC true [21, 31, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 31, 61] [] 0 0 (by decide)), (m.poolC true [21, 31, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 35, 47] [] 0 0 (by decide)), ⟨(m.poolC true [21, 35, 55] [] 0 0 (by decide)), (m.poolC true [21, 37, 38] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 37, 47] [] 0 0 (by decide)), (m.poolC true [21, 37, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 38, 42] [] 0 0 (by decide)), ⟨(m.poolC true [21, 38, 47] [] 0 0 (by decide)), (m.poolC true [21, 38, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 38, 61] [] 0 0 (by decide)), (m.poolC true [21, 47, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [22, 25, 38] [] 0 0 (by decide)), (m.poolC true [22, 28, 31] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855274920576303972398) (leaf 7527136368864564609070)) (.fork (leaf 7600923345159537033262) (.fork (leaf 8265006131814288850990) (leaf 8855301942174068244526)))) (.fork (.fork (leaf 9150449847353957941294) (leaf 9298023799943902789678)) (.fork (leaf 9371810776238875213870) (.fork (leaf 9371846805035894243374) (leaf 8855355985369596788782))))) (.fork (.fork (.fork (leaf 8265069182209072152622) (leaf 9371873826633658515502)) (.fork (leaf 8855446057362144362542) (.fork (leaf 9150593962542034059310) (leaf 9298167915131978907694)))) (.fork (.fork (leaf 9371954891426951331886) (leaf 9298239972726016966702)) (.fork (leaf 9372026949020989390894) (.fork (leaf 9372062977818008420398) (leaf 9372080992216517935150))))))
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [22, 28, 55] [] 0 0 (by decide)), (m.poolC true [22, 31, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 38] [] 0 0 (by decide)), ⟨(m.poolC true [22, 31, 47] [] 0 0 (by decide)), (m.poolC true [22, 31, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 31, 59] [] 0 0 (by decide)), (m.poolC true [22, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 62] [] 0 0 (by decide)), ⟨(m.poolC true [22, 35, 62] [] 0 0 (by decide)), (m.poolC true [22, 37, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 38, 47] [] 0 0 (by decide)), (m.poolC true [22, 38, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [22, 47, 59] [] 0 0 (by decide)), (m.poolC true [22, 47, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 47, 62] [] 0 0 (by decide)), (m.poolC true [22, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [22, 59, 62] [] 0 0 (by decide)), (m.poolC true [22, 61, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRRRLLL m, linkRRRLLR m⟩
def trieRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822284277342989189172) (leaf 7896071253637961613364)) (.fork (leaf 9150449850652492824628) (.fork (leaf 9298023803242437673012) (leaf 9371810779537410097204)))) (.fork (.fork (leaf 7896134304032744914996) (leaf 8855401024664405458996)) (.fork (leaf 7822284278442500816950) (.fork (leaf 7896071254737473241142) (leaf 8265006136212335362102))))) (.fork (.fork (.fork (leaf 9150449851752004452406) (leaf 9298023804341949300790)) (.fork (leaf 9371810780636921724982) (.fork (leaf 7896134305132256542774) (leaf 8855364996966898057270)))) (.fork (.fork (leaf 9298239977124063477814) (leaf 7822284280641524072506)) (.fork (leaf 7896071256936496496698) (.fork (leaf 8265006138411358617658) (leaf 8855301948771138011194))))))
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [25, 31, 41] [] 0 0 (by decide)), (m.poolC true [25, 31, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 31, 59] [] 0 0 (by decide)), ⟨(m.poolC true [25, 31, 61] [] 0 0 (by decide)), (m.poolC true [25, 31, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [25, 38, 42] [] 0 0 (by decide)), (m.poolC true [25, 42, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 31, 41] [] 0 0 (by decide)), ⟨(m.poolC true [26, 31, 42] [] 0 0 (by decide)), (m.poolC true [26, 31, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 31, 59] [] 0 0 (by decide)), (m.poolC true [26, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 31, 62] [] 0 0 (by decide)), ⟨(m.poolC true [26, 38, 42] [] 0 0 (by decide)), (m.poolC true [26, 38, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [26, 55, 61] [] 0 0 (by decide)), (m.poolC true [28, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 31, 42] [] 0 0 (by decide)), ⟨(m.poolC true [28, 31, 47] [] 0 0 (by decide)), (m.poolC true [28, 31, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150449853951027707962) (leaf 9298023806540972556346)) (.fork (leaf 9371810782835944980538) (.fork (leaf 8265042167208377647162) (leaf 8855337977568157040698)))) (.fork (.fork (leaf 7896134307331279798330) (leaf 8265069188806141919290)) (.fork (leaf 8855364999165921312826) (.fork (leaf 7527172407557188288576) (leaf 8265042170506912530496))))) (.fork (.fork (.fork (leaf 8855337980866691924032) (leaf 9298059838636526469184)) (.fork (leaf 9371846814931498893376) (.fork (leaf 7600977398250670227520) (leaf 8265060184905422045248)))) (.fork (.fork (leaf 8855355995265201438784) (leaf 9298077853035035983936)) (.fork (leaf 9371864829330008408128) (.fork (leaf 7822347334334842257472) (leaf 7896134310629814681664))))))
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [28, 31, 59] [] 0 0 (by decide)), (m.poolC true [28, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 31, 62] [] 0 0 (by decide)), ⟨(m.poolC true [28, 35, 47] [] 0 0 (by decide)), (m.poolC true [28, 35, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [28, 38, 42] [] 0 0 (by decide)), (m.poolC true [28, 38, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 38, 55] [] 0 0 (by decide)), ⟨(m.poolC true [31, 35, 37] [] 0 0 (by decide)), (m.poolC true [31, 35, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 35, 55] [] 0 0 (by decide)), (m.poolC true [31, 35, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 35, 62] [] 0 0 (by decide)), ⟨(m.poolC true [31, 37, 38] [] 0 0 (by decide)), (m.poolC true [31, 37, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 37, 55] [] 0 0 (by decide)), (m.poolC true [31, 37, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 37, 62] [] 0 0 (by decide)), ⟨(m.poolC true [31, 38, 41] [] 0 0 (by decide)), (m.poolC true [31, 38, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRRRLRL m, linkRRRLRR m⟩
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRRRLL m, linkRRRLR m⟩
def trieRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265069192104676802624) (leaf 8855365002464456196160)) (.fork (leaf 9150512907644345892928) (.fork (leaf 9298086860234290741312) (leaf 9371873836529263165504)))) (.fork (.fork (leaf 7896161332227578953792) (leaf 9150539929242110165056)) (.fork (leaf 9298113881832055013440) (.fork (leaf 9371900858127027437632) (leaf 8265105220901695832128))))) (.fork (.fork (.fork (leaf 8855401031261475225664) (leaf 9298122889031309770816)) (.fork (leaf 8855446067257749012544) (.fork (leaf 9150593972437638709312) (leaf 9298167925027583557696)))) (.fork (.fork (leaf 9371954901322555981888) (leaf 9150666030031676768320)) (.fork (leaf 9298239982621621616704) (.fork (leaf 9372026958916594040896) (leaf 9298276011418640646208))))))
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨(m.poolC true [31, 38, 47] [] 0 0 (by decide)), (m.poolC true [31, 38, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 38, 59] [] 0 0 (by decide)), ⟨(m.poolC true [31, 38, 61] [] 0 0 (by decide)), (m.poolC true [31, 38, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 41, 42] [] 0 0 (by decide)), (m.poolC true [31, 41, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 41, 61] [] 0 0 (by decide)), ⟨(m.poolC true [31, 41, 62] [] 0 0 (by decide)), (m.poolC true [31, 42, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 42, 55] [] 0 0 (by decide)), (m.poolC true [31, 42, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [31, 47, 59] [] 0 0 (by decide)), (m.poolC true [31, 47, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 47, 62] [] 0 0 (by decide)), (m.poolC true [31, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [31, 55, 62] [] 0 0 (by decide)), (m.poolC true [31, 59, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372062987713613070400) (leaf 9372081002112122585152)) (.fork (leaf 8265060189303468556360) (.fork (leaf 8855355999663247949896) (leaf 9150503904843137646664)))) (.fork (.fork (leaf 9298077857433082495048) (leaf 9371864833728054919240)) (.fork (leaf 9298086864632337252424) (.fork (leaf 9371873840927309676616) (leaf 9371954905720602493000))))) (.fork (.fork (.fork (leaf 9372026963314640552008) (leaf 9372062992111659581512)) (.fork (leaf 9372081006510169096264) (.fork (leaf 7896134317226884448332) (leaf 8855365009061525962828)))) (.fork (.fork (leaf 9150512914241415659596) (leaf 9298113888429124780108)) (.fork (leaf 9150593979034708475980) (.fork (leaf 9150666036628746534988) (leaf 9298239989218691383372))))))
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [31, 59, 62] [] 0 0 (by decide)), (m.poolC true [31, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 37, 47] [] 0 0 (by decide)), ⟨(m.poolC true [35, 37, 55] [] 0 0 (by decide)), (m.poolC true [35, 37, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 37, 61] [] 0 0 (by decide)), (m.poolC true [35, 37, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 38, 61] [] 0 0 (by decide)), ⟨(m.poolC true [35, 38, 62] [] 0 0 (by decide)), (m.poolC true [35, 47, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 55, 62] [] 0 0 (by decide)), (m.poolC true [35, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 61, 62] [] 0 0 (by decide)), ⟨(m.poolC true [37, 38, 42] [] 0 0 (by decide)), (m.poolC true [37, 38, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [37, 38, 59] [] 0 0 (by decide)), (m.poolC true [37, 41, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 47, 59] [] 0 0 (by decide)), ⟨(m.poolC true [37, 55, 59] [] 0 0 (by decide)), (m.poolC true [37, 55, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRRRRLL m, linkRRRRLR m⟩
def trieRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372026965513663807564) (leaf 9298276018015710412876)) (.fork (leaf 9372062994310682837068) (.fork (leaf 7896161339924160348238) (leaf 9150539936938691559502)))) (.fork (.fork (leaf 8265105228598277226574) (leaf 8855401038958056620110)) (.fork (leaf 9298122896727891165262) (.fork (leaf 9371909873022863589454) (leaf 8855446074954330406990))))) (.fork (.fork (.fork (leaf 9150593980134220103758) (leaf 9298167932724164952142)) (.fork (leaf 9371954909019137376334) (.fork (leaf 9150666037728258162766) (leaf 9298239990318203011150)))) (.fork (.fork (leaf 9372026966613175435342) (leaf 9298276019115222040654)) (.fork (leaf 9372062995410194464846) (.fork (leaf 8855401042256591503444) (leaf 9298239993616737894484))))))
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [37, 55, 62] [] 0 0 (by decide)), (m.poolC true [37, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 59, 62] [] 0 0 (by decide)), ⟨(m.poolC true [38, 41, 42] [] 0 0 (by decide)), (m.poolC true [38, 41, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [38, 42, 47] [] 0 0 (by decide)), (m.poolC true [38, 42, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 42, 61] [] 0 0 (by decide)), ⟨(m.poolC true [38, 42, 62] [] 0 0 (by decide)), (m.poolC true [38, 47, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [38, 47, 59] [] 0 0 (by decide)), (m.poolC true [38, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 47, 62] [] 0 0 (by decide)), ⟨(m.poolC true [38, 55, 59] [] 0 0 (by decide)), (m.poolC true [38, 55, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [38, 55, 62] [] 0 0 (by decide)), (m.poolC true [38, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 59, 62] [] 0 0 (by decide)), ⟨(m.poolC true [41, 42, 55] [] 0 0 (by decide)), (m.poolC true [41, 55, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298239994716249522262) (leaf 9150666047623862812768)) (.fork (leaf 9372026976508780085344) (.fork (leaf 9372063005305799114848) (leaf 9372063014101892137072)))) (.fork (.fork (leaf 9372081028500401651824) (leaf 9372081032898448162936)) (.fork (leaf 1163278) (.fork (leaf 1212436) (leaf 1228822))))) (.fork (.fork (.fork (leaf 1310752) (leaf 1392682)) (.fork (leaf 1458226) (.fork (leaf 1556542) (leaf 1704016)))) (.fork (.fork (leaf 1769560) (leaf 1933420)) (.fork (leaf 1949806) (.fork (leaf 1998964) (leaf 2097280))))))
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [42, 55, 61] [] 0 0 (by decide)), (m.poolC true [47, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [47, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [47, 59, 62] [] 0 0 (by decide)), (m.poolC true [55, 59, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [55, 61, 62] [] 0 0 (by decide)), (m.poolC true [59, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC false [6] [] 0 0 (by decide)), ⟨(m.poolC false [9] [] 0 0 (by decide)), (m.poolC false [10] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [15] [] 0 0 (by decide)), (m.poolC false [20] [] 0 0 (by decide))⟩, ⟨(m.poolC false [24] [] 0 0 (by decide)), ⟨(m.poolC false [30] [] 0 0 (by decide)), (m.poolC false [39] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [53] [] 0 0 (by decide))⟩, ⟨(m.poolC false [54] [] 0 0 (by decide)), ⟨(m.poolC false [57] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRRRRRL m, linkRRRRRR m⟩
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRRRRL m, linkRRRRR m⟩
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRRRL m, linkRRRR m⟩
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRRL m, linkRRR m⟩
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRL m, linkRR m⟩
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem link {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkL m, linkR m⟩
end Cert112256
namespace Public112256
open Replay
def s0 := Cert112256.trie
theorem start {f : Nat → Bool} (c : Cert112256.Roots f) : Good f s0 := init c
def a0 : List Nat := [1879216128, 2953023491, 9395474436, 9395605509, 2555188035206958122131335024646, 36243148807, 37316890632, 39464374281, 43759341578, 52349276171, 37316956172, 39464439821, 52349341711, 39464570896, 52349472785, 234555518615963271040208915, 151736094461972, 327691245096981, 362878838411286, 156134677909527, 314497105629208, 332089291673625, 367275274375195, 32988838858781, 94561490014238, 94562026885151, 340886995439648, 376071367528481, 446440111706146, 376074588753955, 446447627898916, 332092513292325, 340889143185449, 393665701318698, 464034445496363, 15302430771, 13153636404, 28187332661, 28187594806, 49666035767, 62550937656, 47518486585, 49665970234, 44296343611, 62550872124, 49666363453, 47517569086, 62551265343, 49665052736, 62551527489, 62549954626, 280497946928769688548937795, 248507077791812, 248502781775941, 389274098110534, 424459007135815, 389274097193032, 530012123402313, 424459007070282, 389273560322123, 530012123336780, 424459006152781, 530016418435150, 530012122419279, 142951814238288, 125359090339921, 125358553469010, 266097115566163, 424461154881620, 547606457192533, 424461154816086, 547606457126999, 547608604741720, 25504419933, 33020612702, 3426765531565534634112317198431, 59868352608, 59331154017, 59330891874, 67384545379, 59329319012, 59867762789, 67384610918, 59866189927, 67384217704, 56644964457, 67383955562, 54497480811, 67382382700, 302264220284761723038929005, 213330223075438, 213330222813295, 274903948234864, 274902874230897, 494839563456626, 556413288878195, 494839561883764, 556412214612085, 486039173894262, 556412213039223, 213330760011896, 213330759749753, 279301994811514, 213330758176891, 279301457416316, 279301455843453, 494840100655230, 494840100393087, 560811335454848, 494840098820225, 490439906398338, 560810798321795, 560810798059652, 490437757341829, 560810796486790, 27652165767, 28725907592, 30873391241, 28725973130, 30873587852, 28723744909, 3505984024444309669313946652814, 62016098447, 63089840272, 65237323921, 61478113426, 63089905811, 65237389460, 62014984341, 65237520534, 65236209815, 292594584795459331124433048, 257314983678105, 239720649101466, 257312835145883, 521231064535196, 538823250579613, 538824324321438, 521229988696223, 538822174740640, 261713567125665, 244119232549026, 261711418593443, 525629111111844, 525628572143782, 248517816914087, 266112150573224, 248517815996585, 266110002041002, 530027157622955, 547619343667372, 512434433724589, 530027157557422, 512433896853679, 547621491216560, 530027156639921, 547619342684338, 244120844341427, 239722258862260, 270509660278965, 244120305373366, 270508584439991, 525630184984760, 552018464051385, 521231600554170, 552019000922300, 525629646016701, 552017925083326, 261715178131647, 552020611797184, 538825934344385, 538825933295810, 552020072829123, 534419296850116, 279309511921861, 560818852565190, 556420268921031, 556420268658888, 556420267086025, 560818315432138, 560818315169995, 560818313597132, 552020073091277, 326421482892980178360176847, 324003336069812545592398033, 24177731666463111700168153733599443, 252695899434341221783638230, 25800472935575854134343887699284184, 394124871142814690421444826, 3624840776063411265823424483548, 282914027590374904840032482, 360276276088938206203384040, 3208882039284141689260636279021, 258738315247400090991792367, 296222541981125046874837233, 440067299581741681996075251, 47815924366840888201464, 54980145090809, 160535408840954, 318895152140539, 442040454451452, 442040454385917, 442042602000638, 349686847082751, 411259498238209, 349686309687554, 411260035109123, 11543875844, 44297195781, 44834066694, 45907808519, 398069653999881, 380475319423242, 402468237447435, 18524246285, 19061117198, 54498791695, 56646275344, 173743509180689, 455252849824018, 450854264344851, 516826037850388, 455252310855957, 191337842970902, 394124871142814690421739799, 394127379954051910449205529, 452156853015887138560610587, 3505984025182179432262329012509, 516816371061022, 4630230437648011551, 34535746049770661581092, 310730095529271242918334759, 109798920488, 3218735986998037772249015128362, 1079570767099259276810846015789, 282916093679866526156788014, 25638243434589873081243650963673392, 2426642974503606315908101050674, 21905804651392263586285934392578355, 310731423748850355696341302, 30698534977287810683193, 4630195255420916026, 2218620686590602464784986870078, 367273123189056, 304685909243114665285390657, 307095495660016229433676100, 282914322756406653020868933, 107653337414, 100674015559, 466660420319692440903815496, 310731423694782967957623113, 224887064150640360269877578, 291381820521664366560678220, 74445043937909463438844556570116952399, 109798592848, 310731128582974769842229587, 35126348166483927306581, 4630124879697416534, 105504936279, 296874045542745, 104967147869, 3704068939758249233927273910624, 34978161647362199851361, 4269792922063671650, 108725244259, 286543609098567353704354151, 104431194472, 80271020393, 3892221316701348315082473410923, 31885126557318233953961231252525421, 4630230445700157807, 106579595632, 87787278705, 3238588975958667529935735820660, 104430276982, 4341995663449788791, 234558027427200491067675000, 302264220284744116625576314, 3238567211604133253529505108347, 104432111996, 98526531965, 307103760846306325154500990, 307104351142116683860152703, 27260836193215470459009814088651136, 2377133842644538224448683610500, 4305826111223566726, 2961287989749897034465734431113, 108725178762, 97987760523, 9493247306380592208505414705648017, 30403369086298324701587, 3624840776063537419394381975957, 288958951331945668921430426, 3704060476982382040746234155419, 3704068939758537492895560831389, 29532416551224362213075976638009758, 29532466068825933628286972602978719, 309518217960349259887186336, 34535439789593975919010, 31479527886474730065143904293228966, 107652420007, 360275980904997632761565611, 100673950125, 327693926732206, 249062038119499665408201135, 36159978269180303151536, 37783417989211248923058, 43756622259, 98525614517, 2426655065237541977100422648248, 37635771858063805026750, 309522645232970145708020159, 109799903680, 307102580146612414583345601, 107651502530, 109798986179, 106581103044, 4630261197396971973, 92620886471, 296221362254303218649108937, 302264220284744124678640075, 20447125249741073805923780265382348, 20852743725208092383191436968202702, 241807597884221333812056528, 2208747398277418183096288383442, 3477190172362084819, 309513494981306462778692052, 296218853172812626040263127, 2456335406429696206256430911961, 297430878405763601691808218, 2674181413154946595415262433761, 34535655962376089702883, 2515794008852941277122877493738, 31584104822205955379691, 31289191152585741603309, 2525690268380390393695354556911, 35716139512100710879730, 256318839808288192746099187, 282914322738392259615363573, 2396930002645363971935742300663, 304685909297157852225966584, 308312833393122046197109242, 37783526042610782114302, 308308996272125952597398015]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1054519808678841048231998697205659851330723422011104887510517185752287800281686942717112787902951701920643110470878768610747230480497513184176303511846876952093532566629113331162099446482145348974407131282132878851213024423668382996303648947303633763583196671720201389697156790491042550475134081839684244899617384756053319978425723871732389546227440706754771246556815308866271473316430176621223493189520459697395627684536825537314474963438953320726089147819425150370601010708781307758708454927617157348749526018140116098935349133953563246940452095694039298064414324606791402403010392604746039535923373142852862491197360704223300534409419447276585420265352616380058417116424366719055774307931053361216026068657517813587774978073680971897239833280597651042626282528538626176293314056595255700470038586228729981425646664829953808389600234084101653780290287983560511836431967961793827990196110810356205686249856726508924173523540757524468467997734597107854508125815373337526328682644847029652476729364321271465172848185856916236817161717492894415160175658167884464190971885430187288636700594766963264305788539398925994761701353406260098357085076212943262618068212832074769099127088089191154643410295838900853659344961809966154062915455061112666155317235607383061120326594878915977225410227918906633116067571843212164642353132347067392991298923045129148323898758797724254176970199123316959933546144779242323921038602987633807003848065612406961472375809955109482634631679388113687485283232903954384239038932311104370958696392675937379470852844056033701520530733706020023414538856466183791433201029043240242632694360172399755150917807949845205883981871708284844736316059612399974833795212433313956748729712645886584237125600842617083102138583046423683197352606805579326039049641149269699732819243056321176051946298442512287260823043710520042017946932937491074301949165112777748378372391477370509742633801481033216932655446224268811780765821733114604511344750320627306498037222734398235916842117923288193336287691415911040910047672685503408063494215776393664605374644931582768976893789332323545383919446424674923411964553565202000103753175542977330014455495630466558219702598550697776344566805640251571811506092362603260927777382531065207829865998092706708972922300858186254517645791889159901207126341924711487845540277116130179599231208007729531542142673016050849297597102604967860905790653110554641621897638858834672513078990325555944388795721506926355909197032841002053367288619170676985531257814694833385356461213943333332022865315353269438031954166366085301157496389437755938752298431300685915689605260582563524819086879559835764121388255254385575880489882704297820857354762431554978272172156298074404307835363440277064392015894135740180598258485427586476765648111879331406520454465067076418409640834451859055629422511441303810431556608754074225924081572911341324762332362128081541777626210015159687455096973927529682077170978509385556958954497181438651164632052596659952469982800981039438703315625592430408312185777147195063540553869076870366230683684654123205293566956991061540782323466535069057433076613553974537242790369220757461747279742746265193045954550657494141243543263023123751040310964617763169147887577326818582161014699229056654327615713188656050398258053816270465920117344501663337424580808255711111952613337232425777906978007690066986824424439879299081565007750900446863590452116000470210175223249419501204858986729457419503415368649593008499438387968406283503878613642025268940660076672520044888366955503986948406417300633143466050240674994125489105780648315092975437929662944914677707124812650461574691190789291356310356066144196499102894683275966714310476379339672274440940767833169394614223727914959111425315812773328929930718365909804144902229345459708222326086138291930976327633487352151023974168599943184544428664780944145647916456168842503351320881700796572532359749473855818209177355819251267106809666142185903077970572479202121242424354863454160753393216922456356123901150676231914818019321772319098205718729675615738588159224994497893805591876988138123680117807916042737235760425798084829312960232311908455987360982296189202846945575663278397910049597460675578869431328690115366488469694994315648501037697795581009610034776655234908250882129363490907974517671097488209814224898)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37635375521498139431424, 394140663879629980116947464, 3605016810178294709234698719755, 31288488529470415016461, 282914027590487080262537747, 35272750967625133494807, 286549955751376606100591129, 2297837972757563675721844658715, 3477190176657052188, 258736986595411631301923358, 48111108300817796928031, 3505990070254161492763817120288, 292587500344869952759075361, 2951380835130802579240790331938, 2367221857783500861493517488676, 394127379900008714920464933, 4594096081605693990, 2297847644754416403113947959848, 3605037361917120086937607442985, 27260836193215470459009813014811178, 292586910049059594053423659, 299846663685329249328960044, 35126582353664550572590, 87789048367, 392915945323200061246738992, 67798741580862183426572985267740873266, 307104351286267064898032179, 67798741600676478495518491792701002294, 20771713129247969029543278313673273, 138921120385131543747859154526359654972, 20609384501177531628357847332983359, 210376411891831531817603649, 2297847644754470472701245133379, 2951383260066297814961932833348, 87700090111742944734254992885722490369705230078536, 35273363595746747781707, 138921120573315355418797496849968271949, 3624832313582673963419201540686, 43756360271, 305675507274321, 3369072989610250834, 516799457464915, 516799994335829, 3152761648361837144, 552017920856665, 34533421908654306038365, 3368828874138128992, 243014161403552267396878948, 30549807962437513089640, 280504882724294049923306091, 308308847743324469002736239, 209168370885259143651168883, 212796477500573814232617590, 4053690518358987383, 4341920894510699128, 265993936614647516295762555, 265993934939246879039722111, 265993936614647516293927554, 3693393737043939971, 4558146454257275524, 3693398125158339206, 3981632899356562056, 4341920879478313609, 4341964876049552010, 4053690503326601867, 3729431345188311692, 3729431330155926157, 4053694917479240334, 4341925293630952079, 4558159648396808848, 290172600617121614513312401, 290175256984305821800731282, 290176733120148493290574483, 37192959956887650308756, 304684728507378757650485909, 307102579263682555568722584, 290176733156181688892986009, 258733444496105565395292828, 3369094981990552221, 323269840999070, 3333066158932431520, 508019204362913, 299845187909774555545866914, 299846663649300452309996195, 290175256984297025707709092, 270830968239023455352918693, 280500454965218425595663016, 280500454118524100779610796, 280500454965218422911308463, 280500454965200830725264050, 280500454965218425595728565, 258733444820549479068013238, 220047818592881345477415607, 299846663685355637608026808, 249059085487293240743236284, 2612263714325729983, 4053433200155824834, 4053521161086046917, 4053725670248813255, 2864634648582951624, 3333061760885854922, 2297835554463022383127321973452, 3260861230336316111, 3260968982475838161, 3188928996193931987, 3116853809969959636, 3369077396783567573, 4558093669109207766, 4558172833946407639, 304683842955524043387048664, 304684728507378749060551385, 304682956502835046387159772, 304685909243079472323367645, 304685908990877893190619870, 304685023547162355132142303, 304685909243114656695456480, 307104351286231871936008929, 256315298033415040828838626, 217629671805746907238240995, 31288920883831537013476, 3188933376522785510, 3188867416025666280, 3188867416026256106, 4341859296895046380, 4341859297431917294, 3188933381892412144, 3188933394777969394, 3188867403140764404, 3188933394776396534, 3477168156090307320, 4341859302263755514, 3477168173807047420, 212796477500468256284513023, 301302425260800, 367273122927361, 3729222405496181508, 3152761648360919815, 2864425711039877898, 3477181380564030219, 3297019798988198668, 3296771280099545871, 4377910104278242064, 3477190178804536081, 3369094991117357842, 3873498137033904915, 3296984608172348180, 4594074083856945941, 25680966524044458660630, 282916093679888522831794967, 224885883414904452634972952, 30403369086298320474905, 307102580074502035397350170, 307101694630786497338872603, 307102580146559629435278108, 307102580146612405993411357, 307097561551136128874451743, 292587500380938336491606816, 292587500380898749778039585, 249064399302741100230808354, 4017666086903681828, 3729426914658947878, 3729365359456097063, 3729330173473395496, 3729299386074075945, 3729330175084008234, 268412083401786352044577581, 268412083401786352042742576, 268412083401786349358388019, 268412083401720378660721462, 4161781300484051767, 4341925285578871608, 3729365363214193465, 4594126864711619386, 4017666094956745532, 3729426922712011582, 4341978070726939455, 4594201640092242752, 4594179649859687233, 302259054007147488467063620, 265986852200126517369803591, 307094610216300691375199048, 307095495732091415657648969, 2612389071536198475, 4341912083385291596, 3729422534062904141, 2612389071536788303, 2612389058651296593, 25828054087867130352467, 4053694901373113172, 291372523200387456384275287, 212792344925436560028373850, 175314315360912277386990430, 21399682364354142311266, 212792344925436564860212069, 212792344925436564860277608, 212792344925331006912107371, 3477128595951850348, 2864608257618940781, 3152869422780584814, 4053584950208762735, 3477124197905339248, 265993936614585940421546867, 265993936614647513072702326, 305895129814073587372299129, 305895129814099975651365756, 305890700956185632717050752, 247859604923169672389890948, 4053730070444381062, 4053730081182061448, 4053730081181799306, 4017666094958908300, 4017560518218158990, 4017560520902775696, 4017683681237472146, 4594162036467241876, 249064399554942679363556245, 4053521163235103640, 4341751545292395418, 4341751544755524508, 3477060403950785438, 4341751545293312929, 4486097635642184611, 4485866734979126182, 4557924329017709481, 4558190444386718634, 4053521163233530796, 4594219241405682605, 4558128841401701295, 304685909207077066805089200, 290175256984305836833117105, 290175256948268228688745394, 270822703088766561677218739, 270827720603154610675258292, 270827720639183407694222261, 270827720639192205934728118, 4558190431501816759, 4558137654943683512, 4341964872829899705, 3477163784083018682, 233348658525275176330892222, 233349839116895893742195650, 233349839963572623687848901, 4594219228520780742, 4594166451962647495, 4594096080531952584, 4053664118804059081, 233349839963717759760503756, 4594096074089501645, 4486115245277844430, 233349839963717759759586257, 3477181376269063122, 233349839963717759222715349, 516799996498903, 552017923085272, 552017923019737, 516824960996314, 4594188445952709595, 305895128174763323009438687, 305895129814099977800422370, 291385362854904694544307173, 3152886992687404007, 282914026509405436859716584, 4341711962336924650, 4594201647608435691, 4341986866819961836, 3729426922714174446, 4593953124424553455, 3152761642992210929, 3188933394777314291, 4341859297432835061, 4341859302264738807, 4341978062137005048, 512434430743545, 503620620915706, 512433893807099, 4558146445667341308, 503607467578366, 503620621177855]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 40236381721472251387951798307743431124122541064194930666316077773088829675249204676847463760985704925863779420517859026154214582598071854796447205061794882054383650194049039213849728993492265585931797099239660320139455737360369409853621028599549065585803230155928588747587234362142889116794559213304846603800805670060941895655294165498942984491901661590100122509608853291990122859124535062329604727376868268072365766281185416858518172339086563273596626970513932851896687925373807828148688767919186580334003888263697143382449994760527445410328469721867695098264643168378542814087924119536078094772369252244329703217363878376042066038888674627222508059464392790423923690251902607160315424432280608573848962157093669666685345540580581496935917501012539535694400027314288353525716123127130214403765570780712968056412167810550931486123026427299885948440482305004276504288975804580688351441789358240152137404229542055959316353610168033229684597626873415179430664335707959081240069669646486096952815554589075170520731332229659574796505112894403460830542683391617482461934059086406322817487118844379957033320017941256894518572748158451903404653037907583077842604379847971223398684651745397689765299313126770776999610353791611680621927145623727207444607169784622115182909272467260649239959131454957361532739115793789583961567874103580207806778262554072790644900444576543532491320157259291233824922570396690613152042169075464026620250377604414217238533349203132932795092634129994795454021483515382426008358285703626727687934977390604033482259557550535677315163735378334182853890570439458578214338775315414191858810725379858615205267131052840770811793545568120767699458573328196187944649210080353738904254519172824956841651581292308962685553038621680447677823005882177420229405884347643416768669692009434745171937940687997247218596304813448894146270660189101593875069060536372554765787841161063012872224317764897114187540348684531461606761225393588823790526184929619760323837868949595690987102491062523592652300957166957069250476015790385488516917932076892340066449501261755562041571569833275675469277030419497671316897622000907494690023586460568304142130972147811282984075076170177906948008047152098103853322371534213749185451324103653122804644147237838648217798788479976081202891883242097757663318317142704591929946916187298228448657479593956390943415544307586832517435023151427434520512406986571165873065586040835378258586105845193356181112343640344941314181512332385944788262085064603100058069388594356275269082295279244194502936656960069299933723725094601464291250710596093466999813649079278797093561010396613933958807762527221562276549142275131421361250956100243753652170563204934628003643665683461838037248086937355880193793343132154181426796087237814908477764315977415028725001668841450987905046281805666122975097192023490746017382493480019563718728347981638777368210625067205915876558218086013611341661375946384763073742924413830321296318178000224620886839757727873607621596958385159640839464728084927531483305132500717130885454498510575831044227575370758944137912980156123987313567830805520341893164687036917672992952923205691447141909786172247048044771685143980475324091178801134767950564924616144753229528186007784593415027489508817324828085076157064136469525063322616958358866837421279536936100418928782793004535704333152042511516813559359893290729791968838959890703862912909565213165119985777912284171804572761731059826087532184659883167718580321019022429253218371992052294475772632624604310108582974392781587819104092493868707690341984070129674840637835177346602772459801356731526047174897291380015181463175917929131102085707939237643028924498483515263403851369064752130339486681709030151070863405440944445618006909476972562612526887351191352222169400134226862716296231278816591757789098765119612694252881587486120540925170433575365455289954263352149374124992096262180671244223000)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [512433894069248, 4558190441165100033, 4341982442197357571, 4341964876586423300, 4341925292557210629, 291385362854944276962907144, 4558172842536342537, 4341982442735145995, 4594201646534693900, 534393791255566, 534419292623887, 552020068602896, 4341964874975810577, 4197796880008614931, 3621195390216836117, 4053681707233580054, 4053694916405498903, 301301888586776, 301302425523225, 4486097632420959259, 4486097635643102237, 3152887005571388447, 3152886987317777441, 3152887005572305955, 3297002177541379109, 268404998987265353118618664, 256318839808277193062749225, 299849320268703838433317930, 323269841065004, 323262324806702, 340888065348655, 464033367659568, 282914026815766776129262644, 4558190444923196469, 4558128838180475959, 4558194808878142521, 305895129814099977798849596, 4558194812099367998, 4594228037498704959, 4558172847905707072, 4594228039646188609, 3981527325837235267, 212796772684512183819146310, 212796772684512189187855433, 291385362854944277499778124, 212796772684406630702879823, 362874539742288, 3260969000193561682, 3260969000192578644, 4485992079304692822, 3333061778603578456, 4485992082525918298, 4558190428280198235, 534419294786652, 552020070765661, 292586909724699240042206304, 4486058072819373153, 4486080063051928674, 36748238313952327275622, 4486115253867779175, 4558190440091751528, 4594219237110715497, 301056769555976501121029228, 301056769555976501121946735, 301056769555976500584158322, 268413264137539851865265269, 3873445360475772022, 3873559697068594296, 4053712508591805561, 4486080066810025082, 3873498143476356219, 4594056491670901884, 4594179641269752957, 4594201631502308478, 3369033386522121344, 4522025259873145986, 3369033383300895876, 4522025256651920518, 340885917602951, 446439033869448, 340885918520457, 446439034786954, 4594223609118397580, 2864630220202906766, 2864630228255970448, 2864630217518290066, 4594082879949968531, 308312981489358033705735318, 308312981489358031556678809, 308312981489336041324123292, 308312979813996979942298784, 4594228033203737761, 4594201644924671138, 4053725672397870244, 4053725683135550630, 4053725672396297384, 272041074794129879372698795, 308312981489358033704162478, 272041073154819615009838258, 272041074794217842450404533, 272041074794217842451977400, 272041074794217840302920891, 2864359737657857214, 2864425708355523777, 2864425711040140484, 4053589348255274181, 4053589351476499654, 272040778006914435657012426, 207955165403007216254260430, 2377122958768657448376967075023, 234551976624915120000734417, 272041074524001864809747668, 302264220284744116085527765, 308309291834298509080171736, 37633447716947449484508, 2396847779158969285203496408289, 35716175402330537727204, 302264220284744116084544741, 282922587906628354269844711, 308312833393091226313331945, 2297866990223140689090638419180, 16235098453261743985902, 304685908990807507264410864, 280504882886423636508644595, 394140366551969386977268980, 2396930002645363971935738074357, 19473371478459641291338581168362745, 2297837972314625583574155990267, 31288488529467726763260, 241807597758094123213657342, 233349839909674563694269697, 2674142715573625362905236182275, 282923030196155967268590852, 20447125243694673370006793206764806, 37635519722441945355528, 2456331779356963231024252720394, 31289191152585737377035, 256318839808246377209271565, 2208741351876405611849321223440, 256323414492655099465897235, 37635375521498135205140, 2525690266756752620828822672661, 282914322576251677373175062, 282914027428346498020349207, 35716139463721658946840, 32617572746920590808347, 20690256598491366239852415026697503, 137583211379384562118116267636771919136, 2297837972314625583570934764834, 2297837972314625583574156907812, 270827720603154610675258661, 87700090084480475133241728534952800611393259836710, 26123688377415978259752, 137584752981169769264569077109226607913, 9010546521963980497945483540546256485663282489, 24849144943450761699035924852000221977918861280900761593853407231524378010, 108727014855, 5517618569501111370787675449229439162308504715706986272249, 291372523200387461216114170, 16795865605627152950091580467189243, 1225154111591536285084078262573302216136190, 17201385027745335234298053888087551]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16728252663713779607499547810242047966732023872409014525948284448871534252843589753999861268680574911680722807891146018071676442855229000953575768250866312638214336667224004859358928612779065765136754041975138568341564807384551258496238975173374051169761020469253245577172929873026254119140232279312163672716035930150999693497838053212959231331397874329223284189767690044703718291792767279721311687601871324529326744731310282993840038126247076432978997886532538170048990950481968735098967142815296004650682521102475167773184268231343898258028846781892382586466974613250005962084603634970292443091510729088236190945769057587034962696263434413034203831371081963927643091282422614477271883369514138949836407685388952220097665138188335013311335514941691928275180115448893200925923970451771022084697060047310586926751843199309156200872348630004513204126034866252936943745972122755655033488415420563058871432136644405009092154545518988828981669937704533592535602598338473639149113613633338715077054080857225016690650358449358375702355372687350333842617685706284596443357233080548755971978340978078658773192905626757716418203067384838002997492026304188039760536546780384763048294760726692483557832078727087194259546243299206619956862061771490248270070158299664621542075619591130084580787619996301793043743255534778042828801457667438970064116468991282945229026144469457964178140200991097863481567485642499344721348777157524640546077137882397456982600871312809739097891856534133820409934235683023077977845962324595906434744655480019722082616190642626294733732301147277019735203574957039621266989709559369531588268151991603374686174378435105377064645436903963257491202318729942149436959737377837710875128796617512364246826487771965197845349558923012416579119398952083760766184563998643203582186076579690997081186071054344008668072715219348947216374234355497354996853606991310238347180494824359717245251038839382544222753271087410236099322346674026601575573903386616129941403809922547108162322733392387683683107672371519879653818332848446378126095534758326120338216661739055313437711854445451874320154912870189135226537349467306004374010422048748296948190498940018570839229265366996547813220923507082852061581321687867548395828662747282661342279405509210773739093446376091717089407515711149569192090793145387688382329020455251006823550197376320320947864755655954066041540988079040545751795778399827715696598969365669694654822742550553470320779723195113400983935600830385670540962508187733532029394273491967152445043103212904115191275400263251103416625705970509419645153990471712601504278263235554176063196168595548871475613902301543872428385898746308926603885120766937465534748761715062070154303466500272991600207553494762372181717225166184964865105501864399821973306453309855994939951258407862451583974484356037878026572878088515239288964849037289541419196172296184963690724655931844198674297261742669631691179436548505185409612275069153897691713308811268795868779056914258528084919558243894876401472754532385593678071014019072653935354519137374888407501524833288933737624745011364051780576860574048495308244870497233798836271760976501267333765247145930475164572783107499252635027116133836352337793668596337687458578779701057836145587349242739576418621955839509331655616954378021604098082453587734464024064583470820542965917479217138828856229469238603996760145202161369918646735488320764417538748963379356347757492258670655965748621203927251685374)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [17201503903854231480567250690643477, 2525589922076189270553789961805, 2495977291504579616255553967722, 37488107866465586583155, 308313424211215802733401794, 42588566514043046156137133377835303536851297033777652441716494, 348885536883040628263373990672526806400389781027498843017174226811, 7476818430940071892280476047550408953466652336384854544671164806823905861261956961446542839289791, 17201385027746516114168944029734848, 444903593119983967995959234, 444903593119983960479012804, 1388479676880896845411273018695695053854662, 3931818468569246801255500748744, 5493098642308758786384841650784352464139576952155797886954, 23413514300160647439989635390649882547071531626275696535218929864026789875, 2406823850372786739740524812276, 191803509146916023828395015290126840250167762189940452018447421507733631178747, 29613447156853677703568038288234495]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 83071586886173797068232757170298392142432588852365447571353825951935514309384620016879371410150381280281608248257162193759467236012841593495835031866635273529744713275101833109957186467061641168157026197600898511444140356044687249401662544939428801119018390644904823852906602148368013587075470232465609764272727984954817020125405206359304872766872461591716504780243605819537009291140004122616864988945534198317641007986149328840575690153856632386637884183216597611209000398506527130448645751850492304865470961544584269968354860945546479835950579835607340644027323223420632953730116702532691126696151503586981499409958586906233800982611102874920017131876651203396381240766108475147904998457103047245488112091269166379439824742896729494920796030152249752288091421592826468042541950072319422483176829804208212539087549216324987472931262510064279373758070190521883699270504598429162209635217802132189856843538125719022843691918070094570224429557540308268990901561845776335628864637149640760070692832681594122245938484092192358220731702386010641819321750645245281764670132416639286713345917445879982582421115870891431174052872276877240623997199755715439565734838542100356448638708031260093168827462570952718076824516462484871015654979790426498818974245388532907950340913036101255418709679359706215388254107973483277982117300520646641123874789459918851592815534269027915714237781554073752602748642690991619841851667050627018824514030601914976032865645439092562461148989531181450232929744806151725183679541043692508302709789254888501455320620120790669574481344082650809873597879135746251663979944025764720932741116372888240279694539234465238809322055028399438666784655241000954747758119034197864534643368948563852287653460288900236985057579763305936144884715175903895194389654472472679339765765270071571129366805368142287747411156384863020322470990776133869256628514825510680168197039060039652027217232243722091797004198877385254707249440397697743500782963619023726727825295342557014161210930934540885220721412178729280703701042529711438670488107934063782999656405290092715605927322712682712940898692407700779967383122142700816135426655828739629566531523884026260847670327915370311318023326810253270585709081709715575083090021625980522694911191893707935521925058679689484461731598546876847547702883436959698047917899065946683903487475053777544222946050233713236038512733093201854232965136339369746655093181604471682030243742401383892191057167016743585306351035402136995967821611870360692857793082346170510735675044011920217134788061911591689766072876200153382923037042695193305233581469089991769584848251815615964663724597131462747360275473158492496659777754556246912005752171770721189982252408514748209266493136033290269712119892370638376318898531709941793655381462779022014361370839555585767680928077392364801466276506458397173916303725279037112884550167835445229)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1312213886688638177752510816183212955473924, 348888349833895472655739457240743650671404690061242729207639218197, 17363644304573072858179133666367510, 108191455269, 258733444820534085905225778, 29663967930132247779416, 258733444820523068240369783, 256315298033384224975362207, 42588566514043045442306395345767432421923466333700678916413644, 293801739547441713743796429, 305888488661930279059232974, 265994231816534315302820047, 2525666088683028105450736818388, 94766930143, 93180721322504589901224406737632042482635004844260, 425560779717871139019561228, 4040774121415593948070368319832, 17201503903854231480567250690644328, 2525690273841113098646178961770, 42588934372843269300948914175376955595493206487405654071220648, 37488107917051711396266, 16552347920438370514577544339429823, 418003357890880742105131985640810221782464236346780717757663451626, 8478062353531221751190393032583787844755933871574260689146164292497506132358906664091990909950463]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 28041751035838226799810437493368870143445291089980892755300990469131382577099679574853032747440478101061767084127600225327189903920442192842353983628445346427191478752191704397003350012931406297640969136443534352300292141647689736750658945090505819870034962328237235291368766105201055437997627278737878314527504406879580552168506593294072869230103873266635176391967162102611073975407928416480142155346671851800064636947600787438466820560604264641050429907693848828483190440588485991600761495270653161014728193799891518618815777840542904947378489908516352693652730216637052387973117475137518075490740106217897903160667558600019019387995732167017114050814626861763500882175973633822770850552081200671482797765344859357853808203558074862985930289064676869671008997364137538180602759928670222197919963967302226759621805796572015070544658711746645335900937342741937447167539713337093888617290145375164445543035142167399791488325870343660373119597441470346697756394291258755731545279910130811940095373371347070207943943686502001025647013027612373284235982688383423590261753262157886949208538940240023110419580904424509630510001405189454850126452078188309156519718543252327623428299129163263148283663977910275574163409239931720580200000062600490459060795152901764043252501140183221323106935737836761509642238505697695145203920652118744612726597415597421472274626942148411362846741831139346697769094267502210767827319104803873029602423940761424920100527227990373987575399959614029528379441752012425234622350707488326031088397261805929177769765596187992126356704973563601046804560850705212203052242205764644385290000768988305182307457086237833192003682527745586497349875233431740403611708196487270441893658150649381871756825177256958954696312396967717798843883953751311449339651171793114278129407612216870733824445756710915004989078196259219247258468570640253104161040378284458206455223097315603238524663639700583986619414151590538952166255772775162595311526254546393245385715568866195365210302904169601414097477715515033375239053634120119913842354819770581847179836471803125494274844884612429895616967416201853386368084103481780511040355879540121584282902114072676924053177372219817206565820416762439555046702644119996614781424155324263103818920682429177594507704955111832682935611486743763389944608764912895925479463248510617680480628339926465194372577798735724536862627384630865403943728665350659295210667267017577630940812295349278113229610375855691034812634980839300858932424999724861110301819805519026516137969648673225046669751427340061359943859134796596608137568987938767919368794937875098510273630133121074125826878661416292253051993967398646910107651256983675511195971697036476161850986828954936226513199255593096695275171392673392521201749158199875224199979777035278824871923440273766878524024076641865342507143469301852471038223134270978621322881733745359803692082752553602659219618065752032741551162880733911133505014023200432358531134108332304905709192482437)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3852607235444216146285701437993, 51025481704846237518652883827930231283469461703895091144727186, 42588566514043045843926700598406579555352127002689701096626954, 258736986595385212958022558, 5198799623296270195587396098318653389516651291418623908836, 2515714210007776888164631714789, 110876400614, 304684728507325957470034919, 107653274600, 292593993850884312383429613, 391706724409723447711013871, 66467972062519014142640450392861907956, 2951383252982387743305861766134, 243020065370462155950169079, 104969313274, 9087509970536210232593884373228541, 30550672781120056630271]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9029642873162384822221242740768201355117526712704441218749703921784610570943302480995861043792340709804067057449297702158865106014951484808793305134172382417387781834362235931382709942688112197463560588562243793450226015223704647701481281601185365103398958839353999882832760432962892704406906375554201688905949360331420087561167942973116049337720660645920857035934499976470619915992506551695395839055044713108142194446404991375661445923964002237377116609019259701293426222196028148980049623109302600110564437295552583345229153849517752603876592903910063094729437470684242887608064600708685536380601401910484573344902935985619320502523428595548731605591258482400724567609582146550017084650670661654896773146724364127438278261972955183777936228866455955436550427276782537902036203615107920286170965927742904986555808896212534164746257706882663108355221320121227838584281583921860549321045964737169899621843794482696314853965846249860628999432890514862799362583078878905507512760220065989392416032646781654189763986859431205864370793401193874090998480096161218653659378397602176952288429750437885086850503503575158617019765883882485881994002702166241698475569559172992461574710279490073932556265320441931118124865471571850615022857246601974107857803235817760416404854834209252187448467863847672236454559489953658765963856818130164811946665829450463682347343235914595750498419931026967767495536610948818727614241399074241708366946071440537021225227846020262749805936808026220086371052466022732088952102205143923236697266123129553165511292208332808340467426129641990824041203583045963956105409289894302077262726951830803829950108960985299744892008971133860557017003871126423843290624550354037768461917716472784261933424030933577447021659565298791744782386979984674331966706104502152421488878210262336949295083481112797306962909296892886245605148693892947302374220038449331063457119765965796762570445200418966831744976936610722113572955623659139004534413345302561015026301039159584331746913584895698628568106827010556028245383565014336474031475291730034349156705799835789275549943393865999508089445781492267973567509351343565569511157536587374929717478402986581379844834166820348763264708297289313799521389640195769207925216957691141865217348006079995500196422324286423249592740201206652750907326827125996264359430554211145021492117380535625055001912749602227918292804919574273127743680296688948896656854925940354324227267905084760615826835140797388036705942848511047079638061590593874059095285738279036667072742764058508263844731806889957885671338820817112572156872433460852324951547640418172736045086640959036532639944260698624603283084391550176583376671267615143358148359359365865528813432416053322250773500158732009779537183331063920393697301925515802415826179273601638924235128990582978054807273414679900937147637567469)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3218760170975567169131119123457, 30550672781107170155524, 106579532805, 2218620686590602464784986610696, 234553157216535835264359434, 442485446314837322753317900, 3882274266201572565648580746253, 2674044790368285033117981547535, 2674044790368339082910579989521, 108727409682, 291385362836929878990298131, 104433425428, 292593994463545386056621078, 301056769537962102612466711, 34535655966783263022104, 18823898569095245257308885923208217, 166171512332826019278400225486377032733, 3278875628845800479, 258736986595226885968043040, 268409131148009856605592609, 1802651073611117219816812846114, 105503956003, 34535655966774136216612, 2119537123757179064360733645861, 148890086924983041907068074948745927718, 3624844404021623921592429386796, 104431852589, 3149511697742797231740021316657, 104433687602, 1263270387686394422866683024276859067702329, 9655556106859548166360641834425405, 35714013529371717606478, 258733444820523060724112463, 2119537125529363532129533107280, 702417250936721806210306556525461570231383, 20609424144278321525923135557737562, 31583618420217162964062, 35716752074232295922783, 1361290322284202589927360110852759511047267, 29665553214793268239475, 1228168307529571390227336305795, 3931835397958480483879245388965, 105507101862, 4050619602663697494209477090471, 169496854269100749620051837356223306959, 31581942856855409073371, 258736986595411601236892898, 258736986595200495004359907, 220047818592854934649773300, 3129738506741978384390631070984, 210037658509130261405218421968099745036, 360275538129065881878469901, 29694725366207623957085763255344398, 5198844531222455871604000509912737806774993673471624912189, 26861594243934614658367, 107651439940, 27451241410577954184519, 22432357796295471471954, 3704072566683606282978427870547, 30344950887500448129830162980871509, 2505859052039733415084297690455, 5198844531222455871603997264707384508848784954435272351081, 30343762466272103174648203644181866, 29665697312389158051180, 305895129543883998009138541, 305890702001047134546074990, 29665553197201082195311, 21743178889907103536528059204246896, 25638243443052058508480497822080369, 299849025048558531883605363, 9233602975270842684002914138287790760393088378, 34535655966778699619711, 30107392426419431021953, 2050276550936630888902439640452, 2050276564513938930310935125381, 2297839181092871245626539842951, 308308848788181574932733320, 211366886485108136944758121593788898701, 3188786041964666254, 35716247600687834799503, 34536016320732474973584, 33945288098829180280209, 33650104160454225042834, 42588566514043045442290061792155227375677224352543954042264979, 34535439756613190491540, 34535403727816171527573, 27451890065289508101526, 35716175543093796871575, 35716247605095008116120, 27452034198071917747609, 35716247605085881310618, 34535403626636405874075, 43979037597513015598492, 394124871286943072907402653, 394122509959573255598841246, 394124871286929878497303967, 394124871286943072636837280, 360268454363168795296865697, 360275537912893099764686242, 360275538129070279924981155, 391709233311052451495189924, 391706724463775439332187557, 391706724319651455163309478, 391706724463766643239165351, 290176142427711271539809704, 440065528586136245032623529, 442484413279082224714882474, 360276276088938206472805803, 292577168042243332768406956, 2495986968224159184870197042605, 2525618937033747818792083758510, 3704072566535888221803919383983, 2495986968224375331266177801648, 4159626034822479756852598742450, 4001160040158461779273596345779, 4169481191609535217681524432309, 115170385334, 105505529271, 105505791416, 105507364281, 106581171642, 107654651323, 3971449479215612652676017364412, 108727082429, 109800496574, 109800562111, 210037658152576924868560225574723657192, 5198844531222455871603998643931054270821314670324506598908, 1459290315703071843453439701262126884724222, 5198844531222455871603998076023585368574542799801470590463]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1096137832901383396004491175016268746077577930054763840731986104189855837029548876270151585266087983893901157855867084719382782455876503844295390218667316180122960206947787904602313259045887708434007791681938258144163437955224328354044586098872257579920156378061482376097378438167399284497333660757595878527473456713344610948352472789039642043654854448920922018933834822656936563828864917259590879414036581710975388508871482481823797693826822851362083419245955192036758067267371341824274045887959187859391077980680515008536314088893344719388713070720924215460805846356524423556457328996502608593006003256924688719726680331982203707715337137416813909879462033175929439369403494567344912146932293141105354055983407340863821063668608651117503136733017053181057952820468157327944722064005607969291786584732617504374538385725255723407004346344106908950332090973308528213161603252259561699174903361833253799146167482563414496346157449018829930033755912917119697322519068433501856834031078726866035060892311833681803652554662619995718030838297275230372151326979378865989298734808881591964166166087491346056247088750157175725418254944623506191049491492143093260433721548589440040886082352154464794517463567084804184446422730177832216246836843658662196455795729098651923280874529382357787441516854801079183433482258348453949493154973074861104690246691367943008575253834858930525026980805115250856442686304750492800057162928464404896404574857787339249309732029731484705262772453365446862857534184371934820406724659061815284809860969477659566010124892264655392006216983124323192321762892289811276020854918998473505016160358782149428402286153106459046300516460343681243396423344595992708467859506292417180235143818609148419803440017677346177950166901762151903473706336153881193469211531578183202618127036376628717107484411856099155860532405448439936678100489453756364679172329185363878911485112692595356197983839258382598012968655464339737499472821850614008082369891906513290512669729570320169889641298886511208198118949236126804431732097162922718109355710259354990602060038758933226606401927200079630318292752533369699539901234736425903515951152578954753074495618575878111948839913274648328893832029943137283451826769076807998167929936087836893922219970467625493039083020248635257103511624702423096090372644025196526941705940910003896555474900740152861086248379662898501258788750369789655953360021224482941772508887403543487187430219251360176311541662398208491049731571010530298143128009251081354308522303896765865773660726610249042061066696084215827431398919504049241021086446786433437637259890393806374958048175876005466741685552802562444599113157462030072510633155345216327534271389067359344102536206615598786227465514518256564037506863463539929297128312841445841734420053186598322632812274195419313815080251463915344293553427343237220031440714343483476096401495437870601846063309869411665267419962594579802939155480805955431887831431440733721958688438416179229501364925595041635064706015045918302704821585660379413452887629652685858727896309419546210095006637657936107538390475782988753112661126933440300569613556139478477715462347810979879758775162019278078209242812756772016403506142838973946873312011478874688649098799828295179506857094413663546496337505604757065757127955297560961088901690786334380545246958353047955526730739688814534816246062127464905646909425294867372244718583926)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [634624576565241195264159822351975648052830194633186842, 1720628495585959740526478665777444964474398, 3892221317439218078030855773729, 97989664291, 303476096898740224087367205, 3892221317144070172851502947879, 30181503189442594663347047697620525, 243020065370462160782073390, 3624840776063537419393575624239, 620748818261698687355535149580726011600434, 470287197922664710913891891, 1158843665329590094832985349684, 147560859503678466589756906418345516599, 159526183590784667462922350841043754699, 256317807024809443848756984, 2674044790368104856147001024287, 1263269058458517499537689814744232270372644, 77468820381499169343323848731274986381302760382364, 258736986595160912585760669, 282922587510267605792792478, 136666996162537498058491593550658790234174229389219, 256319577678009333107531685, 211586518321021884226314150, 136660796490092597097687874809248090157896954486700, 249064399014449144450195373, 2040366991159184876707498172335, 37338534119910838017969, 2456329359733481754792225677234, 2040371835126604675848029609909, 5493098640480097418745214026676294365843491284724402560955, 100673757116, 290175256984297008527744957, 620748817693771370304901597431813900541889, 307102579641945334869336002, 305891439870810085075623876, 30181503188233668843732424697225158, 216009042562347957565021363212582789068, 299847992139132921294757838, 3605031317288022013791733915599, 82421385597051088730966147978096910291, 616664548274764352372619098143513323483677183681011676, 2377126589090017154728775655389, 2297835554463022383109604253663, 35863821535683177422816, 391722220017045323693301729, 30262365408625623977587069778304998, 30181414054132545845193612034220007, 100673691624, 249064399014449136934002666, 7805859757662516025648341715231430031209275377, 3238545443411991581266213543922, 67797605706494788367496769191675109363, 35421459866920775294965, 339010902846334278843759622451572775738787327497940188756240703487]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 31528916764028762446768392957268851094745526635350651378589696543681612948519379470767140313650978570319359785656582587362570916374626618999346378952606302601135274387590393668199324198665724748660159236480395109370831701553747044029154122818761499584526634225006615183860037605156015233456059814728535361925031459900906842407541849120445810572571162998747643949181841445588686166928377916022332771228556306303974849469978056441101078327226492889416743170425268557929388831623832242134497654975036146964911034843357182659266818988295472214327223047813858257413623947277726194625245167660753319459410393956614336412094687046736899844827107864731951040249515643138603238740178981125918813606846580087687901297353760209329173085043183173600829053835513083837479190000791232123448694178211411955695581590909209509133242294719297241792717688312716170447419939869770393369527815305631959706776566157149444563034728459330153229809296892577870166208462557085160612943432873256023164916434176738367467483551550575757650835671623037538911855386271460954377148689210910542328540831356465030621089141057943364072724894743852589148995067093329084597254917386553265330622983484141985798080664353068744660265357463179041164491874909165446404090232612077026572277716157601932992193286649321074448302345527687977861119414497656861219805261622452942659420966532212855814718479292299113513300923378821883950945097167312264262294498482417718404853802061736199142400633330047438550454127327347039998465759864792663887050101899211402532989572971229160762643032209725688279407277838946842044794406886792701454894761336631340906233369367512102638067842401786934634336417223121493155046023282001966938017227379149491929359848755283292034483514332886170631142557613096589367961060665318952631984085398659504660693394944659645404449009543264198061759291985958753641615323506351989766414748362475913153567207108081775860148783156978752503420220443551312572740737077656355586821106035910726237001342136502367056399661383849589248197938135597439893802078053464496960817725948305308195830170829977685296030337064613239298328690243341542545952560425841179681896361445287977996572650073971883823052911024381984659266714156191236146132517658937736866704823163364467958065215189312611303900566671382921157208142404694007490354688032130846732567060322573712126253587912755018958928648842794789062151872024187838404096614797888405008544762164476525792843105752403312431454683924895643944302746282637773376924659993323536752785458918753410349761655500571709913415442751636910671018040621568781188923393258533264584287685232248508153734012388225002267302662672404198900417098897434078563778715961504613879223246621084867781669569149731636021242397148280220758096167759532502321645641162559967213332131888979744092751440456426141804940670156566766492695008631965448351032770120678307887639708182803156160444685371891545642023091941252478672719483639042572019030628026529334579947971414999987534)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2287933243074018466409696862215, 2377127798015440254655560884232, 22750609510006955439224559772766004439133276330520362865997506404960903205, 9736715429236663504230728138661931, 2654318744965457776308069212204, 183778271495504391968333871, 637084365715897410975143710536084048224380, 2961290407158742348358331998357, 75775002159884200477032914427408982168, 44597582432185056146961431820979962359515322599778735635865810, 53838162762644259278844265247246101193650908230811569298219385, 348888349711176083805880143873124884910624746826010319149781655967, 67798741551143159560084475349125472692, 85102862807, 2664196880789602537204108632536, 1586074829175536376496680359857884865651832559086542607425460106679709187644498408, 11998966184548207529816548877131452534237110764, 158417933479638714406264755846485212956242691572048416406831262921699072252924705121109149915034283297442786169090860307852993023]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17268424841742486834280822921873697382342974655538498631211733299417422936265830704025141995494468602302179264772117423758567258827802785597859364941633797175573048559065697997255032089589711266000264545340505293734212694489511388078985311576423326538306639429332858028266133203672698870903896986268542384497928683218679411721785730634237548256995329623482839786229512958335187654136772851944628355636641187751394553122983042012471562676277454453040503562734978962835507871279697044132553136447589911324150211832097508489211003991471439159903165591939551753798008657503194360381117310763230135453990481364029837517240168758387082040794044571891653892861930982524780561792524966273956754479591293923871006080143174895605802734092350476373904263537457094907710839177491401570154404501739477561160227379555552019578827044019640534445521878991455979662224073269947400767483943533452282080661547527559089812356908324726778483607033538085162628852288905670376732602535938387937251638015930112010359422259271294791740488313057005881347972388998265029048646342995896760337456086962203898778006057254501991404786301528277146817074422129135838965678786175112349037724067424264403259587571955258181173742024094880589622818253443010864129497929481747191020608765121184256260109167131579652295119093521855791393421019235147027248076774500652503786716272244782234763216602324972888600775230112636075311958659444330615005757003563309013118702938713077493541434170789218523739945859581331198060562892335092626732344863358780640630450870167159565555045275180598860707205084767906265253133814281215565007261947052629978760533969806958237524609421041283645682534419575819669661219842882157186506759251844213946474593875086582281855986920615362251338478465574896727818776418737560047100936433789932277176555887482288332733437312972807316582850010690777869722589601598837868967419901004586660631493753020843025601870150473150823559296047192437659011814118883711257464811849134811085811855262686097500487215315047783580779165373265063694156488502961822089010543261563678483072430611028208525997399429501053641618089304761519769042227809147745044774910992505653043561908925800700689751797898798381384098266716057576014892599205466230259268377604118427710788202989995397616504469296038278713400580782002531198896380160500132226402475416409423446340348520816714329952602287219640569246656634590217849991989430607437173860483908162637546077233433711636130259764116605189392829411973701166281733350490720170012588599485234103871853468234553069519433729075063461236927594086706816282085033174770146612650694222857183841192370145575114758600277802472389385793342689630062279561381591038206659360089433192866867086077846189691152031782299347300079040881518015886149832414122019177535203720812529794400145747818171820161564645203757010913124)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [990449964898686698221354787372, 234553157180309120783688356, 100136821413, 75775002159884203428656041819078075054, 1306839825366418701759288751102272631087802, 100675527355, 20367187177564253004498, 391706724409721248687760092, 1010279976593601101029750252278, 75274114544049261465689151928267139237220438156073, 79763173043892338169964794945569366899, 12333151085977091585403073155769221, 1802624475472306181755357307837, 35861587481961393759180, 3238595022211079057384163451853, 634624211145230372141450154786110639118474346643235793, 3713972451955280268376618771411, 88430305592728288377716676265926519107788617458658, 26122985765296036717539, 5198805613627355292403359086348109596697087851344790496235, 307864551527075524689498794925316324839378770052279430531836343098031077656084274191802598256359855710592548991312895]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 796421131925641514782655094033632436102504636579360070998276823485221224873872163793200272053268248889264972042036196220482888406813996547256037505293266571680078536413084813217148854308548060035164518788216864083867844804411554536663690507475237068048413631660490653397035350807956876477662315407906271773029835013211121204359652195915527518826253823180615837975704267244550484628303828188050622585802378831504857318641944542655987397557074507193775046576543197048719128473519812849482392440622479209207695968242141960752005329466063607980810056553177124638411888780579616722166409547407339819724212679587718795092812178976775215684716934142685348828267204652110932040455150090363721081197390526769124255221319683600116541312233861106881756116898961174265358506599232032457437202592829842828317122622993389917563701340948836223712711630425754419549463821627630270664933537795686326566209337367732383393280803339872791046652515788820103829621968213474879049615743552555757002575741572541956448732590745203838268378154268729048058858934789918761736649419403132854767082310860257139969306931964684440318821052350554643011588705018660372965044936778567520479550298860505474064628210009424703233509019007390120039397257242154507912721169930828748881290851262702516316837437801881108532850339968045889948064084580011522623572717621639881929240713187316841468474603821277903898891423343438260468399983035668476185954130540511906524975599630137729034373772675886290708765374401487658515177553231523823446527191739411796601492335942630319928145555635642541882532126200885540538493403032788520351542590923007858295757616469327620334309492540614157202252746426892308312702756685788155748602803991455310663268349896959260420481510947576677546993580734356884249597014111992419650855130520825297685543436465589255523549946682363084224673796831608917817767597323041279541745044580093793997006882500061660918953254646086540909235346553924721585802346577912906428804898850642990801912456874590912623084644868714718552716338056774532369215719515387651180558494952118437169821204728938148542968409399902443211441097505241224493883684317685875200408729862512124981851502265355636003020453768759249539577103905220035900708415317573427208591502763418885991737405442521544224677225456654529694069590340444839410465294612208964865656878075021644820634678023295483148545613628615981208449363082105815916014822943635049319964338417371897226694929308203068212601122760100101774564682755764026928910437630219358331085657544171388388476969383360783794236247104219949015185468636775515124595851365559778510682956766011618054997151111491056062657245330293771912670282242435552128297970984674572399300022298705982192494863071308450058179467804221288868430665053099048483974064736353267455286632574450675035528052421715039448943891951832465823242080541248486897181996982103931113236)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [132937728976996095905237555804241798171, 32912360258573954294813, 77468775774564254411342550244424447365671457039423, 307101103902419450455401537, 8113766113658967503674133956600900, 1197921550269306832331387741056316020794439, 305890701424586384390136904, 30403891393886753727563, 9493247285828115549470540744270930, 31288920875002426434643, 391708052719409743851332692, 2317701840131405894507065582677, 2525691481880083709700234355798, 10466902015862365026056536476755037, 724409368369281666443966845871567887633400497686520936, 292592666009710918104392810, 31288920875002426434667, 3238545445773174822701036151919, 702421903883863010227384796136472971256947, 30343762465062882207128395116651636, 87699644080470859770667741988265715656020093019257, 75775002159884201214542290442038617214, 324015290136468246057362560, 217629671805716091384767617, 394127379954049710889084035, 1121687667552946309010906335707267584140420, 391709233311030461262341253, 9493177961186948621889650984887432, 394127379954049710889084041, 233349397241859990731269258, 2674026653972053442684881413260, 2654217195196700223848793121934, 1802624475472306247728739591311, 209168371533777489992524944, 308309292104514486720832657, 258732557214833410386109587, 2099788114225474763814206973076, 391708052575294555775476885, 83751100469716202791954002869844386967, 28484096845770111624345, 305895129904171968198780058, 3704072567569050066696677303461, 19473430892327972900689478554100903, 191032713370301915273569448, 30403080825132890399914, 2654333256797947865103962612909, 394126199362431193037612207, 1277688327395888107006993015987, 36602538036926642267318, 27451889990515201221815, 3350920026596517048, 75774839900607371263579413473455940797, 3704072566535491898433467000000, 308312981543401227085128897, 249059971975841693328417987, 37633682029488774292677, 30403891393886752810183, 2036350715449477434832210534040009095718093, 183769564416089236527588560, 18823888654691498031332027070358738, 3278987795137766612, 3852607236182085909234083800278, 2040335554512758104694913443032, 2951380835868942558166813943002, 16234269826126759535836, 282904876023585360170099934, 249054952732073586443363552, 35716175543068026152161, 1372172047758077447449690011728838809822438, 9006142607736556600950038554879209, 2396927582432289169905761920234, 209168371533883047940629739, 211366886148364258593139290690909316335, 23413204213050325209735955714329372324731370308442205480000070121857393904, 609858453048824120306032950860796936725746, 360276276052869819249632502, 11954473595136543180344743175457471495904830711, 327633951208138468027999481, 2674048419359407176060294604026, 1247978975673466085855648523517, 10223433859152976255999048031905024, 3624844405054641596322871190785, 3852613281253977897744366380291, 31885126557318233881824466203387140, 360275538219137874426045702, 1197930193171867273683174385377368403780874, 30343673333380053605705413025572133, 395337339493999567349425469, 1263269058458537306579794138549253353121185, 6106096857191828344178083501892481681921400530979197986292, 3684254645279851787739065132533, 30254624028460604368375, 191032713153970793553274360, 1317726204437046348550947460123243497006586, 1775055065588047667294595952015859463693821, 20446768658928720093475062117377535]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1441643186366744310024314420031708234724424268568056203833636867474092059478356132811794648399837127058709243017368811799702921863455957639234000425098513357340190207357878611836127317640184780574523808068858979397367511192546235790611933879270956075659517681446453457222162005831445273735754375036670342096563037332113636715016414365819730760657511797803481573359301089453043166363361616352944700659856610028375431962379395355532738634100534594058460668382693993059138355697360581519339085869808306213576748046557830370605200189908317707190363784121514277524298361519512386308444354804842327996865987929196324648594058321247164839548260511633715148271885795429215138683224290700210306238609637562051634091033543963591453768832767899307909067336119270621259764452551341779326992885158279716405728662442589240750131968797224722688805990617843296453849080520569264696008003653091466714929168562724900605696154377383490592007203075588900153850805802573324257530285139084836947194775942049641387849101864804104924977372834438662431163225627312372539044720339516998954044158519854013157152586724286078353808316788208523748716998172407191351659948883833704125267124072758326569204562577366431557480139227127805325155438503472660394611797503275931920814293181012011956703641475059443782811708116598770515145278008352059812256172007271421220539139062904354214891967924379066432515008063852656378748238501388008003390740535973777585923966972582561456452301367838774278714150297310268305827510162618783276916610226896720053901029173014055042873511611428858670947784744682320004001717959783112802406454418684998790584254667832900853874302590942587686306859417127989082042432991657781866884753756617138274286013460540085672675992377076600865823070408011904509236342081274016028477553195773805150885915408313125411371935935441031121948132634434174915542160870245258357054285135943610979576101695112848259723465594908914665921722357157029879168728571916052970165809126111677367632580229969013118196211459620495395997515149329498460736278977532035464061012414611006436110825284305549366723633529870278797807613382974367837102154392626020704811758230312368035954259908497522577287657591918617573007651819496236764471358723807478739567737613796442405623867245015386182809895323500204143815375576177743611397253594029264028400453234345017627410816232786083882628468715391107768435421024218157792329194262877739891419395700364810349103242198132299739827489489091646564560453524654816224118131124665324199723724005118219051277808614674920576194307714610742055673251899382036496644513297015731714040543007582476076214929704006575469616371145228471792049279215648972321767722893426320851169720463726862198108879553668150669900761504657189024775865721965624773832955042825021418066696871763845869693477754088685672811547329809512881953423211268414305428070048138741752123728897739468469089289569893128700897370079894503859497297196365744438749748618890035815307948088806778310656407336546795358188802137894585533909488412395950510251023001144616748723511472397622540386699804647274504857297043470688498334271529364137972258448695476537867190786977114874047626982988684015476367581590526893656517017796601282414033532309286348254788109426740458782971915961757597881618968)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [16308968798690070030548916453287504, 258733444820338342770452114, 34535655962350318986907, 522725560675317945662759330870796363179702, 210378477818914247915415332, 470289707238377656168064824, 673537420848982120299892143828175548865648993849747369, 394141547738060857154971563, 37488107917043121465261, 31289479242207220934574, 2674044785497858175913018206127, 233349839945703361250109360, 85744049908608323780847158708616177588, 30182018183379712534004829658195893, 950835883641554496438696880064, 2228398466664804279922748467139, 1350386658705765794680960142862573984196552, 3343403667839662164142505140004407950153398380760742249267965830014956, 1601272917154674729838614182140540159932568013140128613083570574417319199038540235162865838079]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 405727178112927839118892795157097423399801094039704314393365789553702812570990541973102021813767595191090281010047364839314894484561888811566829512449822915712388559683896037923753388651047537932780706208649179208214224197622093871623418683482426010309468522177355232378133456160025550240057150143764263772738116463669628112900035018080088947790378183797537800226461348596559246480303549541761423449881864135969781749832466476929185398964431488649389959570923805758786300163700409742535965110698816043100498877688650601948174109111942036820918001333330990445207789521646556770171983030744909865811682639896613574316800000177304818556918486310438270255622765538602187052644317749749526052330735007498838787307740530477309355401332737942944790095289951467926138927614111207460431902622017556864356583621555727762950479255515443456571017772171007074877048453929935762101083236050395937509766164163440203697921203701129961832589392517981848702523864958475952591498196164422474207052634069061845296404518096029549157212660421027224028501144399162071598440280902654248044819008259447165901685700709642532093485874225206947947896236861928830851354026370017316380910903137990646389075731432042348082948189174901131767421041662318216673547344065525921130308761091572529329858890101019431944065645505328305677716110798381977627119584435914619720619037111586470719033652705714676770623919508038475699095733429210208949263722606974109382232749708466866120980258945597854124793975713904476930450614550151060055055977268599563326472186981536550153694931500521768664168360065087130492645907581726404116429817276963951459039010897376774060256436631879007795448476667098913077178078986614093348161249163128808587221479308509538241794268885467074567066944563056642247625316546603684694243887170075170131043486619996556234937768477296084216753149662714370368948029544297762196052036483474283440364302734790198644054691409477292541439308419915608943354995552216584280684168170754928060216352963496885694069301052101501890631153255052735799128461132926089517123920853318412524260486658202682588338217456562598248250847439911665919170339447992433457285565732686176100023872523702095302321864636089648212396040807142671005154052478834886947845144122237335042122698102571341345898574345687222927815939180686200114002149961457577654768937415348564421912098301375307172068017593132651437079564084445707600209039755526470305883133736482575628593314078865088070654987816606764391903734560200331222913683443937831382730248740058497534644797590821806235063367448898116928634286409719686104619485753983634465948198263697182174247595586123967781234258050597250319741844614980174932027284831584685099932647248501644946960697592309841859243743562248014954512286959212290709000405487265788456022045996817574373114375442221126579335172486501364330771367979514018661930982503776460178913671075539664567371059304042965134297233548721220477799696)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [17529692547258647405351537805755406875011393558, 147556802922704397307050063075993954400, 154207648737614417306923623875175131243, 16234233762133288855664, 272038565712720662167464049, 243020065370462160782010482, 249059971903957827496388769, 673537420848933113657529547657315394855047047965747420, 299849319980403076357302512, 303474916162986726414166309, 5517618551594459947297771986255248912053068372712054237528, 308308848788181572785252697, 673537423212991779772386800093614768162062800435718494, 5517618551594459947297771986255251331528525488014766811525, 20608968492866528388149594242394502, 721432659057582564809998030649268313887039340868446600, 673537423212991779772386800093614768162062800435718548, 24849144920410081942642494524227358640317627021047841421931673146064546243, 159523911366668825546881601685726603717, 228895150528053205009644052788571481889866476727398579560570646756447582857692, 8010868156337675391204167938764333011628362354476681352170295307377176900603287126943930838854143]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 24677084713374457365017018258789622007061077157368296564319530169718324107496466965771232647827146855316148973891005970918354174272113302781293149158691446177887397541811276518727886171408321023566841963927838084063503220541712946431822381046300279630936852236209392804455250303533811192401960790536397575329112504074355046657764351928246689320867364790905383641657950793375698132256131952689123712480657748324368685249650492494486161550299128591836537241944683998212743580764175846568316859222292708327115575208890277737676153721019461494846241666795939729768457923214083630443201683164508621158990343845623987690779761744512094583543511546981429705174992069559701437306531105583499459244195999293994502013994899115822949150518028005536159146741240275234869519954328728032918410750112600537882384679021138868191876755526871364017622334510831024843195840709510143665897355565146343910941494966878570691440431875508052523621922765059243092226938495457378226334182502272050760207263308834169255696946236780858420600236759290618931093354473845634870106363111885159610642022882805704763602480349878640783602331132100933844169861423165337243440903982833017333466284862801751212560392035114553757518829640012108099212291610784826276222657292074334932015914655602606756234787111742958718237429070001202196881635031673804852348824935576779409739208588976388328504809040484880164542431088053905441886628649184093443234577425747739634740079244148075141587404637691598121271972016711345381316540287753955402126332928401355058479057645709881252816020965456856598077015762300022170392842904444761188423629929591000873901198461105203186222502130457190464120885256511000222426142894714519903297859397946826949650627921261832326317327264035530515782323473515788906575916445820344294584906239497203497007250154874725710212169340532243889036645866003004206515369228381813912024677024646581100220687957578826024029984772798985583248466403799838505896960430991643395253095195397978733293866479939520714343232640414240056399928258803102789352866001145336575893025253500711493402217698816549944918757886823144887751216525807087915606976504105632561813010072343775965030335203489507294248268189914707910916508122525676264149915384685824751020305519564129813025199020049237257955650322807277469898975845013788543076887072821113315512448786322746518052560151103822598890196546371764633289507695496447895442945060607292532438467098145036142710464901390898506848372748874637313029102269291907004287484742269972619721102682038885384702709899916025466847390191038138997723896971358747164724582314398073902252953963737826068271654812116625085066052092110816391963392557618257830270209720124439546762815445897520308475133716455416067217897596055666389314382705389071472774626324596910724788466638858226467409033859435434649015852622107044357547464925555483545755185191197856345728910975072971903670621451891416386357578353030390307862886360687970933)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [168830779581077659378291702577694714641, 166172972904023737047315053466485697300, 10466802967356610402755009189423895, 82218923443473278690752242474789895066339538021162, 1383044465959060258731347399180772042025772, 3624832313582800064208767003439, 3350933222883732274, 418005166211212789720979300436740012156307459982436389424290245428, 155533956046569465811641776205675801399, 1377629191996698175912804582995934023658297, 123632484147768961710797145768842406716, 97933470382513486427499337, 8018705170814221354296335803289905700396061028258729601882, 9456343618632038964629225169308131205622999923, 42587585612124396119631086786332765728154223582742641862159226, 1119576032028615967079358812367712273818126426392406912, 2757089281399314674948685845654126344836367884813710425251853518063834224662817679, 132993647352931045070842771, 2040287197036711082455898467220, 77468552630999323716543766859320373725164240251821, 1263281689045263281408094284554852817841090, 23413500732963921044929009631692226316477661019592279021399710255706188772, 256314707377250719224179686, 191803398004447024022075518917856253024818271101243114767932581096682768739327]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 994931835777046682504720854111698843378891165377173887961649157939159909158254914674162721734343852082147479451711705162345908154712091353356223571501740595258971645918356441373902620492951984907363332107859452929571187268537145621570642485451800610070786051485307606582279187262789742028978358693270341395847555354119466767794230523648466061435610847442459028381860675904226501753904223896482233009050269689624869736557031425682069241226150711840867278488032338673884230320438677506140362319695218300236398858699241970548150613957873098809429441168238881307448515170923493718436137335781500171887331740780981050228664654635121201020662878170990492727325836656723168016170565207779144751583009027793694918223290522215754951843002792844021728733911889340211767833408351313593280629792818656907350201743349909079719477048474898816779421944366000650665518346406758021864115166717482413962045243788626648775861431712116908372999502185755202863166477896655099536634958512784618951591119172610552782087188162735304360762614125812062074280703701823087936186767264772324343416098770192770746507957184699069625380900746699858842183811417645553231559866703805410226065327851931515430655194189116527324594636957688498298816728266881202456672563318471530850896939829214844832676180193491069476408886623910703066443424809856562348236189169015291431074535344584247027199502667359539470592607894090646463079220786101671128015589563059245028606386935034077174454354462463088262400108797044744046337106706565801076986643150009429867116556581129004803525382690091150902401323991250189549794982155291790840382381888651277084625424069459587731104036744128325941063063993642967369774750397502695258336466533764138935605526857544040748481081144727118716979347919319986543264061161045996327408713700355407257271705977336363058974790556212477180084740402578186719637506657792214219022817658763393607198330638383331063421199079638182520117505277882202939772728954018789232801976275278437014315763410432504410954115247060140223261110389604985281070952904922451586461441698607593899025860236713672836120362627169916899485069661802373216157337780288436080075351506495488850281978999686597388129486315245375441664365013150044283234095598861469411302266758944770396684047058517612112208885551167122508914200960974892410309907674438864153576022538236328981922477529434017943121481270639913229773886116293419917278530998364889811026813119773098687231235858047414260753433497002201319039536327487747048124406107004398112942328095334906203716168060388394545416016965175565997697547265756128418368994447639685056538433086701416082356525459114324541789531067181853314635624941631882426926869039891401354398183474070572084030766792808275758519047829771802197407924813649103272486735222847337212765876332445201908672170874197486312396486606640442004614221687774313943511507217459767115756705519032269910175037564257)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [154205295978108853832203923483106421766, 37044413173994922519559, 42587585597158619353362640903927033041139485461465892622085162, 1306838496138442709371621915710847859371079, 42587585558244311293177706283983677197884681618758672725748974, 2112613846617579523868676780259128356711665, 381799645472655111198872608387344125545502645774532924104962911501, 9655506562658361966576625225248023, 348888549401376263379269032172531638753194383255611872180120759604, 20609305273006161647842564264963382, 2495977294456058606493878463807, 308312981363257244137794880, 230707383975598363221091752630402380262435647766251381379350700007033724644722, 82418302225083346491594340604318231924, 394124871286943072637791605, 1116255111355068604074216285910719300808062, 634604477260182450908332674572545430326115482051456420, 19473094131524953856144291348753830, 45200576577516901219561691630524874781831150927723674512829863, 18986385628099578112956569034927530, 32617572680949893148076, 116983747574702298979765936597934550461, 91351703142933804171565217486950678027738919906777, 8378027594782455856261583899810091835612641857142809775685884297238639379627563246538345217961471]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1261032199969653513133196063920487965962266280636519652499630270893250174160253835626378788355798329974171855539572267228644020862450075395479396612940287219253035867403920845927046318389261230527862992333232032937608387432916127197114633515062140691688727369514384457773981738882261365777956601169110566201381237190007979278099328642053870434289777316077949144442872949565931506234189827736083713782983790774948164136893186643796354152623633884025886524128178802358685742273552557572543870450782690916406054285284526996767320800365186098897362176830845539238205851171668094594263279112604375169291237583308485776516034950211997324806819031161636224846023908350842717318012004098541795229437061177808147902254434978029169001533864180452980315168351709597153302991287287514740408635433195650862507735432980523814300568563765627998259942285709476790590134329054491904864344528409134536294103090217562882531820798759260270760543978205941629341992566864491952977485148375152938720016625103794569093187414507308245853475807658471923250018145280125101668822822580618645040479443090869035552391731896788358803776912903986702278761911506043476903618676662814261384010298944356144277884963904929873987192428265244813503211185251015730799418218011956970775087762634577575207294457433351003402324678351585548112545572580029256709852167850258791568739257986143612879232880285858604598602755754581688373239169265224785046695581087958352418461910635828834327081772410035653048144522422816968775350784287273600537066935679250375231446916599339165582697614128126391889515322787922952872501858671766224089840007018094033563337616425594675115177376741153337479055758187841435916555299730622159681262930683646662646109311381411218911573167990238742463136602307763037968172654820295612985606085839283576390497160700551484448966409106164185963817890961686114656447493084584063886224565210540097424328258136097001975038235300949145659135720459353979581353341482556238118246407773953233197045106902655714441064340473836302791920949179391810319453346045552058344661583784842682577506970142710576297385072661523306558596184494198559430798931017192947915894916296320166254723158966035556932528098937042472889683680559415295672185937166300524420990441991253914977929049875180933071775340806309419155216982796143854913401188490686598196936412604533815207885873949499632063431980790692181440431377493921862296865317945083451770823409514246431760633714567386339146101438321110002525246151189741052414767130133779150705585773940592944597729115866344130535267534014846419074434760997473547297312008490770751209078615846933720907456093486973254661534593831913426889884246311418386233291854639154364351629204811206093807272291338802437548737943154211425414627021558030051114202407901651748242336820224128893633741925300271398947855538243172538425827467391215582301491651839403323544544950364589173480249861750832)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2858045635979243519717905933424204410873484770659578798467026784792159, 1306808585912270265159905597955025409519204, 12901167546795679305872648509501030, 35421766215062684905115, 26505725851047086474967313398424129779920114811133211089290929252589809416, 5885453424846582707398920298006699982276840475527104343926, 42588198655241726929638955103588149924568190235180863934869380, 299849025048697070887612298, 51226667779326275861614408185505509008449391364559815792045963, 1306839825204208937689302192090129043402690, 45200576553569100765666849138568846034150316438396477846761444, 348882523383740227007691724637879178663634871103627278238722994155, 3235542488005857355790810596941936974975516177124384081536932395790332, 1719472742847684144865144797692727745436635166553155345063589679496002205601148927]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8742291691729625253107094590825804318485662804089923196043377045630000509346014988494831762817800444933118936271361133198679334316584111660606391580762784008780883576498246333672027733648202708207085039515562445600775611073356162696108768251998332090710648695532878064559810770133056294408939612022660224300187218051948907753067767908531923892448889314281474356141021163868977265728971644443073781530915077683521772087166421489721497249295602062551961453255866250283025742549133802166570686720715882548318542140399880679701369445447026322795582088760492193159479564316220356919708223477515516373503784458415246660329566247495716728588006810144893978079694208589952632308826134074683679228770683349828886765456917240678987194544863372172897495964553508551103132227911426265440628430663064662102237023681520943423669569737049997835929751394182108831239915514358729021790301305517537628878975028126250987123083392280224146700463533673364575593921438450017348951359724496791703216539711570008457858688514569401925810804267479756290871536100158493681208511013237357550306557767164950631751718278636161740210173653059020839918703753147069492351972187981819096608490779561865298842327461760525003888721872036629685611655590371924985277940179445192090217604638330877258456470965188196489175596763370918288473833319860458899110615285616020684948097387186687640378499510079157381157308772460297007354516533461197864214674599136018743911046846156182668765267846750081452535261565993811475272162695823243048040658187602141796421654910441006367499796652783887297934630604369135863669889334577231967734833639895991051218680753673379973680442188703684185275998282791843504531204037290392372548228106533576812762333610833574986869183725654879893361857036086752139825329378812140280507624759310031371482534901753359729876713476753018367040365387032577126052044001770848146310364959151713596558994720810951420547331720490364832279185170348386460489537555626222379720127097395076988838301876716313008523548094828438577101923298824455359215826542951746845553111664145464618326703691893230551052251330415052960709994470041684986313287364968325765380365443760042745253482408514084447485207556104313554073571575149892166435504156476317929182208660158898685329239266712754719908059615533322169026141528935541099667220952358691085916934466659668629905101090355103037069319996468201648809833906811268888472018083136954166066889156957071601162227506115710939248470662387829692676848231407671633044790342149732370021222753586597458109188605222411167620365108056058928346488933801593018868275884833565068021760496926738415895598455654275457826569783531904154782135509898059681171912837402701927336976817197198174953426982673865101698420961445468228317688741622092698442064267996701484474736777501726749551598520867611820760045475143780998814711588756748005840713339290324807143174388544229638880177658323346336054102484155399945337851744)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [419654486927576159741475178726586746797182535576819908926641713313, 5198754718657437369340692761668475332588890365586974355635, 5198754718657437369342686603662152706398246076177394872608, 37635375503903801422114, 308313424265258995577434413, 1377622545451189873696080151643807203897729, 308313423904971025387794837, 51226348915481646379754101248326787257934051252997845976265110, 51226349005277768479002107445679387064855196263677997349253601, 51226667803274076315509250676650221555270500294204429521301986, 1889936792927852791567837741868016914955986776609754680454302588022813225055072767]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 478703149229686982619954632860139482864817785204884505908401565523223422162880383488775544760170753846482746165936839751960266456820841299749208190574453734936973187686914988869651854898748020021110131833242105322685643678122950627293092404185251984807243350681298839984912319690574594951185924243300738508045671003631236269608585358326876074545416981155555801899569955838840793641786470332243993034082046722234630472758136310063746316591542116387613239959499736574718259319150671217821298978331778990874459394458572467745544988823810099961389719705032624601973571679473156116063497883588756734889792280392994820681311341028021513351676556247098629930283663592346742197111556032233247209578622024823903348212360139711946941515155105201190938277543242365729914328171997983356542877513578139036482682036713305111605306917425410568045669436000530288091357527395441783269014952953679469204764740107667741295138516717252868452378467027223613751210246813371450660266967367753225537991064346329897358909102459760397818852926499756132897443284138849561190056751295954496494473234273614817737063911721971839561808318046901267123407219007549528639955472712493226568118331788804828150420810936902190939067990547250887187632762187345418103397855187365631991522486250732249160401213060266648098252181110750096975104632880710011111288692996898532580118867402868337609551262189530891007147078159753946509548144587817994842915301509750506862340877164721484825224044711117453654519687781599333919032479307353258787068699169583463525694589147798583485725147849009817490413489386279612746062641712473954778432040270694982712241828241220260534005167185858435305422662817579464404851313467283090770235939253799857295468471328650167776135400555875620141689906248787816512342574720286759285392095268667547453453578445864904613500973692455576493429748586146719882880681379715982462105630782240584541953232281685458490818623061523583355329786551737268447238258245469527628723217108094461671440822577966301733922209054342100933047875328847903929611434079581009228539864355792825932720317962102679916920948855537269477986225961746074421988483293151153985861995272817964240884264612106880254498595608511049840553386413486884278578615263857361311256005288230902225995530538578615935982287227529042154706966969236714121710329144169357103504785599573909275062349468182114759611717580229218114796308972134276823147775950188489490097874489189826992327112895679976459552263921754704374354373255413433513165314258741969211195637093618054096978153200690529907205669500514717702823359443221787976610850654160251893381105648326736504769858471060080747198205456736140402215881095737582558165750873405282941532780694874138452239186079856126358369610841305427698686404297125777169293680930538529035983557780780612330618011850562741085600508914941366928445709370133647756023272544866054635532211143070090038952758681941267056872)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2218637619226517259748265964143, 2218637619226517184973420638863, 37486972748228020613816, 20609384501177530349322357141025491, 634613613117362960121594467947723879195025778185515832, 11330003725600107447598137686883629242635498300, 42989467287662051580581855081243715675039344269950251711247226, 305895129543884000156627947, 3235542488407910551090770804953083930434109565683004010931077251511277, 3235542488205743670493515511018349297760590941258941518136646021067758, 229801432644362706745797356256046704873112606311422208726436100326765984396282, 51026487129689255728800372406683143274026839025369804364329983]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2189742168815830310324209819821115668780144365448718490662061975298433622965650003707216010194248808397435866824964422874484409203127203205132595632372267577175504208656942811105115994983507725622060421389442979265023924218278068084592587488401618894676963309669911960600913688418031182138793234328039728441749191663744983039006847619897626995452916066238529428193358352227260847165474324277983488889133355337146299928278324163853338475529953280421461163060608573103240213857054113947968818257451955977507620781428635075701347086176046248510197505375664255199362418044269055211761483337920567184728530979361941583227601889441612337122890121821034318434465566048208835573716627581682725856681416111132148556194761971248329094448414023609258637077464347342452646758361223599725409223983452040522818185591939490513047231880330697203964559736138514897946127499754328242646497653664149861829291203241909297560776174774263398030041681349594280052140313368461756235593079760154761703871129518285096094073043043094918967433674115564867599047541637277570492882767859079974002252567870643749373941796323831693210254746384268592826102611347425990320984557627952886136606010333068780834038432515423387675147130174160875930418304734018702641306138006665725307580850971904641532369775154066048908861031363928331695876465464683312175105302659193901652535171708332416483805998810173459404280309752011362944696842502021457206271466231036340610697519777015054161665846907948663240399472060783153837192902593526184249665548946727440349377660011955366993665391972610773254859426716171981902843541832081792150294288187242435059139302755090715196343506511046601945391714705869551335762647895674828430910976610052972787405039079565532249756540416975846660281752907091784296002867707102014017662984527255293529856783214900395359148479524737169780867390738020439324066772424910490946782933825381194311926344193840633566558564200986802093668593956438952598082671656491297586419442979166434642873742716970731816782827155472248707807248675162088135006982247512167624812543822845023232168515405995175042303647489730360913644356255843653762167162836620184921663778340172639597302023934958888894449449675389935143431416227766116765726961688982954883414651002886347175486609371657902868908041453514650495130674586871345899026954024686680756704544327558495140147364457452212279257590404892088967493665710164969019101224316135500901811137056516917726152968313788836241670476751874654753575083622963119507283312500829579715727216777534979959075725118922230314872538275330057766671581347131529377352386587218730056961931090164867312303678462558415982656283655345626692763875349085886720147298673301008015673639353720508217935128514075387221129552150545149821976700125554749382847269936405763465447579754388200542075407270028662475932217657272347675374382344359287755970158440415691101803264499896081654704428740657404)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [308308849400671124255126704, 5198679881369525390638348372699714656459203142383170925906, 5198679881369525434201137640877462929710190689026516104550, 2858095004731573785417106658176117325604062530493917489316778190747135]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 41658152460666836692692805938227563287113583878205352556662471265291285923878191210978454416385696602160015610123602957073343195887803125309599573239370923487331008643290416086555665409440096809797945271646250503262142388930262797122500594401128952590546518644168971112402125300304114725894934079221866297577086424218262181802334210799816868618838773917315710760115816877015861385220399444173006525865695543400291728033379122569057083265833844058916974018724186705400321698086604161371444356039745068645119080447661696833272771578099073082803897142298320846604380869301121354693853223077464085662838606768263798205349878589338096667684414316500764680279376230091104063540345358983498356253387327059461422128615607799822394609594753334028429943457963755240150068315967324279316410340964487906797440531811922624108320450865387067670110099849547767453971521296864073389676228004491792428684941534984532096612683801116153515466291255551501077398554937899120636497663555269299616116554201774484131772896764833649679532155831145738516092144462337480522750866683326695634445429974682046546549890931159221782599009425512351458880878750565406139197504771559888305943658066342284250807539001016226333937303956828523083870871824461399334667761403676790579568896934733023075074817044777131851541634745967077795526901532159364593867780160275101753050873486033345666728707575119639365307650532303574427920902359227349676721731623055323606048054655192951904641711241069427562470929750181517004871493704933055723190902166045129808802533547715548358895958866471634465900506590089607939103734904313608758768945835265108423734207473738497122488166722791039570773066414748818839027289102216453359147621252115711574730278808744895340581327171586078145960752665349342331110032540600934973565651813213108117976130830513149034245199041620184663312497113873339519497176528870331721656520433311643246949987101315641662656621816830314392657465633892327058423124471739283974209313052511273591882047027121179814554313058190084397046526061581297026990951193201803987209226239025633911470809781962915050475850645830015191687488022848001249136670774929401575077785968420850674113788392059171366838873824173932548016507552972161191513487045873775032571234983280441633416136346729963491416174926355845479842335133965817478205113575851410770687074162146002546323811912717053172470960558471830548877788879672808596416004498906091598245946946567126902939888832074418487046361496718849368449104833851171176697697562728446393044051282570648714391950849476072600182073710653675001965667163944081920886105205834994282413104644884703708922870031748821137388000083201778672459818533489451684712822243528727987637137323642710346943622315201135171987090833313750473774803924026325680387001075074591115600289462206969434184047007871125180105133839068480594790166432500204978581467254507190850551128993530643901)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [10223433854317272815388953709819576, 67797605706494793237923626397443765945, 18174544514053988280351524951340733, 27451853895729230067390, 249050525513495896150980287, 1247977766009776708282655160001, 26566410305553214092995, 2377115705215433151441178932937, 634623843628911388728683840548225160694700176855971531, 47817581772867621009103, 2858004487316336270276728504588772555458869798813458338343588271961817, 75775002229211261414205252001925084890, 5198823561230116140268511187019874905596741387082099242715, 640612714104193746846436993874142015022336649088906972, 20284608439066119677915659973965556, 1764183315652718488655598289399088712660726, 2139855048733434552319163856003760818108151, 42588566526020052832289244798049916264637314267236904896739073, 77466366907500108125684260585250329313599816120319]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 114449062565620614845267334275850149316343492333810578645936547068911208474380795704959431163923558366609395852606694387991067764337246930679269405716803680312252016422099078019792580456585072115341792952876001624001763937182685961187882200498020138264423876732785983379196868574852134793369783331465971812701516198570273440069869628272612487264275761732928281724738504203839982064014641884484026976455479640722776052663547529446616318862754081493424874489659259924236853497217187996671855691218123936328580163829892899366429571784683754292743035565675052402474187339525006592212927875495360064865011286620323966180641339535170435813258467759342926735671277327212943690940511490172886223665690924941049335213816182161929046181317745286960029967993037269244567970187364525705296540839936013040747147683136401170426895155515936911716144809910667634660838580511399873464652213141772207324747413945974542390192986237528291800656703484767052392368429908447793632761694943872148504348543003816145861843858778677332595004991789082779142764814705924033384174909706085663148425534779704957211831104557088426719827204086998903254506423628251817370838327326122363389883110676288916914950669147677964938726342491429872944622124710339391919958949529488176206130790545036776518336898073963997296920543723196833969866078951427456133001981575463021310631787192171629792969127784096712358196971947683273731339987667323378605803765186273115269458038642652025580537357798006388497241586915631800772681951206580549400419881355957383868754928615278801514552346447591339420363708406489161889368047060758483436933653324805271774026065752130968553457191104353312141362985081573457983830080516663107858893827500999966697945130887954839555457735942872876052417811376256366512867916906458164605712960545452169365977967108523356318626210425309169725533496977090305311089147909405835954007417215459444510538579338908148618815999150621271626169478208547045685215564026026296885305491675550323797854573539464989232016333004158562983242440028715750822365058062077321472779821911781039311802104390189534411814555818026390953348475579162978250509334409511012504586475324646813461497051384896509938410359373133388300054004299919730139853760663740971821626034158993879882358971982635391711196922018538685639654742013462724173965715304495730551295991573933498387583763774409851862765965724694419821979225805555829887349588977277535095469710348054974625746648280744666512252441004466906286752241016362348114501063511024140512388057025823494944009436008943965781755353367422703121480483109224557856865680757518744263550717729455059463299814944232715119800094876206404129376107581088327716967131929192005231595315515082885497107973577278883454702306366377064413758345963003292002067502502568514506275585327982575896363415325758267834451801292118139192374753949667757879210623401655314998774034750082369113961295929184760892216)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [15057344110991024412833380589957037661935760728677385679851627776883302363952843241558, 533197314195379999181893264434008056215124683292763343911410645108, 111413883792489084094278114377457488586697890424793031515384664864494657153851593582885105, 2898543149041504570613969187895344311974776186975685772576259343563068, 2951325224985786133064223897989, 2099701064039470249135456270729, 77466366853042967745595709530751330461560900860308, 77466366853034327195715638675330683845146042612133, 1219686994573084681215880736097342149015976, 14847902490247878958453001508076004, 220046933040828697645890021, 77466366853048948703669272749932625722809126402536, 77467705077435931801294305723118844480244362426868, 66869008089655340296838106770334756439944944073215]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 81470935409688886687510771352648874060456819723001567028756747664302072843778245559088435413679016084142237739055868956108212089751359822913309867285733772547125906526387564507840897790511455190057504199682039016133016450773640352840184487877786807093897466543474836376559770640956700494123229658055675867628812815492087639107700961941439701754120322241079245482627559975965207925774991028315607146059169354657258148543728987191494811513976868617768253548390787396342347486448896084808742310787041597136488345346637322607119470612369360132173664852482590991232290229948847583639969682490051837538561316160918345657497631459448719627932061112635875353922813847290030445937451558496846038216516912918869417981540181206571047879597070731874420048026495280579459455809970999484617197533727120147340079442845248978539866654726009536602526417426244409430101342095001450063974522300510587796171681107820398837447171675781595193200054855667919108977367953680878291367927098333567402614107735733518418363730420220703534649614907982034092639911489141162317344991062159369333816587865247159344541388377818713335058297349369703336266587437617866832141433652014311445008212598792475523331922179702562524179432682289668771569514673197455850353022649013022132792362797378537059299617459960741084464269558118445016217015871979786031404602172433836923509779585039270558141359851832257056736259817645284479302653537733186488212083513901141037226847589520523665624654498423557763269237835922491895939443315327132958398219200246472877936647966129207291178013854909995807915689059642745289508396877179614397161560111482773287338009605594262872484776114869725873333604865506104065098980742973184024539848894401023430895804029274434317744726695228212329261043245205992235483966627908999930152701859429443348255071477433728126801311071152337820257917578387305458507394562930606531306809756917365121192510047371556435637140998857294093599286526969735595405248774858469377245772970137812185918629542754174555447698953604059926370421361699142118804712066121589172524400807525694609592750606655458251906640293534315057213756514959364544931185025911884983279490186215135909409607244454455477332922488266452658721737189774843565238787222110806286686233157050518990840790195022027317875634577577318061128732844819569512610878201211738868898884046187310539057048245038238469768015652874893709295087002348384857424346741166400184206080564270012824176522595827864964052034810808011306808823187153080619298116223605135575972292719376969425702757829623499683020601909390829237684842523907930260965874670888855139078407943536990865193406006317796411994692911750336229731298664860668026042377571173717949131688686807085317497872262385585786177868644156506276547490284340322790247981477454650866935643886727603630809374995313215523866452604011804261741558676799825867343260188622)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [9456343609988973887501732252203340170296474116, 139583706657086588149885842809940294153, 2040339185865513936985782696503, 24738851806574774367764677523827029369752495840284523064398731842790275674, 31289479180624369236600, 2951325224985768057092526389886, 77468775676562932738112272766972560425322212145933, 1990739366268967246563566336824, 75775002159884200477032907830339124034, 348877500893107454867764710032809149836287817237970988567332567875, 634624209896388641020003275676324849929579100281158582, 5198841532587363687402962643288314548523317376069289819102, 863805714756267815719734461510400301920981501701889148500534635751644266678616258657179024377, 1178660374855937887839881149437, 5689258063500798293493841674493813097169929178125095812095]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 8093811265419484754930235886959514062021305071474673243009699810945037759727764918077947332466779805294888812052571164562543098205028862200723062953775107319444164187764052574116398723825520716099117488309293218584013176168869600155314083486066063412826037486787239362817310346555672137162951559425752280716513265798873646743997027632123294725510975508677233304439806698783933196150930174232415886479770335278585866379186165369503609255102406471304268342432840253702313929573820932075915946276195434064114960792497034773095317964168487330118047113717430399882356791568615359576037552775698480442644811062146246143536886618293412537129369851646844637542057920389671003762445595395846309844139481756159064869675599841097480258830420623159860616928845075632641922132968216260649621066167343168759556436611836337357110596290629530253408642532908885242831417319172660893990159232828465040515065685976394779255855787401366617632948396644169618476333247509029205333679504293166130029502157193705755947885146588793973579738822255572716621623560543877980973645645798036528402638482393991353989663898209769937530112450185994435066001308850575838325424544545880788557492782234485067056032484276647504329434168907020859415613248020708591463807490043720754730451715335255823529244088261065032474454494705359778281636214568693847929361102001942090245459099128486804261538754152799328254010892272300213515758489416278955969811870753548888702678336212213310742783982537025901408539948287121891149760964005596056123337608734538798192142494609667663496269742884961563368687015866856649416125914399119617375744237024071811660902076258199986638820347329782097975221767241750957001680701937610596665610609786103479697777181396019907213293388490722843515419676206588938414240696763938976009030019584607535863939285922340175886021774722168244880459251197576802117043261169425028274842126363320545206054257300970979107242547459228750746424065275255430100831813205495314515808445782339362914461083163311014796101976690454482724579420105472775473831812781560654223549061807736604237276260927601544521055872887824458239117618803119092337305353617319582955857173777632441749800058636164248951458054277539828170097902276783929922739515913107645454951525388658353662390863311202956305918157549658301471480725273796252092337169127671114320390014744562927441565270894574711819143749144597406071862616675630743494567106957586678371705914603782105289301674607900177762312492756337399841036122133176618365905686048053414449479734033126734714866544070911498356775962411879695783074076181283448528876067987507802289719173969257704313184987712241684707413054081611904275927806325128077957485044447984414292675893338931508487622733219783618358377900975540396542997583377288772885750375007096713601709657291810453)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [9456637635889338435045031564681417694852332843, 9456343609991245517377341239290822262440508793, 1812488096954086769326467235195, 9655585817420490889335859694779774, 34536448719075405282688, 23413096353514789777768802033025340121689621971145464057645125296672128385, 3262538640594573692242580705027428244929352341589938281763442291817945, 298012847872849034276621038454257903323548228870045851001746407847078600181325398986380926539593070967213218639298047]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 21179471388220004311777283536048420892071179035338573605514165325764808132688476810439610500857209709287404381642134459943730522273199409202017977645543842022349846303426229166903609906734531550173858451057408597337462933644781853732043805556330983474006315013268145979289890795058797984376934332284927294399057781773077790245576807771928317040287280136043887811912062956955383278748752471031009594803585312008513759586175092669207817566175534826746772652256109658410791363509122562159819177706912067247985936068990486448970461963292261293968508625250360754547101512684832423253465312506220449647940270688353845346287258687114954639549100011146944794831463538902506795145669653239536667215626791284272292994578056140764011510805140607622582658939157622555002389583363245978250144512604220280322113309950724005761133466931582234340956219081711955073139897768710993106911687892776678231958444519933556152496341591473857684951916568785650088940081225201952431075397485765700526157487713855341886294099322430742459138539629405912640498068734065692035208239179743126949640129363969553369326663538883950682761890884256317568025647070805976937892549084451479758153439122400394325917553993909424788095089183601212028467434647262178611785299443230311906579987762376237009619220664730906346297551630905560702246986921871582186272959006843743192724578553219956974142017270153643686458858132258734464319677129579972533171566628392429653083079952760079880146683555331948157391623324282342658764945373760754620447039644597549801376474810724925252154504166129352210512899279662795801808977194419106546741322871985478147266863415140051327697084506240105602781610985048004360932290110598350961502001004272324969435819223177264156735782181339721364778015952813133723073425425359655456216313210696613992628512554684993988171821854049436564121739317575134676617197076034446696090615823352980865705860345996465896541526080433812065906157739984656022070601727840427493639476446593273915908400141768704145638432511231303154447313335744041500424854207135549835019003688939096885487007465525316441998323656337832145109843020197274099432898615523115192006964092993142160809083378378729537765966173552249518643106462089886871962564195918943950014098032368600371680178671213950464308757928988952542070907236835288951437826734916778966409542793015335807041157686448559577981125662899697983022335753433413710217247264064243402571499354789300992577314282291106515221531709285053010831924938785217131065817940946637393126582450164039477696462581564403332196163660155837594956715003545748234795911670494776374699346973248743779849119301459931716990400308545775505243231474749566701879074142963189649945335133032572656150994405807668401977413094334981213692063808581387726554335383336529752036)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1154338819578633126379501040825866064936811]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 364 s23 15872 (Replay.Compact.unpack 364 15872 21069293466820439129439796022532149563239110675727594840520318872409723233747441174346266724176360231029573199475705814547942313848324227749438447907020838725578165612559893796161432761229560851464280727536303347721928722715644278819066609661426893317884192861042945187242997904232044740443738212564132665138780471490280386137668521955140619966928078837859036694123463421763172745605444006331848969996021901112517234172843395194567993653848572309116591804389469443249792355515934774141024516025158499857861531808058837104177253497036341820491145323039318331218187444504397595570944166071656218123986872382114507706601056083179471636672447952855030875738325693894887240623983385418298557720703799778405362028870945668895556918849652766881227816516471611990432313062824713922823362346232391718895505959261495693115041192665752365482324691265642431843044800915997945296402124228969371388920447892649177711484647857538324869450313474659281360353063449895793616296841691395732283486754678723804589022391029287426974029356336451079108263160606451991317079019732601064458228322956769097088946037897750316426416361562063759252029941487988451995573840624735907059457852062910037648332222321037365748030550347845223219282174517116655712714369852176354612697565044111941516815929292239142568332627394728631844002064160970142297849334145684954378651744183849623933761989168491053105646617197110318358962538798061861722031919219680978140805258488066163245646628947796790906543104328845618930455523346354659044666947041682769676845162445264145045665385542623138835218988606088723641816489409836903324501264463263914508109189615978843316175489356337940370408778903443683066358719112634196927098501946919840619463268332802957797212635549644948509437920417188360653686867859839346987878681803010421061440814564751799459189012277573363334511523088125341423567623384989372397170231103148094380153116890926444307027545757864416606328703263364780952345504008504907813188963369388167329281)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112256.Roots f) : Sat f 6582018229284824174328867501717855542056548230570224231719641088 := by
  have h := (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16235
  rw [show get s24 16235 = 6582018229284824174328867501717855542056548230570224231719641088 by decide +kernel] at h
  exact h
end Public112256
open Q7.Orbit112256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Public112256.last (assign z) (Cert112256.link (h.model cut))
  have bit0 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 106 = false := by
    have eq : assign z 106 = true ↔ Seen z 41 1 := cell (x:=41) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 25 = false := by
    have eq : assign z 25 = true ↔ Seen z 24 0 := cell (x:=24) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 10 = false := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 6 = true := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 30 = true := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 59 = true := by
    have eq : assign z 59 = true ↔ Seen z 58 0 := cell (x:=58) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 34 = true := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 11 = false := by
    have eq : assign z 11 = true ↔ Seen z 10 0 := cell (x:=10) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 35 = true := by
    have eq : assign z 35 = true ↔ Seen z 34 0 := cell (x:=34) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (6582018229284824174328867501717855542056548230570224231719641088 : Nat).testBit i → i=13 ∨ i=20 ∨ i=22 ∨ i=50 ∨ i=61 ∨ i=69 ∨ i=71 ∨ i=119 ∨ i=152 ∨ i=212 := by
    intro k hk
    have bound : k < 214 := by
      by_contra! e
      have lt : (6582018229284824174328867501717855542056548230570224231719641088 : Nat) < 2^k := lt_of_lt_of_le (show (6582018229284824174328867501717855542056548230570224231719641088 : Nat)<2^214 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 214, (6582018229284824174328867501717855542056548230570224231719641088 : Nat).testBit i.val → i.val=13 ∨ i.val=20 ∨ i.val=22 ∨ i.val=50 ∨ i.val=61 ∨ i.val=69 ∨ i.val=71 ∨ i.val=119 ∨ i.val=152 ∨ i.val=212 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit4,bit3,bit8,bit2,bit5,bit7,bit9,bit6,bit0,bit1] at ok
