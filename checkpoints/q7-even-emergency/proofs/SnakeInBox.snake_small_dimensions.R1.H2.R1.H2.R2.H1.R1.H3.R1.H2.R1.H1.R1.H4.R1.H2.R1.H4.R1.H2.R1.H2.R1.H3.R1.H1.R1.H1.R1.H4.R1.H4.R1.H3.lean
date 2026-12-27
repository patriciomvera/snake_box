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
def trieLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))))))
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 8] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 4] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩⟩
def trieLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 58638879653990817760051331)))) (.fork (.fork (leaf 1089541) (leaf 37933755179011)) (.fork (leaf 37934023614467) (.fork (leaf 81922811273347) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 92918464454791) (.fork (leaf 110512261111943) (leaf 92918464454789))))))
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.upC 3 0 [7, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkLLLLLL m, linkLLLLLR m⟩
def trieLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 7379382255801213173892) (.fork (leaf 1138699) (leaf 8247209713667)))) (.fork (.fork (leaf 23640372502531) (leaf 23640506720259)) (.fork (leaf 85221748859011) (.fork (leaf 94017841881219) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))))))
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 6, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [6, 0, 20] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.upC 4 1 [6, 0, 20] (by decide)), (m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.upC 4 1 [0, 20, 36] (by decide))⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
def trieLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 81000834017453136398098436)) (.fork (leaf 7526974222789667537028) (.fork (leaf 1171471) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)) (.fork (leaf 81605370723245044590043142) (.fork (leaf 81605370723245044522893318) (leaf 87420906365067)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))))
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.upC 6 0 [7, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 2, 14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 4, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩⟩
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
def trieLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198828687)) (.fork (leaf 6420178585566483398790) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574581174410) (leaf 7600842271574581174406)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 18143082831885))))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 44532435656719)) (.fork (leaf 44532435656717) (.fork (leaf 114908697059465) (leaf 97317584773263)))) (.fork (.fork (leaf 114909770817679) (leaf 114910844559503)) (.fork (leaf 114909770817673) (.fork (leaf 114910844690577) (leaf 6493974569610265067656))))))
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 5, 39] (by decide)), (m.upC 7 0 [6, 15, 39] (by decide))⟩, ⟨(m.upC 7 0 [5, 15, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 15, 39] (by decide)), ⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩
def trieLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 1204243) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116010490421379) (leaf 7822122132367603810436)) (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230218758660702340) (leaf 7822230220957885309060)))) (.fork (.fork (leaf 1237015) (.fork (leaf 30238247673875) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238650327059) (leaf 47832446984211))))))
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 24] (by decide)), ⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [0, 24, 40] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 8, 26] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [8, 14, 26] (by decide)), (m.upC 10 0 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkLLLRLL m, linkLLLRLR m⟩
def trieLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546408279848181766) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 48930482233367) (leaf 84628054252200188107194376)) (.fork (leaf 120407194837147) (.fork (leaf 120407060603019) (leaf 120409073885339))))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 120407194820747)) (.fork (leaf 120409073901723) (.fork (leaf 6862900449933387776138) (leaf 1286173)))) (.fork (.fork (leaf 33537319477261) (leaf 51131384569869)) (.fork (leaf 88521223397525) (.fork (leaf 88521223348365) (leaf 103914654638229))))))
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 44] (by decide)), ⟨(m.upC 12 1 [13, 4, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)), (m.upC 12 1 [14, 4, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [15, 5, 29] (by decide)), (m.upC 13 0 [5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 9] (by decide)), ⟨(m.upC 13 1 [15, 9, 5] (by decide)), (m.upC 13 1 [15, 9, 29] (by decide))⟩⟩⟩⟩⟩
def trieLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121506840682645) (leaf 8117414157133615939724)) (.fork (leaf 1302559) (.fork (leaf 18144022421519) (leaf 34636831121431)))) (.fork (.fork (leaf 34636831121423) (leaf 34636696838159)) (.fork (leaf 105014166282395) (.fork (leaf 105014166282383) (leaf 122606352326799))))) (.fork (.fork (.fork (leaf 122608365609119) (leaf 122608365592719)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022437905))))))
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 13 1 [15, 9, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 30] (by decide)), ⟨(m.upC 14 1 [15, 6, 30] (by decide)), (m.upC 14 1 [15, 6, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)), (m.upC 14 1 [6, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)), ⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩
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
def trieLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 87046201075363972919820304) (leaf 88521357631633))))) (.fork (.fork (.fork (leaf 123705863954589) (leaf 106113677910161)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 123705863938193)))) (.fork (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (.fork (leaf 8265006124671624741008) (leaf 8265006124671490523280))))))
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 7, 47] (by decide)), ⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), ⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 47] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), ⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)), (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩⟩
def trieLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 8486322024707295297670)))) (.fork (.fork (leaf 40) (.fork (leaf 168) (leaf 7046897705))) (.fork (leaf 7046766601) (.fork (leaf 732891937394506634678946267144) (leaf 11342766245))))))
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 19 0 (by decide)), ⟨(m.pinC 19 1 (by decide)), (m.upC 19 0 [27, 51] (by decide))⟩⟩, ⟨(m.upC 19 0 [3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17] (by decide))⟩⟩⟩⟩⟩
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkLLRLLL m, linkLLRLLR m⟩
def trieLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11879653543) (leaf 12416524455)) (.fork (leaf 11342766217) (.fork (leaf 15637749927) (leaf 11879653541)))) (.fork (.fork (leaf 12416524453) (leaf 11342749833)) (.fork (leaf 15637749925) (.fork (leaf 12416589993) (leaf 11879653513))))) (.fork (.fork (.fork (leaf 15637815465) (leaf 12416524425)) (.fork (leaf 15637881001) (.fork (leaf 15637749897) (leaf 70124486732194071539122312)))) (.fork (.fork (leaf 1400875) (leaf 90067113590792198824411146)) (.fork (leaf 90068884532267570048622626) (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234))))))
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 23] (by decide)), (m.upC 19 1 [18, 27] (by decide))⟩, ⟨(m.upC 19 1 [18, 3] (by decide)), ⟨(m.upC 19 1 [18, 51] (by decide)), (m.upC 19 1 [17, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 27] (by decide)), (m.upC 19 1 [17, 3] (by decide))⟩, ⟨(m.upC 19 1 [17, 51] (by decide)), ⟨(m.upC 19 1 [23, 27] (by decide)), (m.upC 19 1 [23, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [23, 51] (by decide)), (m.upC 19 1 [27, 3] (by decide))⟩, ⟨(m.upC 19 1 [27, 51] (by decide)), ⟨(m.upC 19 1 [3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 20 (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 52] (by decide)), ⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
def trieLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649227) (leaf 129205167055019)))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810658)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723149)))) (.fork (.fork (leaf 130304007577771) (.fork (leaf 130303739125925) (leaf 6936768500368374268044))) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))))))
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 52] (by decide)), ⟨(m.upC 20 1 [22, 28, 4] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 29, 53] (by decide)), ⟨(m.upC 21 0 [20, 5, 53] (by decide)), (m.upC 21 0 [29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)), ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩⟩⟩⟩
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
def trieLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61026184060971) (leaf 61026049810471)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585039) (leaf 105015240155307)) (.fork (leaf 97318524510351) (.fork (leaf 131403519221931) (leaf 131404458762415))))) (.fork (.fork (.fork (leaf 131403519221903) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 131404458746023) (.fork (leaf 131404458745999) (leaf 7010555477762724118670))))))
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 6] (by decide)), ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 30] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 6] (by decide)), ⟨(m.upC 22 1 [23, 20, 54] (by decide)), (m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩
def trieLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (leaf 35737416572945) (leaf 62125695639569)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783081) (leaf 97318524493969))))) (.fork (.fork (.fork (leaf 132503030849705) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 8855301943827497320592))) (.fork (leaf 102816619602099) (.fork (leaf 133603213615283) (leaf 133603213631667))))))
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 19] (by decide)), ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), ⟨(m.upC 23 1 [21, 19, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩, ⟨(m.upC 24 1 [25, 26, 28] (by decide)), ⟨(m.upC 24 1 [25, 28, 56] (by decide)), (m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkLLRRLL m, linkLLRRLR m⟩
def trieLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6863008549520194945170) (leaf 8929061901273753084066)) (.fork (leaf 8929043885775664726162) (.fork (leaf 8929061900174174208146) (leaf 8929061901273685835922)))) (.fork (.fork (leaf 1482805) (leaf 101716973740181)) (.fork (leaf 134702591025331) (.fork (leaf 99517816152213) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702322573461) (leaf 1499191)) (.fork (leaf 65425170161687) (.fork (leaf 105015777091763) (leaf 105015642841255)))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 66524279021593))))))
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 57] (by decide)), ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩, ⟨(m.upC 26 0 [30, 10, 58] (by decide)), ⟨(m.upC 26 1 [27, 24, 30] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩
def trieLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 106115288719529)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136901614280873)))) (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 34638710399019) (.fork (leaf 33539064422427) (leaf 67624059232299))))) (.fork (.fork (.fork (leaf 105015911276715) (leaf 105015911276699)) (.fork (leaf 138001528610995) (.fork (leaf 105015911211163) (leaf 138001528610987)))) (.fork (.fork (leaf 102816351084699) (.fork (leaf 138001260109995) (leaf 9224227824150619963546))) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026781))))))
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 19, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.sepC 28 (by decide))⟩, ⟨(m.upC 28 0 [29, 30, 20] (by decide)), ⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 0 [29, 20, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 60] (by decide)), ⟨(m.upC 28 1 [30, 20, 12] (by decide)), (m.upC 28 1 [30, 20, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)), ⟨(m.upC 28 1 [24, 20, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [28, 31, 25] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩⟩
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
def trieLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 68723839311925) (leaf 68723839311917)))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 95509714830349899919687724))))) (.fork (.fork (.fork (leaf 95509714830349899919622172) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705567)) (.fork (leaf 34638307647519) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))))))
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [25, 13, 61] (by decide)), ⟨(m.upC 29 0 [21, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [26, 22, 14] (by decide)), ⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩⟩⟩⟩
def trieLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96114251527134608856891422) (leaf 96114251527134608856825886)) (.fork (leaf 96114251527134608588390430) (.fork (leaf 96114251522628260181950494) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015911309487)))) (.fork (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))))))
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 30 0 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)), ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)), ⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), ⟨(m.upC 30 1 [28, 14, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkLRLLLL m, linkLRLLLR m⟩
def trieLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751483038)))) (.fork (.fork (leaf 9371806279240076607646) (leaf 1581121)) (.fork (leaf 35738356260897) (.fork (leaf 70922862583869) (leaf 70922862583841))))) (.fork (.fork (.fork (leaf 70922862567457) (leaf 96718788228421268019740704)) (.fork (leaf 141300197744817) (.fork (leaf 141300197744801) (leaf 141300197630113)))) (.fork (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))))))
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 15] (by decide)), ⟨(m.upC 31 0 [30, 29, 63] (by decide)), (m.upC 31 0 [30, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 63] (by decide)), ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
def trieLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602263833815416992) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 8486466157489772093634))))))
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩⟩⟩⟩⟩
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
def trieLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896134315035445444742) (leaf 8486430125394151096454)) (.fork (leaf 8486466154191170060422) (.fork (leaf 8486466157489704943750) (leaf 1646665)))) (.fork (.fork (leaf 48933703852101) (leaf 44535120437257)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 114912455614661) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128107668971721)))) (.fork (.fork (leaf 119311039013001) (leaf 8560262142083443753096)) (.fork (leaf 50033081294923) (.fork (leaf 99740291179273090748661770) (leaf 120410416455883))))))
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 43] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 43, 51] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [39, 43, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 36 0 [37, 38, 44] (by decide)), ⟨(m.lowC 36 0 [37, 38, 32, 52, 4] (by decide)), (m.upC 36 1 [37, 38, 44] (by decide))⟩⟩⟩⟩⟩
def trieLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120410282221707) (leaf 129207314800843)) (.fork (leaf 120410416439435) (.fork (leaf 8634004080183119200394) (leaf 1679437)))) (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 59928820162573) (.fork (leaf 59928551661581) (leaf 130306155323595))))) (.fork (.fork (.fork (leaf 130306960662733) (leaf 8707854109071898132676)) (.fork (leaf 8117504253868195217548) (.fork (leaf 8707800064226900869260) (leaf 8707854109071898132620)))) (.fork (.fork (leaf 8707854107422429315212) (.fork (leaf 8707854109071898083468) (leaf 1695823))) (.fork (leaf 61028331806735) (.fork (leaf 100949364644900102929465358) (leaf 114912858300615))))))
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 44, 4] (by decide)), (m.upC 36 1 [38, 44, 52] (by decide))⟩, ⟨(m.upC 36 1 [38, 44, 4] (by decide)), ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 53, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [39, 45, 53] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩, ⟨(m.upC 38 0 [39, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkLRLRLL m, linkLRLRLR m⟩
def trieLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131405666967755) (leaf 122609573945543)) (.fork (leaf 131405666967751) (.fork (leaf 114912858267791) (leaf 131406606508239)))) (.fork (.fork (leaf 131405666967695) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 122609439662223) (leaf 131405532684431)) (.fork (leaf 131406606491791) (.fork (leaf 8781650092566125297862) (leaf 8781650092566125297806)))) (.fork (.fork (leaf 1712209) (leaf 44535523156041)) (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985))))))
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 38 1 [39, 36, 54] (by decide)), (m.upC 38 1 [39, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [39, 34, 54] (by decide)), ⟨(m.upC 38 1 [39, 34, 6] (by decide)), (m.upC 38 1 [39, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [39, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 54] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 6] (by decide)), ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 47] (by decide)), ⟨(m.upC 39 0 [38, 37, 55] (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩⟩⟩⟩⟩
def trieLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305)))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000))) (.fork (leaf 101553901283135817486237712) (.fork (leaf 101553901350691461298487312) (leaf 101553901350691461298454544))))))
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 35, 47] (by decide)), (m.upC 39 0 [38, 35, 55] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 7] (by decide)), ⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 0 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 55] (by decide)), ⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [37, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [35, 47, 55] (by decide)), ⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩, ⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩⟩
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
def trieLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101553901350691461164236816) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945)))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))))
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 47] (by decide)), ⟨(m.upC 39 1 [38, 37, 55] (by decide)), (m.upC 39 1 [38, 37, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 55] (by decide)), ⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩
def trieLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 8855446076609906966672) (leaf 8855446076609906933904)))) (.fork (.fork (leaf 8855446076609772716176) (leaf 50033618231379)) (.fork (leaf 120410953375891) (.fork (leaf 8929188018558074372242) (leaf 64327135158341))))) (.fork (.fork (.fork (leaf 64327403610181) (leaf 102762974726248130400632852)) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 119311441748167)))) (.fork (.fork (leaf 122610110881991) (.fork (leaf 9076798002144061571270) (leaf 9076798002144061571222))) (.fork (leaf 1777753) (.fork (leaf 48934106603545) (leaf 53332287348761))))))
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)), (m.upC 40 0 [41, 42, 44] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 8] (by decide)), ⟨(m.lowC 40 1 [41, 42, 32, 56, 8] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [43, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [43, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkLRRLLL m, linkLRRLLR m⟩
def trieLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 136904298930377) (leaf 9150593986187843240136)))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187708924056) (leaf 90))))))
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 59] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.pinC 44 0 (by decide))⟩⟩⟩⟩⟩
def trieLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 218) (leaf 6376104027)) (.fork (leaf 856691382891383663476418887706) (.fork (leaf 14967087323) (leaf 14832853203)))) (.fork (.fork (leaf 14832853195) (leaf 16846135515)) (.fork (leaf 14832853147) (.fork (leaf 14967070923) (leaf 16846151899))))) (.fork (.fork (.fork (leaf 14967070875) (leaf 14698569931)) (.fork (leaf 16846119123) (.fork (leaf 14698569883) (leaf 16846119115)))) (.fork (.fork (leaf 16846119067) (.fork (leaf 75566055071195379099320474) (leaf 53332555817045))) (.fork (leaf 53332555817037) (.fork (leaf 68725718605909) (leaf 123709890977997))))))
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.pinC 44 1 (by decide)), (m.upC 44 0 [45, 46] (by decide))⟩, ⟨(m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 46] (by decide)), (m.upC 44 1 [45, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 36] (by decide)), (m.upC 44 1 [45, 60] (by decide))⟩, ⟨(m.upC 44 1 [45, 12] (by decide)), ⟨(m.upC 44 1 [46, 36] (by decide)), (m.upC 44 1 [46, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [46, 12] (by decide)), (m.upC 44 1 [40, 36] (by decide))⟩, ⟨(m.upC 44 1 [40, 60] (by decide)), ⟨(m.upC 44 1 [40, 12] (by decide)), (m.upC 44 1 [36, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide)), (m.upC 45 0 [44, 47, 41] (by decide))⟩⟩, ⟨(m.upC 45 0 [44, 47, 37] (by decide)), ⟨(m.upC 45 0 [44, 41, 61] (by decide)), (m.upC 45 1 [44, 47, 37] (by decide))⟩⟩⟩⟩⟩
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
def trieLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766861) (.fork (leaf 121510733389981) (leaf 139103053766813)))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 69825364451407) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 122610245099727)))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612367) (.fork (leaf 122610245034143) (leaf 140202699612319))))))
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)), (m.upC 45 1 [44, 47, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 61] (by decide)), ⟨(m.upC 45 1 [44, 37, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 62] (by decide)), ⟨(m.upC 46 0 [44, 38, 62] (by decide)), (m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 62] (by decide)), ⟨(m.upC 46 1 [47, 44, 14] (by decide)), (m.upC 46 1 [44, 42, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 38, 62] (by decide)), ⟨(m.upC 46 1 [44, 38, 14] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
def trieLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 70925010280529)) (.fork (leaf 53332287299617) (.fork (leaf 70925010214945) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 123710025179297)) (.fork (leaf 141302345490641) (.fork (leaf 123709890961617) (leaf 141302345474265)))) (.fork (.fork (leaf 123709890961569) (.fork (leaf 123709890896033) (leaf 141302345441489))) (.fork (leaf 123709622460577) (.fork (leaf 141302345441441) (leaf 141302345375905))))))
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.sepC 47 (by decide)), (m.upC 47 0 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 0 [43, 39, 15] (by decide)), ⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 43, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 63] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 15] (by decide)), ⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), ⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩⟩⟩
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkLRRRLL m, linkLRRRLR m⟩
def trieLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 9445746396616225063072) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15772475619))))))
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩⟩⟩
def trieLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 16309379299)) (.fork (leaf 16309313699) (.fork (leaf 73148646198864834995962018) (leaf 1876069)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 64328209031237) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 127008828350631))))))
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩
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
def trieRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 59930565173291)))) (.fork (.fork (leaf 61030076801067) (leaf 131407546245347)) (.fork (leaf 138004616012003) (.fork (leaf 130307900334283) (leaf 130307900334251))))))
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 54, 48] (by decide)), (m.upC 52 0 [53, 48, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 1 [53, 54, 48] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 48, 20] (by decide))⟩⟩⟩⟩⟩
def trieRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962027)) (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 1941613)))) (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 110016824881924623227781164)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873101) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))))))
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [48, 36, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 61] (by decide)), ⟨(m.upC 53 1 [52, 55, 37] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)), ⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), ⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRLLLLL m, linkRLLLLR m⟩
def trieRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574799)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 110621361578709332299202606) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))))))
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [55, 52, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)), (m.upC 54 0 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩
def trieRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263)))) (.fork (.fork (leaf 140203773452495) (leaf 140203773255855)) (.fork (leaf 9372026984762366017742) (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 70926084202605)))) (.fork (.fork (leaf 62129856946257) (.fork (leaf 70926084202577) (leaf 70926084186193))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))))))
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)), ⟨(m.upC 55 0 [54, 63, 39] (by decide)), (m.upC 55 0 [53, 63, 39] (by decide))⟩⟩, ⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩⟩⟩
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
def trieRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 132507192107185) (.fork (leaf 141303419363561) (leaf 141303419363537)))) (.fork (.fork (leaf 141303419363505) (leaf 132507191877809)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419347153))))) (.fork (.fork (.fork (leaf 141303419347121) (leaf 132507057660081)) (.fork (leaf 141303419117745) (.fork (leaf 9445818464107210014928) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 1990771) (leaf 65428794531939))))))
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 23] (by decide)), ⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.upC 55 1 [54, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 63] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 58, 48] (by decide))⟩⟩⟩⟩⟩
def trieRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 134706483716275) (.fork (leaf 138005018599603) (leaf 133605898215603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028083) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 9298276040563618513108) (.fork (leaf 9298276040563618513076) (leaf 9298276040563618382004))))))
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [57, 48, 40] (by decide))⟩, ⟨(m.upC 56 1 [57, 48, 24] (by decide)), ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.upC 56 1 [48, 40, 24] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))⟩⟩⟩⟩⟩
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRLLRLL m, linkRLLRLR m⟩
def trieRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150688575524852891828) (leaf 9298262528114529304756)) (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 66528440377399)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)) (.fork (leaf 113039213253971785714155574) (.fork (leaf 113039213249465437307715638) (leaf 2039929)))) (.fork (.fork (leaf 70926621139061) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440393785) (leaf 70926621139033))))))
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)), ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [58, 57, 63] (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 43] (by decide)), ⟨(m.upC 59 0 [58, 57, 27] (by decide)), (m.upC 59 0 [58, 63, 43] (by decide))⟩⟩⟩⟩⟩
def trieRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926621122649) (leaf 113643749955257345633878072)) (.fork (leaf 141303956283609) (.fork (leaf 136905641107641) (leaf 141303956185305)))) (.fork (.fork (leaf 141303956054201) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 69827377979483) (.fork (leaf 140204713140443) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067163867) (.fork (leaf 139105067032763) (leaf 140204578857179))) (.fork (leaf 140204578791643) (.fork (leaf 140204578660539) (leaf 138005018534075))))))
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 59 0 [57, 63, 43] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 43] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 60 0 [61, 62, 44] (by decide)), ⟨(m.upC 60 1 [61, 62, 44] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 52, 44] (by decide)), ⟨(m.upC 60 1 [61, 44, 28] (by decide)), (m.upC 60 1 [62, 56, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [62, 52, 44] (by decide)), ⟨(m.upC 60 1 [62, 44, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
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
def trieRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372081034555501134010) (leaf 2072701)) (.fork (leaf 70926889558125) (.fork (leaf 70926889558077) (leaf 70926889492541)))) (.fork (.fork (leaf 68727329366077) (leaf 114852675792889672658419804)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 141304224719085))))) (.fork (.fork (.fork (leaf 141304224653533) (leaf 139104664527069)) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 70927023792239))))))
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [63, 57, 53] (by decide)), ⟨(m.upC 61 0 [63, 57, 29] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [57, 53, 29] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 63, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), ⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 58, 54] (by decide))⟩⟩⟩⟩⟩
def trieRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023792191) (leaf 70927023726655)) (.fork (leaf 69826975227999) (.fork (leaf 69826975227967) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 141304358985919) (leaf 141304358887615)) (.fork (leaf 140204578824383) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))))) (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 2105473)))) (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577))))))
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 62 0 [63, 58, 30] (by decide)), (m.upC 62 0 [63, 54, 30] (by decide))⟩, ⟨(m.upC 62 0 [58, 54, 46] (by decide)), ⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)), (m.upC 62 1 [63, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), ⟨(m.upC 63 0 [62, 61, 55] (by decide)), (m.upC 63 0 [62, 61, 47] (by decide))⟩⟩, ⟨(m.upC 63 0 [62, 59, 55] (by decide)), ⟨(m.upC 63 0 [62, 59, 47] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRLRLLL m, linkRLRLLR m⟩
def trieRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023611969)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 116061638510497148659695712)) (.fork (leaf 116061638510497148659695680) (.fork (leaf 116061638510497148659564608) (leaf 116061638501487749844697152)))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304359002337) (.fork (leaf 141304358969585) (leaf 141304358969569))))))
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 55] (by decide)), ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)), (m.upC 63 0 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [59, 55, 47] (by decide)), ⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))⟩, ⟨(m.lowC 63 0 [62, 61, 59, 55, 31] (by decide)), ⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)), (m.upC 63 1 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 47] (by decide)), ⟨(m.upC 63 1 [62, 59, 55] (by decide)), (m.upC 63 1 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩
def trieRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904033)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751857) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 9482770506747171700960) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)))) (.fork (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))))
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 47] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩, ⟨(m.bitC 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩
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
def trieRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3285391) (leaf 3318163)))) (.fork (.fork (leaf 3350935) (leaf 3178765)) (.fork (leaf 3195149) (.fork (leaf 3244301) (leaf 3260685))))) (.fork (.fork (.fork (leaf 3293453) (leaf 3326221)) (.fork (leaf 3162383) (.fork (leaf 3211535) (leaf 3244303)))) (.fork (.fork (leaf 3260687) (leaf 3293455)) (.fork (leaf 3326223) (.fork (leaf 3162391) (leaf 3211543))))))
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), ⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 5 (by decide)), (m.bitC 5 0 (by decide))⟩, ⟨(m.bitC 5 1 (by decide)), ⟨(m.bitC 5 2 (by decide)), (m.bitC 5 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 4 (by decide)), (m.bitC 5 5 (by decide))⟩, ⟨(m.bitC 6 0 (by decide)), ⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 3 (by decide)), (m.bitC 6 4 (by decide))⟩, ⟨(m.bitC 6 5 (by decide)), ⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩
def trieRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3293463) (.fork (leaf 3326231) (leaf 3424537)))) (.fork (.fork (leaf 3522841) (leaf 3178785)) (.fork (leaf 3277089) (.fork (leaf 3178789) (leaf 3375401))))) (.fork (.fork (.fork (leaf 3162411) (leaf 3195179)) (.fork (leaf 3244331) (.fork (leaf 3260715) (leaf 3309867)))) (.fork (.fork (leaf 3326251) (.fork (leaf 3178813) (leaf 3309885))) (.fork (leaf 3326269) (.fork (leaf 3162431) (leaf 3211583))))))
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.bitC 10 2 (by decide)), (m.bitC 10 3 (by decide))⟩, ⟨(m.bitC 10 4 (by decide)), ⟨(m.bitC 10 5 (by decide)), (m.bitC 11 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 5 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 15 3 (by decide)), ⟨(m.bitC 17 0 (by decide)), (m.bitC 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩, ⟨(m.bitC 20 2 (by decide)), ⟨(m.bitC 20 3 (by decide)), (m.bitC 20 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 5 (by decide)), ⟨(m.bitC 29 0 (by decide)), (m.bitC 29 4 (by decide))⟩⟩, ⟨(m.bitC 29 5 (by decide)), ⟨(m.bitC 30 0 (by decide)), (m.bitC 30 1 (by decide))⟩⟩⟩⟩⟩
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRLRRLL m, linkRLRRLR m⟩
def trieRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244351) (leaf 3277119)) (.fork (leaf 3326271) (.fork (leaf 3350935) (leaf 3522881)))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3260741))))) (.fork (.fork (.fork (leaf 3293509) (leaf 3342661)) (.fork (leaf 3424585) (.fork (leaf 3293515) (leaf 3359055)))) (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (.fork (leaf 3293521) (leaf 3342673))))))
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.bitC 30 2 (by decide)), (m.bitC 30 3 (by decide))⟩, ⟨(m.bitC 30 5 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 31 5 (by decide))⟩⟩⟩, ⟨⟨(m.conC 11 (by decide)), (m.bitC 33 0 (by decide))⟩, ⟨(m.bitC 33 1 (by decide)), ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩, ⟨(m.bitC 35 2 (by decide)), ⟨(m.bitC 36 4 (by decide)), (m.bitC 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩, ⟨(m.bitC 39 2 (by decide)), ⟨(m.bitC 39 4 (by decide)), (m.bitC 39 5 (by decide))⟩⟩⟩⟩⟩
def trieRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3211609)) (.fork (leaf 3359067) (.fork (leaf 3318163) (leaf 3440993)))) (.fork (.fork (leaf 3473761) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3162467) (leaf 3195235))))) (.fork (.fork (.fork (leaf 3228003) (leaf 3260771)) (.fork (leaf 3309923) (.fork (leaf 3342691) (leaf 3178861)))) (.fork (.fork (leaf 3195245) (.fork (leaf 3244397) (leaf 3309933))) (.fork (leaf 3342701) (.fork (leaf 3162479) (leaf 3211631))))))
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 43 1 (by decide))⟩, ⟨(m.bitC 44 0 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 47 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 3 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 47 5 (by decide)), ⟨(m.bitC 48 0 (by decide)), (m.bitC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 2 (by decide)), (m.bitC 48 3 (by decide))⟩, ⟨(m.bitC 48 4 (by decide)), ⟨(m.bitC 48 5 (by decide)), (m.bitC 53 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 (by decide)), ⟨(m.bitC 53 2 (by decide)), (m.bitC 53 4 (by decide))⟩⟩, ⟨(m.bitC 53 5 (by decide)), ⟨(m.bitC 54 0 (by decide)), (m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩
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
def trieRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703)))) (.fork (.fork (leaf 3375473) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3178869) (leaf 3195253))))) (.fork (.fork (.fork (leaf 3228021) (leaf 3277173)) (.fork (leaf 3342709) (.fork (leaf 3162487) (leaf 3211639)))) (.fork (.fork (leaf 3228023) (leaf 3252619)) (.fork (leaf 3277175) (.fork (leaf 3309943) (leaf 3342711))))))
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨(m.bitC 54 2 (by decide)), (m.bitC 54 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), ⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 0 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 57 0 (by decide)), (m.bitC 57 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 2 (by decide)), (m.bitC 57 3 (by decide))⟩, ⟨(m.bitC 57 5 (by decide)), ⟨(m.bitC 58 0 (by decide)), (m.bitC 58 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 58 3 (by decide)), ⟨(m.bitC 58 4 (by decide)), (m.bitC 58 5 (by decide))⟩⟩⟩⟩⟩
def trieRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3506553) (leaf 3187075)))) (.fork (.fork (leaf 3219847) (leaf 3441021)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3178881) (leaf 3244417)) (.fork (leaf 3277185) (.fork (leaf 1116999919636250640) (leaf 783715955963707422)))) (.fork (.fork (leaf 864785690750451747) (.fork (leaf 864785697394393132) (leaf 864785690951942188))) (.fork (leaf 878307491996762156) (.fork (leaf 1135012670153392192) (leaf 1135014321366990912))))))
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.bitC 59 0 (by decide)), (m.bitC 59 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 59 4 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 2 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), ⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 63 0 (by decide)), (m.bitC 63 2 (by decide))⟩, ⟨(m.bitC 63 3 (by decide)), ⟨(m.poolC true [7, 59] [32] 0 1 (by decide)), (m.poolC true [14, 22] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 31] [16] 0 0 (by decide)), ⟨(m.poolC true [21, 31] [16] 1 0 (by decide)), (m.poolC true [21, 31] [32] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [21, 31] [32] 0 1 (by decide)), ⟨(m.poolC true [31, 61] [16] 1 0 (by decide)), (m.poolC true [31, 61] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRRLLLL m, linkRRLLLR m⟩
def trieRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1144030862041055267) (leaf 1008923970718318627)) (.fork (leaf 1008923970718318659) (.fork (leaf 1080981565829988387) (leaf 1144037459110920227)))) (.fork (.fork (leaf 1144037459110920259) (leaf 7895891089861657165840)) (.fork (leaf 8264825971336519286800) (.fork (leaf 6346382602065745772560) (leaf 9297861653864642740240))))) (.fork (.fork (.fork (leaf 6420178585559972954128) (leaf 7084261372214724771856)) (.fork (leaf 7526983229984559317008) (.fork (leaf 8264852992934283558928) (leaf 8855148803294062952464)))) (.fork (.fork (leaf 9297870661063897497616) (leaf 6420241635954756255760)) (.fork (leaf 6862963493724590800912) (.fork (leaf 7084324422609508073488) (leaf 7527046280379342618640))))))
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.poolC true [41, 62] [16] 0 0 (by decide)), (m.poolC true [42, 47] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [42, 47] [32] 0 0 (by decide)), ⟨(m.poolC true [42, 55] [16] 0 0 (by decide)), (m.poolC true [47, 62] [16] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [47, 62] [32] 0 0 (by decide)), (m.poolC true [7, 11, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 11, 47] [] 0 0 (by decide)), ⟨(m.poolC true [7, 13, 21] [] 0 0 (by decide)), (m.poolC true [7, 13, 61] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 14, 22] [] 0 0 (by decide)), (m.poolC true [7, 14, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 14, 37] [] 0 0 (by decide)), ⟨(m.poolC true [7, 14, 47] [] 0 0 (by decide)), (m.poolC true [7, 14, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 14, 61] [] 0 0 (by decide)), (m.poolC true [7, 21, 22] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 28] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 31] [] 0 0 (by decide)), (m.poolC true [7, 21, 37] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8264916043329066860560) (leaf 8855211853688846254096)) (.fork (leaf 9371720687753653223440) (.fork (leaf 7084333429808762830864) (leaf 7527055287578597376016)))) (.fork (.fork (leaf 8855220860888101011472) (leaf 9371729694952907980816)) (.fork (leaf 7527091316375616405520) (.fork (leaf 7896026197850478526480) (leaf 7379562399781945344016))))) (.fork (.fork (.fork (leaf 7527136352371890192400) (leaf 7600923328666862616592)) (.fork (leaf 7822284257551779889168) (.fork (leaf 7896071233846752313360) (leaf 8265006115321614434320)))) (.fork (.fork (leaf 8855301925681393827856) (.fork (leaf 9298023783451228373008) (leaf 9371810759746200797200))) (.fork (leaf 7527172381168909221904) (.fork (leaf 9371846788543219826704) (leaf 8265060158517142978576))))))
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 21, 47] [] 0 0 (by decide)), (m.poolC true [7, 21, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 62] [] 0 0 (by decide)), ⟨(m.poolC true [7, 22, 31] [] 0 0 (by decide)), (m.poolC true [7, 22, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 22, 55] [] 0 0 (by decide)), (m.poolC true [7, 22, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 26, 37] [] 0 0 (by decide)), ⟨(m.poolC true [7, 26, 42] [] 0 0 (by decide)), (m.poolC true [7, 31, 35] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 31, 37] [] 0 0 (by decide)), (m.poolC true [7, 31, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 41] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 42] [] 0 0 (by decide)), (m.poolC true [7, 31, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 31, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 61] [] 0 0 (by decide)), (m.poolC true [7, 31, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 35, 37] [] 0 0 (by decide)), ⟨(m.poolC true [7, 35, 62] [] 0 0 (by decide)), (m.poolC true [7, 37, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def trieRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855355968876922372112) (leaf 9150503874056812068880)) (.fork (leaf 9371864802941729341456) (.fork (leaf 7896134284241535614992) (leaf 8855364976076177129488)))) (.fork (.fork (leaf 9150512881256066826256) (leaf 8265105194513416765456)) (.fork (leaf 8855401004873196158992) (.fork (leaf 9150548910053085855760) (leaf 9371909838938003128336))))) (.fork (.fork (.fork (leaf 8855446040869469945872) (leaf 9298167898639304491024)) (.fork (leaf 9371954874934276915216) (.fork (leaf 9150666003643397701648) (leaf 9298239956233342550032)))) (.fork (.fork (leaf 9372026932528314974224) (leaf 9298275985030361579536)) (.fork (leaf 9372062961325334003728) (.fork (leaf 9372080975723843518480) (leaf 7895918115857467949080))))))
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 37, 55] [] 0 0 (by decide)), (m.poolC true [7, 37, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 37, 62] [] 0 0 (by decide)), ⟨(m.poolC true [7, 38, 42] [] 0 0 (by decide)), (m.poolC true [7, 38, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 38, 59] [] 0 0 (by decide)), (m.poolC true [7, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 42, 59] [] 0 0 (by decide)), (m.poolC true [7, 42, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 47, 55] [] 0 0 (by decide)), (m.poolC true [7, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 47, 62] [] 0 0 (by decide)), ⟨(m.poolC true [7, 55, 59] [] 0 0 (by decide)), (m.poolC true [7, 55, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 55, 62] [] 0 0 (by decide)), (m.poolC true [7, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 59, 62] [] 0 0 (by decide)), ⟨(m.poolC true [7, 61, 62] [] 0 0 (by decide)), (m.poolC true [11, 14, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8264852997332330070040) (leaf 9371657641756916432920)) (.fork (leaf 7084324427007554584600) (.fork (leaf 6715398552731947221016) (leaf 8855220865286147522584)))) (.fork (.fork (leaf 7600878297068635340824) (leaf 7896026202248525037592)) (.fork (leaf 9371765728147973521432) (.fork (leaf 8265006119719660945432) (leaf 7896134288639582126104))))) (.fork (.fork (.fork (leaf 9371900836136794882072) (leaf 8265105198911463276568)) (.fork (leaf 8855401009271242670104) (.fork (leaf 9371909843336049639448) (leaf 9371954879332323426328)))) (.fork (.fork (leaf 9298239960631389061144) (.fork (leaf 7084261378811794538524) (leaf 7084324429206577840156))) (.fork (leaf 8265006121918684200988) (.fork (leaf 9298023790048298139676) (leaf 9371810766343270563868))))))
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.poolC true [11, 14, 47] [] 0 0 (by decide)), (m.poolC true [11, 14, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 21, 31] [] 0 0 (by decide)), ⟨(m.poolC true [11, 22, 26] [] 0 0 (by decide)), (m.poolC true [11, 22, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 26, 38] [] 0 0 (by decide)), (m.poolC true [11, 26, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 26, 62] [] 0 0 (by decide)), ⟨(m.poolC true [11, 31, 47] [] 0 0 (by decide)), (m.poolC true [11, 38, 42] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 41, 62] [] 0 0 (by decide)), (m.poolC true [11, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [11, 42, 62] [] 0 0 (by decide)), (m.poolC true [11, 47, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [13, 14, 31] [] 0 0 (by decide)), (m.poolC true [13, 21, 31] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [13, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [13, 31, 61] [] 0 0 (by decide)), (m.poolC true [13, 31, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRRLRLL m, linkRRLRLR m⟩
def trieRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6420241643651337650206) (leaf 6715389548831227346974)) (.fork (leaf 7084324430306089467934) (.fork (leaf 6715398556030482104350) (leaf 6862972508620426952734)))) (.fork (.fork (leaf 8855220868584682405918) (leaf 9371729702649489375262)) (.fork (leaf 7600878300367170224158) (.fork (leaf 7896026205547059920926) (leaf 9371765731446508404766))))) (.fork (.fork (.fork (leaf 7600923336363444011038) (leaf 7822284265248361283614)) (.fork (leaf 8265006123018195828766) (.fork (leaf 9150449838557864919070) (leaf 9298023791147809767454)))) (.fork (.fork (leaf 9371810767442782191646) (leaf 8265042151815214858270)) (.fork (leaf 8855337962174994251806) (.fork (leaf 9298059819944828796958) (leaf 9371846796239801221150))))))
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.poolC true [14, 21, 22] [] 0 0 (by decide)), (m.poolC true [14, 21, 26] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 21, 31] [] 0 0 (by decide)), ⟨(m.poolC true [14, 22, 26] [] 0 0 (by decide)), (m.poolC true [14, 22, 28] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 22, 55] [] 0 0 (by decide)), (m.poolC true [14, 22, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 26, 38] [] 0 0 (by decide)), ⟨(m.poolC true [14, 26, 42] [] 0 0 (by decide)), (m.poolC true [14, 26, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 31, 38] [] 0 0 (by decide)), (m.poolC true [14, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [14, 31, 59] [] 0 0 (by decide)), (m.poolC true [14, 31, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 31, 62] [] 0 0 (by decide)), (m.poolC true [14, 35, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 35, 55] [] 0 0 (by decide)), ⟨(m.poolC true [14, 35, 61] [] 0 0 (by decide)), (m.poolC true [14, 35, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855355976573503766558) (leaf 9150503881753393463326)) (.fork (leaf 9371864810638310735902) (.fork (leaf 8265069173412979130398) (leaf 8855364983772758523934)))) (.fork (.fork (leaf 9298086841542593069086) (leaf 8855401012569777553438)) (.fork (leaf 9371909846634584522782) (.fork (leaf 8855446048566051340318) (leaf 9298239963929923944478))))) (.fork (.fork (.fork (leaf 9372026940224896368670) (leaf 9372062969021915398174)) (.fork (leaf 6862972516317008347180) (.fork (leaf 7084333445201925619756) (leaf 7527055302971760164908)))) (.fork (.fork (leaf 7600842279266732589100) (.fork (leaf 8855220876281263800364) (leaf 9297942734051098345516))) (.fork (leaf 9371729710346070769708) (.fork (leaf 7084360466799689891884) (leaf 7084369473998944649260))))))
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.poolC true [14, 37, 55] [] 0 0 (by decide)), (m.poolC true [14, 37, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 37, 62] [] 0 0 (by decide)), ⟨(m.poolC true [14, 38, 47] [] 0 0 (by decide)), (m.poolC true [14, 38, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 38, 61] [] 0 0 (by decide)), (m.poolC true [14, 42, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 42, 62] [] 0 0 (by decide)), ⟨(m.poolC true [14, 47, 55] [] 0 0 (by decide)), (m.poolC true [14, 55, 61] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 55, 62] [] 0 0 (by decide)), (m.poolC true [14, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 28] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 31] [] 0 0 (by decide)), (m.poolC true [21, 22, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 22, 38] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 55] [] 0 0 (by decide)), (m.poolC true [21, 22, 61] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [21, 22, 62] [] 0 0 (by decide)), ⟨(m.poolC true [21, 25, 31] [] 0 0 (by decide)), (m.poolC true [21, 26, 31] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def trieRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527091331768779194412) (leaf 7896026213243641315372)) (.fork (leaf 7084387488397454164012) (.fork (leaf 7379562415175108132908) (leaf 7527136367765052981292)))) (.fork (.fork (leaf 7600923344060025405484) (leaf 7822284272944942678060)) (.fork (leaf 7896071249239915102252) (.fork (leaf 8265006130714777223212) (leaf 8855301941074556616748))))) (.fork (.fork (.fork (leaf 9150449846254446313516) (leaf 9298023798844391161900)) (.fork (leaf 9371810775139363586092) (.fork (leaf 8265042159511796252716) (leaf 8855337969871575646252)))) (.fork (.fork (leaf 7600977387255553949740) (leaf 8265060173910305767468)) (.fork (leaf 8855355984270085161004) (.fork (leaf 8265069181109560524844) (leaf 8855364991469339918380))))))
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨(m.poolC true [21, 26, 37] [] 0 0 (by decide)), (m.poolC true [21, 26, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 28, 31] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 35] [] 0 0 (by decide)), (m.poolC true [21, 31, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 31, 38] [] 0 0 (by decide)), (m.poolC true [21, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 42] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 47] [] 0 0 (by decide)), (m.poolC true [21, 31, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 31, 59] [] 0 0 (by decide)), (m.poolC true [21, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 62] [] 0 0 (by decide)), ⟨(m.poolC true [21, 35, 47] [] 0 0 (by decide)), (m.poolC true [21, 35, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 37, 38] [] 0 0 (by decide)), (m.poolC true [21, 37, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [21, 38, 47] [] 0 0 (by decide)), (m.poolC true [21, 38, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855446056262632734764) (leaf 9372026947921477763116)) (.fork (leaf 7896017207143898185774) (.fork (leaf 7084387489496965791790) (leaf 8855274920576303972398)))) (.fork (.fork (leaf 9371783754641110941742) (leaf 7527136368864564609070)) (.fork (leaf 7896071250339426730030) (.fork (leaf 8265006131814288850990) (leaf 8855301942174068244526))))) (.fork (.fork (.fork (leaf 9150449847353957941294) (leaf 9298023799943902789678)) (.fork (leaf 9371810776238875213870) (.fork (leaf 9371846805035894243374) (leaf 8855355985369596788782)))) (.fork (.fork (leaf 9150503890549486485550) (.fork (leaf 9371864819434403758126) (leaf 9371873826633658515502))) (.fork (leaf 8265105211006091182126) (.fork (leaf 9298122879135705120814) (leaf 8855446057362144362542))))))
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [21, 47, 55] [] 0 0 (by decide)), (m.poolC true [21, 55, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 25, 42] [] 0 0 (by decide)), ⟨(m.poolC true [22, 28, 31] [] 0 0 (by decide)), (m.poolC true [22, 28, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 28, 62] [] 0 0 (by decide)), (m.poolC true [22, 31, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 42] [] 0 0 (by decide)), ⟨(m.poolC true [22, 31, 47] [] 0 0 (by decide)), (m.poolC true [22, 31, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 31, 59] [] 0 0 (by decide)), (m.poolC true [22, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 62] [] 0 0 (by decide)), ⟨(m.poolC true [22, 35, 62] [] 0 0 (by decide)), (m.poolC true [22, 37, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 37, 59] [] 0 0 (by decide)), ⟨(m.poolC true [22, 37, 62] [] 0 0 (by decide)), (m.poolC true [22, 38, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [22, 42, 47] [] 0 0 (by decide)), ⟨(m.poolC true [22, 42, 61] [] 0 0 (by decide)), (m.poolC true [22, 47, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRRRLLL m, linkRRRLLR m⟩
def trieRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954891426951331886) (leaf 9298239972726016966702)) (.fork (leaf 9372026949020989390894) (.fork (leaf 9372062977818008420398) (leaf 9372080992216517935150)))) (.fork (.fork (leaf 7896071253637961613364) (leaf 9371810779537410097204)) (.fork (leaf 9371864822732938641460) (.fork (leaf 7896134304032744914996) (leaf 8265105214304626065460))))) (.fork (.fork (.fork (leaf 8855401024664405458996) (leaf 9372080995515052818484)) (.fork (leaf 9150422830154240180278) (.fork (leaf 7896071254737473241142) (leaf 9371810780636921724982)))) (.fork (.fork (leaf 9371846809433940754486) (leaf 7896125297933001785398)) (.fork (leaf 8265060179407863906358) (.fork (leaf 9371864823832450269238) (leaf 7896134305132256542774))))))
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 47, 62] [] 0 0 (by decide)), (m.poolC true [22, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [22, 59, 62] [] 0 0 (by decide)), (m.poolC true [22, 61, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [25, 31, 42] [] 0 0 (by decide)), (m.poolC true [25, 31, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 37, 62] [] 0 0 (by decide)), ⟨(m.poolC true [25, 38, 42] [] 0 0 (by decide)), (m.poolC true [25, 42, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 42, 55] [] 0 0 (by decide)), (m.poolC true [25, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 28, 59] [] 0 0 (by decide)), ⟨(m.poolC true [26, 31, 42] [] 0 0 (by decide)), (m.poolC true [26, 31, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [26, 35, 62] [] 0 0 (by decide)), (m.poolC true [26, 37, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 37, 47] [] 0 0 (by decide)), ⟨(m.poolC true [26, 37, 62] [] 0 0 (by decide)), (m.poolC true [26, 38, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371873831031705026614) (leaf 8855401025763917086774)) (.fork (leaf 9298122883533751631926) (.fork (leaf 8855446061760190873654) (leaf 9371954895824997842998)))) (.fork (.fork (leaf 9150666024534118629430) (leaf 9298239977124063477814)) (.fork (leaf 9372026953419035902006) (.fork (leaf 9372062982216054931510) (leaf 9372080996614564446262))))) (.fork (.fork (.fork (leaf 7822284280641524072506) (leaf 7896071256936496496698)) (.fork (leaf 8265006138411358617658) (.fork (leaf 8855301948771138011194) (leaf 9150449853951027707962)))) (.fork (.fork (leaf 9298023806540972556346) (.fork (leaf 9371810782835944980538) (leaf 9298276008120105762874))) (.fork (leaf 7527172407557188288576) (.fork (leaf 8265042170506912530496) (leaf 8855337980866691924032))))))
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [26, 38, 62] [] 0 0 (by decide)), (m.poolC true [26, 42, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 42, 61] [] 0 0 (by decide)), ⟨(m.poolC true [26, 47, 55] [] 0 0 (by decide)), (m.poolC true [26, 47, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [26, 55, 59] [] 0 0 (by decide)), (m.poolC true [26, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [26, 59, 62] [] 0 0 (by decide)), (m.poolC true [26, 61, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [28, 31, 41] [] 0 0 (by decide)), (m.poolC true [28, 31, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [28, 31, 55] [] 0 0 (by decide)), (m.poolC true [28, 31, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [28, 31, 61] [] 0 0 (by decide)), ⟨(m.poolC true [28, 31, 62] [] 0 0 (by decide)), (m.poolC true [28, 59, 61] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [31, 35, 37] [] 0 0 (by decide)), ⟨(m.poolC true [31, 35, 47] [] 0 0 (by decide)), (m.poolC true [31, 35, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def trieRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371846814931498893376) (leaf 7600977398250670227520)) (.fork (leaf 8855355995265201438784) (.fork (leaf 9298077853035035983936) (leaf 9371864829330008408128)))) (.fork (.fork (leaf 7896134310629814681664) (leaf 8265069192104676802624)) (.fork (leaf 8855365002464456196160) (.fork (leaf 9298086860234290741312) (leaf 9371873836529263165504))))) (.fork (.fork (.fork (leaf 7896161332227578953792) (leaf 9371900858127027437632)) (.fork (leaf 8265105220901695832128) (.fork (leaf 8855401031261475225664) (leaf 9371909865326282195008)))) (.fork (.fork (leaf 8855446067257749012544) (leaf 9298167925027583557696)) (.fork (leaf 9371954901322555981888) (.fork (leaf 9298239982621621616704) (leaf 9372026958916594040896))))))
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨(m.poolC true [31, 35, 62] [] 0 0 (by decide)), (m.poolC true [31, 37, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [31, 37, 61] [] 0 0 (by decide)), (m.poolC true [31, 37, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 38, 42] [] 0 0 (by decide)), (m.poolC true [31, 38, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 38, 55] [] 0 0 (by decide)), ⟨(m.poolC true [31, 38, 61] [] 0 0 (by decide)), (m.poolC true [31, 38, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 41, 42] [] 0 0 (by decide)), (m.poolC true [31, 41, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 42, 47] [] 0 0 (by decide)), ⟨(m.poolC true [31, 42, 55] [] 0 0 (by decide)), (m.poolC true [31, 42, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 47, 55] [] 0 0 (by decide)), (m.poolC true [31, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 47, 62] [] 0 0 (by decide)), ⟨(m.poolC true [31, 55, 61] [] 0 0 (by decide)), (m.poolC true [31, 55, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372062987713613070400) (leaf 9372081002112122585152)) (.fork (leaf 8855355999663247949896) (.fork (leaf 9150503904843137646664) (leaf 9371954905720602493000)))) (.fork (.fork (leaf 9372026963314640552008) (leaf 9298276015816687157320)) (.fork (leaf 9372062992111659581512) (.fork (leaf 8855365009061525962828) (leaf 9150512914241415659596))))) (.fork (.fork (.fork (leaf 9298113888429124780108) (leaf 8855401037858544992332)) (.fork (leaf 9150548943038434689100) (.fork (leaf 8855446073854818779212) (leaf 9150593979034708475980)))) (.fork (.fork (leaf 9150666036628746534988) (.fork (leaf 9298239989218691383372) (leaf 9372026965513663807564))) (.fork (leaf 9298276018015710412876) (.fork (leaf 9372062994310682837068) (leaf 9372081008709192351820))))))
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [31, 59, 62] [] 0 0 (by decide)), (m.poolC true [31, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [35, 37, 59] [] 0 0 (by decide)), (m.poolC true [35, 47, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 55, 62] [] 0 0 (by decide)), (m.poolC true [35, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 59, 62] [] 0 0 (by decide)), ⟨(m.poolC true [37, 38, 55] [] 0 0 (by decide)), (m.poolC true [37, 38, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [37, 41, 61] [] 0 0 (by decide)), (m.poolC true [37, 42, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 42, 59] [] 0 0 (by decide)), ⟨(m.poolC true [37, 47, 55] [] 0 0 (by decide)), (m.poolC true [37, 47, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [37, 55, 59] [] 0 0 (by decide)), ⟨(m.poolC true [37, 55, 61] [] 0 0 (by decide)), (m.poolC true [37, 55, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [37, 59, 61] [] 0 0 (by decide)), ⟨(m.poolC true [37, 59, 62] [] 0 0 (by decide)), (m.poolC true [37, 61, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRRRRLL m, linkRRRRLR m⟩
def trieRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896161339924160348238) (leaf 9371900865823608832078)) (.fork (leaf 8265105228598277226574) (.fork (leaf 8855401038958056620110) (leaf 9298122896727891165262)))) (.fork (.fork (leaf 9371909873022863589454) (leaf 9150593980134220103758)) (.fork (leaf 9298239990318203011150) (.fork (leaf 9372026966613175435342) (leaf 9372062995410194464846))))) (.fork (.fork (.fork (leaf 9372081009808703979598) (leaf 8265105231896812109908)) (.fork (leaf 8855401042256591503444) (.fork (leaf 9298239993616737894484) (leaf 9372026969911710318676)))) (.fork (.fork (leaf 8855446079352376918102) (.fork (leaf 9150593984532266614870) (leaf 9298167937122211463254))) (.fork (leaf 9371954913417183887446) (.fork (leaf 9298239994716249522262) (leaf 9372026971011221946454))))))
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [38, 41, 42] [] 0 0 (by decide)), (m.poolC true [38, 41, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 42, 47] [] 0 0 (by decide)), ⟨(m.poolC true [38, 42, 55] [] 0 0 (by decide)), (m.poolC true [38, 42, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [38, 42, 62] [] 0 0 (by decide)), (m.poolC true [38, 47, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [38, 55, 62] [] 0 0 (by decide)), (m.poolC true [38, 59, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [38, 61, 62] [] 0 0 (by decide)), (m.poolC true [41, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [41, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [41, 55, 61] [] 0 0 (by decide)), (m.poolC true [41, 55, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [42, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [42, 47, 59] [] 0 0 (by decide)), (m.poolC true [42, 47, 61] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [42, 47, 62] [] 0 0 (by decide)), ⟨(m.poolC true [42, 55, 61] [] 0 0 (by decide)), (m.poolC true [42, 55, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150666047623862812768) (leaf 9372026976508780085344)) (.fork (leaf 9298276029010826690656) (.fork (leaf 9372063005305799114848) (leaf 9298276037806919712880)))) (.fork (.fork (leaf 9372063014101892137072) (leaf 9372081028500401651824)) (.fork (leaf 9372081032898448162936) (.fork (leaf 1163278) (leaf 1212436))))) (.fork (.fork (.fork (leaf 1310752) (leaf 1392682)) (.fork (leaf 1458226) (.fork (leaf 1556542) (leaf 1622086)))) (.fork (.fork (leaf 1704016) (.fork (leaf 1769560) (leaf 1933420))) (.fork (leaf 1949806) (.fork (leaf 1998964) (leaf 2097280))))))
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [47, 55, 59] [] 0 0 (by decide)), (m.poolC true [47, 55, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [47, 59, 61] [] 0 0 (by decide)), ⟨(m.poolC true [47, 59, 62] [] 0 0 (by decide)), (m.poolC true [55, 59, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [55, 59, 62] [] 0 0 (by decide)), (m.poolC true [55, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [59, 61, 62] [] 0 0 (by decide)), ⟨(m.poolC false [6] [] 0 0 (by decide)), (m.poolC false [9] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [15] [] 0 0 (by decide)), (m.poolC false [20] [] 0 0 (by decide))⟩, ⟨(m.poolC false [24] [] 0 0 (by decide)), ⟨(m.poolC false [30] [] 0 0 (by decide)), (m.poolC false [34] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [39] [] 0 0 (by decide)), ⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [53] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC false [54] [] 0 0 (by decide)), ⟨(m.poolC false [57] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128, 2952957953, 5100441602, 9395408899, 2953023492, 9395474438, 5100638215, 17985540104, 2555188035206958122131335024649, 36243148810, 37316890635, 39464374284, 43759341581, 52349276174, 37316956175, 39464439824, 43759407121, 39464570898, 43759538195, 52349472788, 52349734933, 234555518615963271040208918, 151735020720151, 151736094461976, 327691245096985, 327692318838810, 362878838411291, 50581561643036, 437642407940125, 437644018552862, 437650461003807, 32988838858784, 94561490014241, 94562026885154, 340886995439651, 376071367528484, 446440111706149, 376074588753958, 446447627898919, 340888606314536, 393665164447785, 464033908625450, 393666775060523, 464041961689132, 28187594803, 28186021940, 2931567749578026532118177517621, 44834132022, 47518552119, 49666035768, 44833214521, 62550937658, 47518486587, 49665970236, 44296343613, 62550872126, 49666363455, 47517569088, 62551265345, 49665052738, 62551527491, 62549954628, 280497946928769688548937797, 142949665509446, 248502781775943, 389274098110536, 424459007135817, 389274097193034, 530012123402315, 424459007070284, 389273560322125, 530012123336782, 424459006152783, 530016418435152, 530012122419281, 125358553469010, 142951813255251, 266097115566164, 406868431900757, 424461154881622, 547606457192535, 424461154816088, 547606457127001, 547608604741722, 25504419936, 3426765531565534634112317198433, 59868352610, 59331154019, 59330891876, 67384545381, 59329319014, 59867762791, 67384610920, 59866189929, 56646537322, 67384217707, 56644964460, 67383955565, 67382382702, 302264220284761723038929007, 213330223075440, 213330222813297, 274902874230898, 494839563456627, 556413288878196, 494839561883765, 556412214612086, 486039173894263, 556412213039224, 213330760011897, 213330759749754, 279301994811515, 279301457416316, 279301455843453, 494840100655230, 494840100393087, 560811335454848, 494840098820225, 490439906398338, 560810798321795, 490439904825476, 560810798059653, 490437757341830, 560810796486791, 27652165768, 28725907593, 30873391242, 27113132171, 28725973132, 27651051662, 30873587855, 3505984024444309669313946652816, 62016098449, 63089840274, 65237323923, 63089905812, 65237389461, 65237520534, 65235161239, 292594584795459331124433048, 257314983678105, 239720649101466, 257312835145883, 521231064535196, 538823250579613, 538824324321438, 521229988696223, 538822174740640, 261713567125665, 525629111111842, 512434433659043, 543222907768996, 525628573192357, 525628572143782, 508027796164775, 266112150573224, 248517815996585, 266110002041002, 530027157622955, 547619343667372, 512434433724589, 530027157557422, 512433896853679, 547621491216560, 530027156639921, 547619342684338, 244120844341427, 239722258862260, 244120305373365, 525630184984758, 552018464051383, 521231600554168, 521231599505593, 552019000922298, 525629646016699, 552017925083324, 516824963059901, 261715178131646, 552020611797183, 538825934344384, 538825933295809, 552020072829122, 534419296850115, 279309511921860, 560818852565189, 556420268921030, 556420268658887, 556420267086024, 560818315432137, 560818315169994, 560818313597131, 552020073091276, 326421482892980178360176848, 2674044790368339082910848487633, 324003336069812545592398035, 252694866650844881509224672, 215351893402433200883840001504459231464, 3624840776063411265823424483562, 440067299509684089301143788, 360276276088938206203384050, 3208882039284141689260636279031, 3704068939758537464298861203706, 296222541981125046874837244, 4413855304053756161, 440067299581741681996075267, 440067299473642096799650053, 47815924366840888201482, 29517366838633557070098, 160533261357331, 160535408840980, 318895152140565, 442040454451478, 318895152075031, 442040454385944, 442042602000665, 349686847082778, 345288263176475, 411259498238236, 349686309949725, 349686309687582, 411260035109151, 9933263136, 11543875873, 44297195810, 44834066723, 45907808548, 48055292197, 398069653999910, 380475319423271, 402468237447464, 384873902870825, 402466088915242, 508023501197611, 18524246316, 20134859053, 53425049902, 54498791727, 56646275376, 173743509180721, 455252849824050, 450854264344883, 516826037850420, 455252310855989, 191337842970934, 472846644646199, 4305881101840650555, 452156853015887138560610621, 3505984025182179432262329012543, 336094070185633119392731457, 2070076343028820476701925151047, 9322795078997225012365935574403554449977413998, 2070084813773627189694323986822, 170825920045244686762172084766524772776, 5198850516803259168326135383590999073574001383159508668889, 35273940115872679432673, 1274156102224233054660366874854752697160175, 362798418403323416451828996644380799324573829291897757095531310127572488851967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 209854448722479530609580361255969733281067968113603659962091935872949222850029932518881743401901767424111565654926867692443107613440858886061457147827183527403211514007659460170894255125978431700047938945818627352026707356747388721289226223476400523376587619981503846884803948174579476895633941430714543086970182920660147741754613360256665141176211158999417784529800501999109442319935374155832196480897058660562294174716664739824988885054964573958098815295309722647303082497324478572206574695541401844503053993832770565766638640170731258258727807286013814726850445990504864260915416604656874876143035865270581485965579078759558511006293214572474729797858906028412194070687834501506448375294193769182933592781407738539411339624555759209742479842043025390784774417609916521294810085657480475531647520568350662167370091889842836721993427920087298894660164918189347473745850089956156865578761331484774023701401799908317922203969017691027161027437668630888427357864356073267561382363719568485136494052476750033074657427795568520815533534291097044131728683663281898639408297201764908651875011429894469219124900875977981569765938733380216019293237469489364532194719079177680665653529368199815119431259371319558355718702131824043060944760040762089648654051561886052403467568856135465430705463079392818484358681255034924759182993667356361602009470753635468528524439875600553983065988845234705125455950477011224231568407825030986268095979034255567966143180538831058664472076971948678646293044548008413419878630547426676254605792327318311303053331697747699015845064318873248021593216091649627404515483125985930660918109104336352457082064585054705246691825862609594847186363657464512851557190897497443369146891376061609323520818868923363341244696899062530486265337307328357155531095056232167104302319561133246779379070213835913419873691268293397663121984825003676681950703966254836381092902320472402985053772822737584846048648101534179642100214433143380476363938972525656756213601200436688221354088189061106104104816736100797465752021662945325458962576920425491191896706546830834857208472168190673477469882788477337812556801136969319964830477880266907389006543155932468117992385447997588872165608534037534175547236761518476556176033052728209358113217374030921891278656958060544856084302623757858634176929091145599882554547064995806783784368122616296112683721252679337219863319266691948988367629519291094415708335639501978357276407753562473167395067584422460426201511013029996522317990259682484636805558898601214285788276724128376501942289836593421781105011161994926676622850126262942365580498435522275875735355873886541676881170444943927019744999085585377748307689376828468594951032900928819181305757890171632358171210816965861620929662184035579519197141597296757329936470627885409314815071272784176407329871964853543261804433278010209133806726695392567160769450444184675103617736673402626803793073982860731337535929971799416974843089850763881146237153729096936821314959989161985379784802134718623627511321165091551054446870793663273988781026906082230907513491306753270461901343679034769818520389394275123588401934711665757278177090421356167139378240582414969098006472309468033780740697401401406342278732085628042185925963733129918496776904332490768012220018566820657788089133426220054920638278611043810945811183933892192183456477088725572551250973065138806153147311229176505755757669817660524444621623207090170635003184883732519866480530658295735530513792408505734106939217315812374721627215588632953386192998074500816501711882810630487284558018357320995882863198228021011166039193453639659869660992364689189885793806903563214533983480609515588254006164577502595404509526152544201164301784744706938079677402039278453060046531051617226143876950640266949534975501695260875612870595126434518256580133926444815391035438660764805519386819843867303599794161206226902404132206645507784706)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [336094070185633119123902989, 5198850516803259168326135383590999074607019049087414997794, 516816371061539, 25800502704165531526938656221631269, 4630230437648012070, 88431197660649185954618519382868219209756834992940, 34535746049770661581616, 109798921009, 1079570767099259276810846016310, 282916093679866526156788541, 2426642974503606315908101051199, 21905804651392263586285934392578880, 2545511825121883946485714785090, 30698534977287810683717, 4630195255420916550, 304685909243114665285391176, 282914322756406653020869451, 18986058809511799206424135215846221, 310731423694782967957623630, 224887064150640360269878095, 291381820521664366560678736, 4630124879697417041, 105504936786, 282916093643837729137824595, 21906339423355347720467039681581909, 104967148377, 80271086426, 34978161647362199851867, 4269792922063672156, 108725244765, 286543609098567353704354657, 104431194978, 80271020899, 34978467907539690820452, 108725506917, 3892221316701348315082473411431, 4341925277524824936, 4305896496074789739, 109799248748, 106578023277, 4630230445700158318, 98524697456, 3713972458892030755990784119665, 104430277491, 4341995663449789300, 234558027427200491067675509, 302264220284744116625576823, 307103760846306325154501496, 307102579966384845667210105, 307104351142116683860153210, 100672443260, 2377133842644538224448683611008, 4305826111223567234, 97988744068, 108725179269, 97987761030, 441269140572431575538897799, 30403369086298324702089, 291386101247223754811315084, 360276275782656048146584463, 3624840776063537419394381976465, 288958951331945668921430934, 3704060476982382040746234155927, 3704068939758537492895560831897, 29532416551224362213075976638010266, 29532466068825933628286972602979227, 309518217960349259887186844, 35274318451234243580831, 104430539680, 34535439789593975919522, 31479527886474730065143904293229478, 107652420519, 360275980904997632761566123, 107116204972, 100673950638, 310731423730879941410493361, 3441099801617241010, 37783273856428839277492, 327693926732725, 249062038119499665408201654, 37783417989211248923576, 508027794297785, 85640713147, 43756622780, 2456369260485004345150573810621, 2426655065237541977100422648768, 37635771858063805027270, 309522645232970145708020679, 109799904200, 307102580146612414583346121, 107651503050, 4630230444090528715, 109798986700, 106581103565, 4630261197396972494, 296221362254303218649109456, 170161630565911932471984976285642920915, 302264220284744124678640597, 12840357173331585602518, 3477190172362085335, 309513494981306462778692568, 360274800259302933496501211, 20609424144278321525923135557997534, 3441134990283707359, 31289191099809183470561, 34535655962376089703395, 2515794008852941277122877494248, 2456363213199142577479645959149, 282914322738392259615364079, 2396930002645363971935742301169, 304685909297157852225967090, 37783526042610782114806, 3605016810178294709234698720249, 19960248356241454862967682036438012, 3909566517009912829, 2278062367299774973199473906686, 2545511823203314505018314789887]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3096638057122086877083011690922923905299963102562601703784411795745470515711855561823550203814870695038976311655605695259383880233295864642499417464823111550464770304003433956819628984249160694318014284261640644221447545460162227345586022511700281868017871942387800632914682330947324088037383937432471729402164764509566431603589429545827484136677479295538142790884581190567798725253781111860543436728815700999513293721800625908799003808632003101983312250693061507775241464655018651852688199547498046826363754727183533138400176322499956630701238217442713012492069900027895841507576792470040695260387205153715363966512780074052290319995207124440413645829650610130363792890318254170345085769841444887734418756390239137667141653583989958889139511334031909317494334653893299772643299818135769869283999089885855996259847942224949824280695401140179277908849884467179583485770093527984589655004249008721503471233932667544449304608143332932205173725814688223344308346440561286469393217140741856137589486890148956680946518567555788639877159558673258769958916821627772901678715737879098162130045071857017877799038081876351116205193204987950110854201046280431029404042718189192426890402052908346193983960105453204921971419701484808065228689768528038177537227355528116319943857216019655708850817300719912818078649887511469995492855969258764879556505492713155824060743402052099474862025055106510318118863999310217119337487246858916486161545363114799792761302437099284129376735457854557961613342844524109316186917898628631984484218032637546370291872409781476722421260935756782185751866761856312518346377421382668570170907503529209985389669461153962280700588876886096476325415674058669360110045820890831082334361147054974365857548653933689049645426874115175057455168523987340694531787461960662674317973222123653719118099295844724278507930252451117405723467116773417850441801424633384662036546926027699734942464255077192976055236186756996596082184459173893345621268875657671645875184250175400992563464212591541194182327117641625303221259701663995692377248822411095714544086768293272243466788085231636647651890182541888844615478285584101414754766120349859703101963738300051751984033023648593557331601561973648537826313736732740000872994943617204346558012482264970314048936111712407374732997783591261606217803715349675565784743939022848849666834202039606450807914076615321079800969783092467491974153497246010734857814481011012106713107889203398818663362804249779189370095770150250822517118575027444639203259951810506601092846860771263586032370853669114237649644096785920322330642049263301197448097499100033275729378225969316588637609706487363790555201937221482886412683159748944336520232210085828470786123557012371562735656626354747084036568101135413018733877214168597914872695067441540470902045327109503250585305175747456455756836283773083998866872231306691409689909813390025699609552400518325460439930249346766454938250119586629632181667515275233980215733595504263278746410815836761686610836326709769477136252154252999636358983948635889077681916867812307487058728081121200526301879100107680922908465792985458994038246096596372453562708080758543096858447663174794671322291248371715339871646171687428748463650108918253939282591778949534689345930292)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [282914027590487080262538245, 35272750967625133495305, 307102432572666420636619787, 37635501712460545758222, 1932877624378492359522824680661378485556245, 20932100384416138950397825766265878, 3477190176657052695, 3369077393026126872, 2515777082415457099769112368154, 278084523048611640372302875, 3505990070254161492763817120796, 292587500344869952759075869, 2951380835130802579240790332446, 3605037362212430174480103773217, 2377091525811669604890753373219, 4594096081605694500, 104429884453, 3605037364130927606744595436583, 3605037361917120086937607443496, 2535592585820268684139981968425, 3624840777244165084301975032874, 292586910049059594053424171, 4522025259873408045, 307104351286267064898032686, 210376411891831531817604144, 2297847644754470472701245133874, 4305900895195042867, 35274030203265905497142, 287752387416295784408486967, 35273363595746747782202, 3624832313582673963419201541179, 43756360764, 305675507274814, 3369077387656762431, 634604477260013644933420316569657256921649871975781444, 516799457465413, 516799994336327, 3152761648361837642, 3152656089875944524, 34533421908654306038864, 3368828874138129491, 308308847743324469002736727, 209168370885259143651169371, 212796477500573814232618078, 4053690518358987871, 4341920894510699616, 265993936614647516295763043, 265993934939246879039722599, 265993936614647516293928042, 3693393737043940459, 4558146454257276012, 4125748104881640557, 3693398125158339695, 3981632899356562545, 4341973672143492210, 4341920879478314099, 4341964876049552500, 4053690503326602357, 3729431345188312182, 3729431330155926647, 4053694917479240824, 4341925293630952569, 4341986866283025530, 290172600617121614513312891, 290175256984305821800731772, 290176733120148493290574973, 37192959956887650309246, 304684728507378757650486399, 290176733156181688892986496, 323269840999553, 508019204363394, 508003902231683, 512434429432964, 299846663685355650492929157, 299845187909774555545867398, 299846663649300452309996679, 290175256984297025707709576, 270830968239023455352919177, 278084523048624850617963658, 88431197660649185711130564096660056183729151415436, 280500454965218425595663503, 301056769555954510351602834, 299846663685355637608027283, 2612263714325730454, 4053433200155825305, 4053521161086047388, 4053725670248813726, 2864634648582952095, 2864630228256298144, 4017560528956167330, 4377910103741371555, 3333061760885855397, 2297835554463022383127321973927, 3260861230336316586, 3260968982475838636, 3188928996193932462, 3116853809969960111, 3369077396783568048, 4341920886995424433, 4558093669109208242, 4558172833946408115, 304683842955524043387049140, 304684728507378749060551861, 304685909243079472323368118, 304685908990877893190620343, 304685023547162355132142776, 304685909243114656695456953, 307104351286231871936009402, 256315298033415040828839099, 31288920883831537013948, 3188933376522785982, 3188867416025666752, 3188867416026256578, 4341859296895046852, 4341859297431917766, 3188933381892412616, 3188933394777969866, 3188867403140764876, 3188933394776397006, 4341859302264673488, 4341859302263755986, 3477168173808030932, 3477168173807047894, 212796477500468256284513497, 222469359833067532183114972, 258740529235070465108808925, 296886930445535, 3729222405496181986, 3152761648360920293, 3729426911974593767, 2864425711039878378, 3603121613245453549, 3477181380564030702, 4594074088151913711, 3369094989507138800, 3297019798988199153, 3297002180763522291, 3369094985212171508, 3333066162154575094, 4377910104278242551, 4594082886392419576, 3477190178804536569, 3369094991117358330, 4594074083856946427, 278084522940525249315411196, 25680966524044458661117, 282916093679888522831795454, 224885883414904452634973439, 30403369086298320475392, 307102580074502035397350657, 307101694630786497338873090, 307102580146559629435278595, 307102580146612405993411844, 307097561551136128874452230, 307095495732073823471604999, 292587500380938336491607304, 292587500380898749778040073, 249064399302741100230808842, 4017666084219327756, 4017666086905517326, 3729156432114160913, 3729426914660783379, 3729222402811827478, 3729422531378222359, 3729222405498017050, 3873550931310351643, 3873550913593611548, 3729365359456097565, 3729299386074076446, 3729330175084008735, 3729330172399654176, 268412083401786352042743075, 4017666094958581029, 4341925285578872102, 3729365363214193959, 4161781307462063400, 4594126864711619881, 3729426922713847082, 4017666094956746028, 3729426922712012078, 4594201640092243247, 4161798901258720560, 4594179649859687729, 302259054007147488467064116, 265986852200126517369804087, 307094610216300691375199544, 2515798844555805543016619054394, 2612389071536198972, 2864608258692683069, 3729422534062904638, 2612389071536788800, 25828054087867130352962, 4053694901373113667, 291372523200387456384275782, 212792344925436560028374345, 175314315360912277386990925, 21399682364354142311761, 212792344925436564860212564, 212792344925436564860278103, 212792344925331006912107866, 3477128595951850843, 2864608257618941276, 3152869422780585309, 4053584950208763230, 265993936614585940421547361, 265993936614647513072702820, 305895129814073587372299623, 305895129814099975651366250, 305890700956185632717051246, 247859604923169672389891442, 4053730070444381556, 4053730081182061942, 4053730081181799800, 4017666094958908794, 4017683681239045500, 4053730070442808702, 249064399554942679363556735, 4053521163235104130, 4341751545292395908, 4341751544755524998, 3477060403950785928, 4341751545293313419, 4486097635642185101, 4485866734979126672, 4557924329017709971, 4341982447566984597, 4558190444386719126, 4053521163233531288, 4594219241405683097, 4341982447567050138, 4558128841401701788, 304685909207077066805089693, 290175256984305836833117598, 290175256948268228688745887, 270822703088766561677219232, 270827720603154610675258785, 270827720639192203787244962, 270827720639183407694222755, 270827720639192205934728612, 4594096078384469413, 4558190431501817254, 4558137654943684007, 4341964872829900200, 3477163784083019177, 233348658525275176330892717, 233349839116895893742196145, 233349839963572623687849396, 4594219228520781237, 4594166451962647990, 4594096080531953079, 4053664118804059576, 233349839963717759760504251, 4594096074089502140, 4486080060905756093, 4486115245277844926, 233349839963717759759586753, 3477181376269063618, 233349839963717759222715845, 516799996499399, 552017923085768, 552017923020233, 516824960996810, 4594188445952710091, 305895128174763323009439183, 305895129814099977800422866, 291385362854904694544307669, 2040287198365002840125637105111, 210374345748281324762240474, 2089791186801399260, 3152886992687404510, 29516934457876097209823, 211586517708426776418948579, 52347213284, 16234576090688066622953, 3621087635929503212, 278083342348904531904108013, 301302427096558, 367273124763119, 215351243533310488513692364398598952433, 3621195388069025267, 3621195390216508917, 508019203053046, 3873537719454078455, 4161798899648108024, 4341711962336925178, 4594201647608436219, 4341986866819962364, 3729426922714174974, 4593953124424553983]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2407002710126395619059198504108295116455097630168740121030478634053810533880497983198617528946725560962230684297575023954747781093162372947357133453246753883116275753218693393938714811382142672275911168921263116977539181848907357635791402388251677427375101569929995688344621139436776972553403004759337301401744197745017991498269076348316816424927258631125032390719100086325188682483707117635956290104731883744782585553704171158709502007641454231933077192967798743769057965112756095579210481914300367462484684072961093029078914000173957170440178649785019585005085689117568988193768633268549371781043293363392196965056279380221843660533088584654062971302330202108047939298858260279221874869527529555998053505146568308507758469976520529720965518745726283041084159494455895547315047671455100769854612738790974868466620839733886435903370699519588762378507530858182882661173497648849525870117838579080722044396345092611788627374702376677096859562815436381798016616814612908666144464615840350440573576573888868683187554411544452805199332419936725852994400755118089318158482126166606417041230072594463043913892574849396536173158017296387729587659461205078745700729868351709778112453628560373706356511304707868819101520162982238284441998238699263253666110341322928857550327879736714959565767251648253658104129939522127693789546787552303236569958917915040192718935531333674730033426381291617912269977703621407611134639171490137794281371436937185550474822516146531605832775174113917297334715438242754044760118270990832889768795029496169065106153711224286455675442677291977747244109255883993152443477693853339590376492875976488104889537431860733975346920958742895761061980916799059387020699065195931426216773865496331545500399621115513136859665418517897472727920677491494084807830341426656134265619240713414117679445185260246321383422387864018552682744654862601932100424819438024973351478104130996054863869403786999494938120509612851020390788470634014620161811953139659818585107582319872897423067128810984421698109841300792060417273078246353694684246189703498177602362455337366850983847058642521853040300626009183571318015454093767223898802636764788496762593100072847308558046003972797413667883188528521985042453116964328274369500146639769101352962492074218176108449376566614210613355050083528074629662894737000947076706492430773027884774177490805773743906262893033920112129094084318072291294425986129124181626090679332511157013702397297865285113235689888954252865953601172922354119114848594746831989021005336119180703711987934402099323518445468648291122942701460378420918459752409804387944811507713788325378136942998142080454324266932365286766202460329527878379164300352373045863643813780784449719961756791857902056619569961630822109343231366387139826914709904948665040559639067584207035917548262665114803511577520796819674234248235727743579221464951300024428480776720053959996655974841646863729235479405968158519531516326500288226749253807283953723495579756828394822495070099478362117706771812956450914716041702954987747911163260422795534839867570061050380138237930374964850365166481063393229581024803421727891337611917391471575641679852808093128039291537469881877727611608078060979648392452099610895712629784666984853757908708689286132967551670267722251210093039415857357761376578633791097063928192349909602040527804100250926988221591276843005236642477748553379069716226782963998917496588342351987430223688890628906247814655956024413788077443103510977111215940343117449559082742703164788585877863416850351861350623813008261462415849011837115739672489887438154639965182777377644525412140426850044156462169863619170257446759522537667897150987923215994368993521230378701617545317752678989607552446695503968784180847566622561716342706626486789721245993714981745047379401622812133814454252751574003263659692159323625688737620372319827952884305905160438718982491703610936862350024574490414911327769645402677881140046275760399322720090889517911452930090212770)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3152761642992211457, 3188933394777314819, 4341859297432835589, 4341859302264739335, 512434430744072, 503620620916233, 512433893807626, 4558146445667341835, 503607467578893, 503620621178382, 512433894069775, 4558172848978794000, 4558190441165100561, 4341982442197358099, 4341964876586423828, 4341925292557211157, 291385362854944276962907672, 35567646675640582182428, 4558172842536343069, 4558172850589406750, 4341982442735146528, 534393791256098, 534419292624419, 552020068603428, 4341964874975811109, 4197796880008615463, 4197796880008287785, 3621195390216836651, 4053681707233580588, 4053694916405499437, 4197796877860804143, 301301888587312, 3152887005572961842, 3152886987317777972, 3152887005572306486, 192241932842404528985183802, 268404998987265353118619197, 256318839808277193062749758, 299849320268703838433318463, 464033367594560, 4558190444923196993, 4558128838180476483, 4558194808878143045, 305895129814099977798850120, 4558194812099368522, 4594228037498705483, 4558172847905707596, 4594228039646189133, 2828601423183877711, 3981527325837235793, 212796771693614712681371221, 212796772684512183819146840, 212796772684512189187855963, 291385362854944277499778654, 212796772684406630702880353, 362874539742818, 4485992079304693348, 3333061778603578982, 4485992082525918824, 4558190428280198761, 534419294787178, 552020070766187, 292586909724699240042206830, 4486058072819373679, 4486080063051929200, 36748238313952327276148, 4486115253867779701, 4558190440091752054, 4594219237110716023, 301056769555976501121029754, 301056769555976501121947261, 301056769555976500584158848, 307095495732091419952617089, 3873559697070167683, 268413264137539851863692934, 4053712508591806087, 4486080066810025608, 4594082884244936329, 4594056491670902410, 4594201631502309003, 3369033386522121869, 4522025259873146511, 3369033386522384017, 3369033383300896403, 4522025256651921045, 340885917603478, 446439033869975, 340885918520984, 446439034787481, 4594223604284987035, 4594223609116825245, 4594082879949969054, 308312981489358033705735841, 308312981489358031556679332, 308312981489336041324123815, 308312979813996979942299307, 4594228033203738284, 4594201644924671661, 4053725672397870767, 4053725683135551153, 4053725672396297907, 268404997347889115373737655, 268404998987199379736598202, 268404998987265350434264765, 272041074794129879372699328, 268404998987265353118881475, 308312981489358033704163014, 272041073154819615009838794, 272041074794217842450405069, 272041074794217842451977936, 272041074794217840302921427, 4053589348255274708, 4053589351476500181, 272040778006914435657012953, 207955165403007216254260957, 15939103882355078010594, 2377122958768657448376967075555, 234551976624915120000734949, 2456365631641384044424922273510, 272041074524001864809748201, 302264220284744116085528298, 308309291834298509080172269, 37633447716947449485041, 167502363139288114091390064333207410421, 33945864418817953175288, 2396847779158969285203496408829, 291381378322215349620381439, 307092838355951344836351747, 302264220284744116084545284, 282922587906628354269845254, 2515777082415402885044937168647, 18012909235187563359194287861962507, 16235098453261743986445, 304685908990807507264411407, 2278051486080783539387475891986, 2396930002645363971935738074899, 2387028900330492245767109515029, 233349839909674563694270232, 37635501712460541531929, 37635519722441945356059, 31289191099809179244316, 3621195390216509213, 307101694684818697751041822, 282914322576251677373175583, 282914027428346498020349728, 2297837972314625583574156908322, 3729222405498017572, 31584537112783328843558, 221259401157896769673467689, 26123688377415978260267, 9010546521963980497945483540546256485663282992, 5517603600435074312316069575475414391743791724766588999486, 24849144943450761699035924852000015078263999707605155527919698381357094775, 108727015332, 5517618569501111370787675449229439162308504715706986272726, 278084522940525232133707735, 291372523200387461216114648, 6253303241583244659749624119950668986341374875116725770216, 28051959703516579818329821955069546365388039452024275465672260819345643519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 992194532292279541989493725495839833184648499913395755542195152008317634063443153821337882172920817028649854631173478587656253623671102485831957720601067255098182023084517758418791206903238709171282055821867259453202786558254325108737877373060921178785128103114647720906425417693728952232968529504180546870335642082795468033947086919088941191979555611550055498324374089938020954364153244272073789374475027474627100104657129183449022636046180411638249194026824939349996597535868117188632345545037588171650914017102083587988162509976097623207101961460394339167804199118968247683406596737776136992130339157714854613273658810559132402355439174849438139355620197615794448755090494166545318945101597276476148643693332743786916388397762576861560256616734474168015560286955410589985717685764573624681197590451106393315551217209749310789532362172128465005706481116532595981441311411895999911138159227268518547778530420667552252573168046536898752205063974017897702603288751616266630814793761061656717350555131345893745304988482783463267544596527656090963544971079085450236412694342645965248538265673737037065449209301761266152528701186958034658453436166691990067893316917070598507879415626494579051331756608301736640390220305610029088236829796774218703729560960844503623503334176865146305107794207114936936754897605628628632525404047612279732756785890223913323133474574386080210110001216008666453913932011383266770825791705077850481962584222350996327400470324324818958713409225195829961055330997451416374807448210479904892399173046041900127721047791049744301490775953552190160748885115609348076983927677954651266568342490220579056217959604265709635235107183272151509615472177695442363719582203368279252832928890261979341488888509113325315587856734367987599553338837986758321659867455575751194425950062333895859989552353216746485842219770520858513409421225439439970068163061085229484099048360083727317893184134533200052425369552031628494584100536705089556294329454989798003025902638662255909275718363743906082540643178424874744538990798037456219996633817760483941130152555959716867541337773419661758718502451762099876237791378376708673242636853533193084283498685686386099841960997721595481954382892910509168300934253609025648307627105870431793881838554304181679824976674128439021967622498109788143656450929067428852235390773239675757417076951922613357356699390110576673463068805706095668867866415739513120252770673597332504650566526301501770694903992697484931673967978065767196638036310297854594712505110988280213889700046716256868417700445157727194413257232853578076350109375230860602648991085887603236583030558755588813386431401016774120601732946892826942770963011640369794470662064426887049312662451562536986664542921977700716233862739196547140528741591523104162399225558006436540371515153238732480773485582215078923203218297447570335362524879289212335293128774401514813329560728860289329785378309224398628828127896196738803988469361407406801155727183633495820230859307038424247309893049236559134996430703578352618614687121775076981148820805079426562096482947180875567529322877287921646865228872516408322721754191015560196210776887579751082299913623908128998987803324580860704565133319702760151323879375981468543000237944901726858168191010031471939143609524424698443748207995067492964731443065577827998400781330697308916482258138871685431038644293823392322737803455060167720401951145619635131557634369954760092831564697342)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5909994294625219736211324692737740464432584216607086516244, 25511442940615820989683978919115503456078963783784795742506477447102765098, 153541412127153874111360134750660958256, 16795865605627152950091580467189809, 9456561425934106014595536477228201216129505352, 17201503903854231480567250690644051, 2495977291504579616255553968282, 37488107866465586583715, 3862452716692319692424810207427, 88065822311212802699703118262223626470429325400276, 348885536883040634111075391186708935838877666245589646667579562224, 48414060287306006421894468563840455238360262908023803121932568, 2858070318145868826733559686987849200970806237527084336384596173560148, 61250096586261068941561659781532950146798815939664728064570772764776194230537744080820064193033443782, 1219712916790790731958494120339032811280844, 2406823850372786739740524812791, 191803509146916023828395015290126840244723244319205436603033427791024363051518, 152878583298253049457347857358349801983]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 64131238617649088136411575132423413513562879001087431121557307982484912801490455563348754797374991259485695754489851579297526148268571931074884015402495830324403143138729400601456337079908624287501264251297100044468506451972770332626265013670338339285630322021134078712837659865739051440619507820225047496938770693326257489282750631370109677080340912702946289090844259265599121511982177619294078257573875685294359587475432398906427680872347366611435382272000307579641744920653738064987081958503641786034651928037243688846254299696958813078778845404390779151089808007625313553593076401076877466201303749704660970475732078131445045368682206885563562470001039469193924690549408067126004643114183737726547643678627089614850356234129935847206828325927866841909796231793330507158699208030348362267644044811534783299316335911082228933997993820543957751990733780431023831464057583067510823726792548923366550254041447662069368949081725769272674766755077389076918587269849926164476736482423975683556086731248583937377094234546990110973575530507001809338261180781940491011172061397828384429682348709842016836706557630857709349575402988457413868929094803009129100061191682497564174081043698576740581201116272208066695192296623873308636461241077344760903954255096616490756500891547347104235641389418075883884875732807729673702944203701393828138282778807531284750341844384084764990719048570802710720997051798558723180986397905117360139373837222103248966899836919294703140635248811432227627134442006748930166342340479242861409675270721841890856068947682051974945913869447471154870584590694219449807062477380128688022992511946218820044929396484010376502917554535745641791680975782385575572696524125198787300348746892937287988868601589257244589746197501159962881177862649346673818935670953774440499633447577092251425968415652383461631875343592365848317304813873201388812951838403721121796379572065175137904638861645490552055221126305894819740173891925545289326335292329385334906721157661617585468405314355614088691818681835437399742134493981019491937459086086128211611769460050768803846603544520799634772256080853470612013081740489651168619210803347368655518053516848780804592039254455253786138842917735234301528278817981417944161916745606890097573326622792792428160117819069601405520865173972310212182259246508376587013722582542661676067912814223515986234957788374083060394664738483054723216181294519435574819865765187475167921618778935628295053989860518958848644403088007842139494231193017414590082389673403203155605657403169690707114802888737953783588521875489569675490682873890890148303611495700018074473190809579414948901150153823124112182580584169125879054805028170033807236581463112087325760357460776539567317154947183605480739661797852947809485662466140804283127560292051741323513757145380233298014013158529603196149503443605356489978622541922648926842352841360737052922886294124352583103611650075451336348942932)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [291384920655607424170367499, 108191455782, 308306635449069114808048343, 42588566514043045442306394681153434529465529881799347799497533, 304685909044956281681091390, 293801739547441713743797055, 305888488661930279059233600, 265994231816534315302820673, 15578693224255667444970769662483342, 2525666088683028105450736819096, 94766930851, 396609187248783499428648521909832234658542378887728251389969079227, 3356862248610636986498157153513619803254235856927629272502553838787560, 23413514278765070359211938972812436422154481476776423473957253551176981485, 1838043843883775649893412767820541702650858912753338156402163757286035544036776959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 288832122549187615392966451353279585140937715081703571578549239081322198325631876689919013298211853542254059127988109308537444542263883033518735796547665693261746334804544004842682350319694496167237042293545041724195940009873551487008678476413178990859318233525284056582100928854322231707850983915590780067737504008619994652542766704926160630683874168052044335471983848652233037194813626204961319493904074081318833486724348943082819414594534736016652503911247194415150187642663749284222659674037291918401316583307813953716196243885715572031214697444387689347635328645881585224231286084299558946401511671952431136831693110184079525075466347190070417625004743508525592807845372662574212726079563488759488790083173537852891158411003802934060793943198274419641434573027732168870174048841259933144364249691191957918833785611085292055497631656000287744763906530455012641462493765419706116532369129237644996171932708696915529424759120632408849740077860873028178752021200691387653793798502812870579470583146889921488425551151460559769568023408318460156560733044351185232629983075715436955877379326657817390858015183091948266557310840552547263038059106046977190627711998390805314201691501525035252719803837046077257910436105946291159355166569301901215059868031298412351395366604350372030780258349972501958165721546602613541890127921092239717740908006122717354948274649122171720273092896321758435236465494608866678841141125843696312919056149810562795290713613693534106592771905697032838576665541298881197131680299991989238732368623481839860147424067699224458321058307092646321181267554866612038536896726173853928845473691447176407645608961373064075089038991998087324396933022082261746955854285846860294522890331513938308207662651734791503822246017594886112906711832662202870992576070427064232198435510542744849368855619560788377713822822159233600903491595736317480102926541298351113421163927080919152083602692315571929589879294527007228963933140693525686204979390045328702962576339635943450925738369725325343034905784866005333576752861365820241509214172245268117799988833141140694883940217895931161003297042024023404631381628263566962229773488985585093763371315661586161871008271802078875969424987363607455058973966575184925036974073515434292506834445744552983279271268728558687033900922755196225812220946469836112782883371086630181171522536314765641691878017537859559100228392868497748792997139177695255381661655236751989106155913611137340537688009978689006185388182167558766255709773662498277383554587561602645462745832848382492091858211811806409948163171583933973696363618161790389918997270440809213355431683511542173597111638180407323332818349694844935930126490352078808849824146691971852281826758296471682994565979779170703598582638151148467376763172580471236696272821974116323971829580158094446920391964379110781135023867071048818626736938090011585832098994929848279337468307300848250873724185007775914)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4040774121415593948070368320522, 2525690273841113098646178962460, 42588934372843269300948913510762957703035270035504322954304602, 3852607235444216146285701438652, 51025481704846237518652883163316233391011525251993760027811070, 305895128679166481274936575, 304684728507325957470035200, 11374752225292542867268155933970971023816957196, 107653274893, 291385362296497923705838863, 2476146073245335098223216762130, 2515784336561048689147613879573, 292593993850884312383429912, 2050271727483377782152445828378, 19716700966534291037604322047499549, 291385363161189052160974110, 391706724409723447711014176, 87251328289, 66467972062519014142640450392861908262, 2951383252982387743305861766441, 280500454911175230067219754, 9087509970536210232593884373228848, 106579533105, 116243078450, 66467972062519014143234943136397958452, 2218620686590602464784986610998, 66467972003094260314268918479545867578, 234553157216535835264359740, 10223106990996285590662643655875909, 442485446314837322753318215, 391709233166917472210033992, 3605037363097909938616860548425, 26368241776956874778197314620529996, 18174940671804952378133142804602194, 2674044790368285033117981547860, 108727410005, 272038860914713019663555926, 291385362836929878990298455, 280500455703808764484427096, 2386991406214628213096058101082, 104433425755, 292593994463545386056621405, 160190797133117612632123408649265028446, 675194661583086348045031297664263978818912, 301056769537962102612467041, 34535655966783263022434, 2466219569909628286595089210725, 1812555797094664642399656451438, 653419913575615557934994979556757581766014, 147561670800072285982006496175453609345, 1274170061471265278565846478835713461329303, 2377127798014863833503931243928, 3218853257524690701366493060508, 21905774886426264671610257950317986, 21905804651390345269021854721580451, 2674048419359713489010045722020, 3278875628845800870, 304685909261093870832852391, 1127148795580787070423106520119496006868405, 105503956406, 90471570871, 34535655966774136217016, 148890086924983041907068074948745928121, 272038860914607461176352186, 106580516283, 98527452604, 2515794008852941274910431387069, 95305244094, 209165567466592677336096191, 2515798844556219733427130211776, 133738729813989572094723195314488028231233933680070, 19067644055806684899291334493806023, 308308848788159582552694216, 29694725357745290829764745727778249, 3624844404021623921592429387211, 104431853004, 168829318772205129900179318117524544974, 1361277029841926040398204488271463630577105, 3634744289293351897402610490835, 4011017612140681148184454634970, 25401419462449892659917985492638143547135192155737903204875011422104755694, 399904615810930374684379686047246116040416267598289576857719741948, 20608978432654616629036552838127102, 15659842673328234337595861605228031]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4174297180372006253562181101678984618598019459080201495204980894920694385998955124373318095511281498629377503788097122164637901872810309456298566393825429199934847450507411904024290465871698767415255424409549188716559293152791023272670172087487174064163173748163922606227414785071972387091045072459716270880953544621994581326193724230313712486170955328827382009317386061640942414645643648945419221888935362537630707116079660272158180321833689688466311374868426341163221613425716261819090218219788070752458377349385378700616344401670822647845605186484382617131537193490592568063649550962193804757008013105106801943879579173312230334817164316105798725486744022959078895896775123362585417664970956378759714304639629778488004549012051144326813215156423371686914631656287978413671327702410185826808920014320455285493442821448123693402660100925491237177785089005819774233873688202160521792709469935776307404443355352338815047343426842709052011949444700109814402413754085531932465127203562744053607094331702823307336260206618960951294032582040725042188860466751349442151488885661302122847194388373192422698280769540564095233976848346943825266722700867605820010883663473856052368105177420396823194987607532851867242355241111056021530539522244818801997651305923607916756863914173841211895257339693498293362353652036660444052622508853065833361378504153438904789073804816670624736155511764474992499916280874221591216931244372389225698864948887085066357482628773676806283557034893432722220668942963880218903452130988324043628311505043145434999788404776234438714347910857954660540595829596911521847298887928509553132110463897610608725922226166645204327374719048475389898503947514622184920018413724374500640889146268627855052931939258132649470682888641489244089261202569830809904732731241084131381787449735945433310188976235475410092973645167884372430781036619198363130739011360007139192977070362502274224466496802911663417639174954491934817951506209615065258088990120310420528735594296159307957751337673998954417977513233389986462346236132666097337273183445233854610983955822860012907399850384288702653430971396539938117379603139311222106309491785073387025304854650720710703514140104170451385382138049456606593827586780415480460967944400834580689851501641932984970467515774601173802796294940431692632594269570527605426144651384793835862451582812339422040466823682624756137009058399809848473257682364609436324288675882221454915332495849398653862499307936765074038125155775047733805954728152298272266447126943856654935929994489656822618654360096637294055561515579413755720666567943706742703813150470579903522698415100781798206863452963694602965760598899859522435402670875168473026017146989462434393203149927397973667911641043126392694455265786542510202278071787162307266252809347843714156169124321507870598378084129136352454369998623260058871443571917797787848807693524365164153157342089354862143559481679819300435637096432055828606048040185852123166497505586159441590078960767022152659467519397293283869732745482275666919827751866376205284725185084490085518442466415306159499330999803150745402698816999466650409816440368995678556634797768863648)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [104433688192, 37043368180529149583000, 26123508178437047525020, 3218735986997821599466901348047, 9655556106859548166360641834426143, 77468820381499169343313945210960703341302590644186, 2515784335083471707809371660252, 2129507144880022729128719982557, 1228168307529571390227336306659, 3931835397958480483879245389796, 1383067061455784749252873174969024795025381, 105507102694, 360275538129065881878470631, 30343762465061996547211493816082409, 2753282622960760557260748857322, 360276275998826623721086955, 3624844404021623928195136298989, 26861594243934614659055, 107651440625, 155538337581941562324932310539868512244, 27451241410577954185206, 3704072566683606282978427871223, 2505859052039733415084297691129, 305895129543883998009139194, 305890702001047134546075643, 2654333257536267992413933543423]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 162830960055040267728076871131581295910103343856718522032316256354394680875627876864290564762440537628429562679680198276068324217395297906627664535650280327130995256127341719576536641205735543924413224712837690291990941495459753049748774936194482075292345771717481872806933367907890103422627895638368006826039598453099685095449775033160436461867953855392966530065940759109302016650864293554572606370902697788308100988763570895542477172694013990846579803397130167947834582761659423642684816512456517601379220931610794157982030840568105247076657594487997136049304592458485205456765397852428931869983388423212951179133972146533217209732286647954390329407768569644945807437095597916976231601127745583244921447109178922974533341796298879828172450607901238352427611267051270198885467578298349417871137498036776337815819724807631936149505399664523674731129082152347631941325711761692963642983763563430688833353629885760169179313713287839385710175085285981326174143079452404775286768459536767859274230151736803297784746743568639267041120790826166420224929203266874654590701738157143615460417554347745768571128089710388244633917933942052791279927799208033243466152046602420694100023184633211004692734293863088463642865160179251156212401248512943164630669379238178637829486947063268200516249943826424118670799202799448690130031627811060939902164949185570955317936264752747932718439738570520239052091646503503977136820367875982348204206234931320201223076699905413345906513420639073197129408716890066982210803741695196613079142158800505580278410868896640509885692184238824695294878683129278973315865580723028399762394724174664776013923217187475241395233617107859267440001753667360278465115063057512598447764650060853813714379424705867741566288635983116400672476781949207556610992776995698689534634306405918063157948631024782971021422269194770076660476947732162083610380924244626629756393795444888994065238312712943280851540133320129121762572097254466371807945246330728070948390547345819955760309306867788785531188041197479416770398558062547792033967488212359428028097335834609891606644597718990250002548024759055040430412978808150639496927473065522565025739424493658317379611613183147021305300685617094348267751395062283897078551233987585407657378008458770950336093282621621882071983324603659970059582213454457131570513855796154891290059128524143504117634208088914689672886699096907496858585682901711055599722883500527792743718130715714230889289351610216881641310609305353914774543404284370268380132336393128005478258024563358564747170327419702531551907440341671120019338606707524056889998746152802179575863801271301790535205684792287218431140475827015266405082015034488290996557004574275203442745824503336274036377012401654720158117067229281344519364178909852911060773108875538366859533236450912600248589887081282675390939246038011083515315947109383336628998804)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1459271702129377758645576244805215011119106, 21743178889907103536528059204247555, 301052194763446221152231428, 291380788062413996994109445, 34535655966778699620359, 275666375883003297808326666, 2297839181092871245626539843596, 3855323192378204173, 3188786041964666894, 33945864629959084154895, 35716247600687834800144, 33945720501559152025617, 33945288098829180280851, 33650104160454225043476, 42588566514043045442290061127541229483219287900642622925348885, 34535439756613190492182, 34535403727816171528215, 31584537260124329418776, 33945864616730046177305, 33945864629941367414810, 27451890065289508102172, 35716175543093796872221, 35716247605095008116766, 27452034198071917748255, 35716247605085881311264, 43979037597513015599137, 360268454363168795296866338, 360275537912893099764686883, 360275538129070279924981796, 391709233311052451495190566, 391706724463775440139624487, 391706724463775439332188200, 391706724319651455163310121, 391706724463766643239165994, 290176142427711271539810348, 290172305396932324815773741, 440065528586136245032624174, 278082455715987986386985007, 442484413279082224714883120, 308303092899627419288707121, 292577168042243332768407602, 440068037487537834303037491, 442485889162795889671479348, 3704072566535888221803919384629, 18986613474358100869604169046499382, 10794823933184715052628239145769677894766436407, 688503931042289333858054372986064313323575161859252283, 3852549196378036650225617215555, 105505792068, 105507364933, 3892163277635168819022389190726, 106581172295, 3931777358892300987819161165896, 3971449479215612652676017365065, 109800562764, 1459290315703071843453439701262126884724816, 248576102123701069501577730465754390612, 30343663423814224618709752767815769, 3931847489282982213199557435482, 327634540783298112047620187, 70455412344012014124125255304095146076, 30181503189442594663347047697621085, 3624840776063537419393575624798, 3218781935330101445537349836896, 27450700873069553459298, 33945288098829180444771, 10438012004690826202527093937431946772553015403, 155538499326165205099305630210630230125, 18823789585632971691195432419598448, 159526183590784667462922350841043755127, 2674044785940706134471613816953, 2674044790368104856147001024635, 256319577678009333107531901, 675194661583086348047244942981906143977598, 256319577678009333107531904, 249064399014449144450195585, 37338534119910838018181, 2040371835126604675848029610119, 3713976087883423187488171106441, 278083341051683114288357516, 84045533066351339463972503070961102035232754376853, 303473145005174738662170774, 216009042562347957565021363212582789276, 299847992139132921294758046, 3605031317288022013791733915807, 2297835554463022383109604253861, 23465393441438588969127, 30181414054132545845193612034220200, 97989599401, 2753286254460964206177826611370, 140251776684857723284070573, 1383068394416041085438819924709378742362290, 30403837515641324249268, 249064399014449136934002870, 386160525462366272569592215415205693884907767976075475, 16234251787534430838996, 3882332305563242260259498827998, 2377127798015440254655560884452, 9655585806538535469585673352880361, 20690533967187160681531870491418859, 2040366991159184872309451661553, 2664196880789602537204108632307, 77769087611803878600830138002102984948, 100675526911, 20367187177564253004034, 79763173043892338169964794945569366300, 87250346280, 14207337527842396991005339268637188744044795302142399794557740268182794136257900650813, 5531238230478641786972352251264222506088341823, 8843883324860205382291290172039491, 26122985765296036716871, 32912360258573954294093, 3605022854807284711387510972750, 21905626349337586080967449326592335, 30403891393886753726802, 2456348699594684165118353809747, 6130724554421468011856176130570972889410808923300422918484, 3149552791923397009796859109717, 100672184662, 1731516209239842539751600186413650231107930, 25843239055264708541914126933993345414248852020231034325020517755997331815, 31288920875002426433896, 3218796444506278432913567195497, 3605037363097909938618470113644, 4050729621111352412031909241198, 3713914420858760848262299853168, 2317701840131405894507065582048, 24177870315747216370738575006048749, 23413500811951755088181422476224004487770598540897143309941676531073327615]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 24437178636989544555667220616931048256832332566175520239637844118379672973381109797328941910106714625920472218073377685126426587845074953594329466772331719678544152869956765047128786034293875472064078334153887825780729679114209993217197790596185142882611636496856970803113272104513046601004857288438397730627146192098577334689668023190974141456172409512792030591985858745999982294799356027284010967182251068510440109288047345622770966673293547951135320516085454350085589120832834217380410749793984788801030150013054131275866165076554738776260113713388841534628709995221913075509763058125492231310326042492084373010840845691100216776825480247944364371876663279555865585057082657237723214374374485417280987686781592974037124683878469148683102289495402958807339106560436883834288947590113387198514129997910449059084179681807904221053576727738698590432028779257783693605919076710069677464336971665736561892050066211711253167897820485968063261846699102675781491926546253670305023167564946263791942119858278974105209251031165348700097176251877625165433346708194889688091112283462845718112534396843853316482144415164871973684653149015106872822552639705092713007824782257026582408435896126419188750675937465448920720576772116628492910179217857647679662445953976589764299182454996600677969326291454584249052946165427997188308097651829201880490917819716662319297273175095535457090209732867866518534612145094110373125368876635588167288990115769449959327972850875134596974314019433147022142062055123169109191209986508030052994751998536721581267578170531266863938242304736197461185922155206276421888676807911041727890477029972390763733500404272542685956219916328405886943321259599186477830419417265605592784788756596167572913421549563977453054247534020989520555565005707697403933410685876309821159036046166486276763026710880949135258435277455925275584048163572697877566354295382777513288101814014014484612814774254697596356210409125628065971956821626247457126194279954728433999387345779419043654038694223370397541159743518222458590863874123055692547066696592765820813506009674059171263520741257008579745986592575646510635731723056019941648540416154526582483266897994670195270589022464392044008103713577194554883375180119595066489291158323778588169969878116829256404970151519328258842738566945329685718962261136429489315915255986402904851545845016264781028369785064650047746001158392203091317101419794586744185603436052907535975914272786245031846604451585545269331591790133811692201480762221128681730561009385430791268221978328526242052761469156710903769284239574580563880436311917109214616042160730369377754197457757189657959411420386902124526748737554081828243372872174629198492317069255441611903380365347638415541185988769023265120726810848539947782888732531002170731275045806620152269235510897098035333939408512793783323344925525747124084821559466618932603655446235760542832747869617918154659138092806129560872157630378983690162014366690971102797759450797687577484691748772922161396719274696869885121764074688996177606670121368427941822425037586865133390479947878361902758918154452426473363982941947491192475315507975738244988660095189439067319837169819351373067090232077347201281362496152144632355043758770456345102990799775170601002684088710947551787022541935788149764234603216724877513557112924633906559512580395855432891873075919566099181889748508249548021432960)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [160181629077898575430840352681901105711, 10466902015862365026056536476754584, 72754832180, 5198841537701727208582762669814352889450422439370748765098, 70455250084735184910761859328038282156, 17120560321751810646960, 14693123327426625668329953952547701141334551279455260754216356474389901836778247463935]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13704903352332896400752110433488857927704872751581303121211845419826470820401162221959392788402450040164046571487378517343090495139428171392324722852900179478059021142994016066569783895059812027443726238832884595203195860808519534396468116116980759919609245106449015643760211543497805988259559417387860540260288755730525171348204363468840185150825032524397859033417383583249683299358319021810300240647229189852974891694980618323487013347587667864429535947992516856514639770868772580299231589610107886214893828657387828745877871684458008486066558197269177026781085565128662074126291083664804684580388517522132921879649328940828226933888931583974435780856344809684164364454326066199639546628952969823198385094818061202766986852180856481092700223020037514668042175213481733531078301724398126598108242715592279881515010448644377929580253710170965032712106766980254553111752880145371065198956366056526558727044167479311144855710376527255536586414159235539605520840087664070096097191272836626303193373350291736411100725892276207856301968513037783037571131880654530734831285021494997203115467763484005242855034870112275332288068112447881548081340000930042318944879374219755207328304759860803801354647721228191681837175250181242862193144176280700708454430361278856515008302140405667906719532563354860376344855875145446400921609490169481884376792918084439368094970020487315320793531197672756685334421239999436112195578815040755638058558716685057251469769993999314724886872405597003065902227087174569765355542865761457079298644663749682242519603337312763364583738854547292258929588919331591811530014301062409667984807441058545537053454095632286814069687871391912446607625998600252216057775330886472581987400024949868596178167671732077829335494324567709995499942133932925306592231931629787201885856228234793066953645170951302321269481124034759274631859119107138622293579398249279758970436545618840570528950200472073490443132678623097798881855353490546799875310684819454246692241145500124642113652018686244060496204472385666239814122416341884306993912607749538982726133666725994706399044161146253565704590776032448628851051332636214191760076769549259806308343081331946542833098128209617374304902574843096055190485858528497457712756659604148231781647128443150801145311963604481672583056547861365682304967813447191114096868679196491028387683195192478262077220075604358155459258495050075132359235257868854694147456696175850969816258672185017844083501504791302824979446410473630336758985145649157779559724052542693825537694598234224687440331238424431359896272446468376953889477919212968210999703047463083011804281578082052508974846412247516866094166958592991219543047132093190570091945785268909750737899090164134254805624191597345396179477136007678305224499817193817067429206747947845829808)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1158843665329896339607646545070, 21548175132638910555312, 31288920875002426434741, 77468775774564254411332646724110164325671287301379, 3931780985669759838304828859654, 1842243393761098788265232704775, 3684410597743653797225276515592, 3634686258344748712247888651529, 2654217195196700223848793122059, 308309292104514486720832780, 307101103902459033411790095, 30343762466272103174668005322466576, 20609156698448013754808762699818257, 28484096845770111624467, 305895129904171968198780180, 29613397596934684528988626036827418, 10466802931087507648782420822828316, 3704072567569050066696677303582, 290176733174191688819025183, 30403369086295367689508, 270827720639183377629357350, 1459298291557883949641107398667874947179818, 73780997946521109563252825722102129964, 8844180452230593774499382180324653, 249062037939294082966168880, 36602538036926642267441, 3350920026596517170, 3704072566535491898433467000117, 308312981543401227085129014, 37633682029488774292792, 308308849220527139160302905, 325215804384970834723349818, 3852607236182085909234083800380, 2040335554512758104694913443134, 2951380835868942558166813943104, 16234269826126759535938, 249064398744230960536954179, 9006142607736556600950038554879302, 2040335549789526728368686802248, 209168371533883047940629833, 9006469439620306778768829961086283, 609858453048824120306032950860796936725837, 360276276052869819249632593, 360276276917560947704767829, 360276276917600537639626073, 2674048419359407176060294604122, 25827441439977933088092, 307102580074502018217420125, 2386991408870995388507252499807, 20122527442527377129736926604436832, 688503931042289323884869042403686194502095471037031777, 640612711963224206467608784150836641675420953213314402, 2951380842214622550309225178467, 360275537912893099764852068, 8843903137945463046453233015006568, 360275538219137874426045801, 2674084687134301892696351417706, 634604477929248363672318014761365552714355857563231595, 1197930193171867273683174385377368403780974, 154207811294008939155955881637486994801, 30343673333380053605705413025572212, 165506249258151714725691753226883343742, 3356862247405457913357402464682146760758848280058865485028741700036072, 17363782978043368631325110573770218, 718435483236781502412022736698097288772799228524537327, 2885063177315333173617491558393874885250174217379346345190544940377591, 381802056811640445595483228559690269668467828346321559619835536892, 118393586835960389251072412376086027548369017251327]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2083856667606688994704906844673083777318332797216354770800565937052300360978272235156497468921316877896831550808766423293323993488992738268498503230498481949655237227228318646790392682901702380014472977130176063941145398011279924684195096765388098058657151482941780643328514345459284421564672186846025808827282943540538148600871099539367508064296666920182715518744839101687887288963636359837078079317477800541590668005209486076722232531492091954402089783719954236445364407774281494421554149615439920530162678161276590446103378195350158690159875965849058230032381217688287303173201586449839206864468848033529510307262405953684888416324400865008296749518858472635354900572895661730041369891476492230423640890278283447006782373454888238194062553300472677772679828394610319362545290870095426226072304856097905687137084031550367424546335071477723020192820216105145583620584465665938405596560389628040964750390658452447679515346771135356484920959719278359997383417370862853211954742431416441251594599275179835376685959116409939759765370082417053709775847240385699928318817029716071563054020625593652851404936446992919253932255287361371731848571374421168582559863959203717550713666681781727600164567198055289089289181870825538737878300648927297491437429830404637357960100958329279877455574738483827489874827251414273230814440635953628977737355648016858422191685836274834711399885024529342425027253069770419227223690405029041321492129101183354275986945163409543351954472788856954696908430928425749195644418040606353024875039519241040937057806325459437571346095108123523825268864575458511965083107616465946406907988384016397545566987388868234904544573496366511081077253245320595172479952851116988771118541435820962878356762430770807505407684054228409063631159466067286810856932180895643732741741714416593221432474639778400190359736394932691063805713253234476656477688581029710584980672287746137856503924072830149536275554196239928485047057185964496700680735836541616361682834142933160228123006293880799699943913373781346873412167688491552487590195549961193445912669418718916600590119872650850464160794849385608345261725446685619190032591150216859196117804388776771437341485616102878387948928976079121239372429880580734779108810767188161643087417509397312262185963535787848135196373152299909859579687938669096460510790826219699035726498853698289123498292553413080750100234412268426635430540829740403445287415306948791329073382899038780742206228197378452230330407272615421857184372065450499906910763599570557399724632144430969538574947038121451782870079537114055947641839803939056547799811217936797211693042995980565072477049090657612779272918002338786671169268273717637693334326604906484261131714405347398632472089197296023655434068410771197641883157208032885739191072439459603748558269964539134840012991973789208685344258698514741974103384322220572840681240272010479962879736591868433035628828903869704109095301088102780517727048923353004644138145711461216512391232111193349207364838455553512246292819171494056030252326746427164774527693337341088629072380980521178933038845633)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [9493247270112227468432952761099851, 1263269058458537306579794138549253353121360, 3684254645279851787739065132918, 30254624028460604368780, 31732056991385512552334, 6106096857191828344178083501882578161607117490979028248511, 33206121110046073366465, 18255743436011302311845741573416898, 37193104131460091750339, 391709233166917472210036676, 11329943828591640105466245589228630030717364174, 20447125209839437289938257734084591, 3033342887398644846910862674607876544194530898642350712436799213840369, 1383072381694439683734136439793543272212469, 760353545034997468704990598069644316171711861847271421, 11330128929570037207444381350197141695004846079]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1860405253325611103775404483621040202407699701155442773986325212942741028776944480693868290093313506795361367291928735557660367414354075383702195610658268338187481370692102247091463849621622384401474244868495469135279617218977781993096284302672699482845744918879998978485433114348043660210165328114099433087936977192910335077576873365720090851588841396141937251136206536703124547763468300444446910582100477711471356229064985254575158195014483642100173927168080356715604129813546005868301223320994581368082432516186664448178134815386121999720768359847126241785741881768855285411287654651842817226100938085713216475635734535683810940667403845892157914147192779897212227523752782611447859865421046987168795777887243275100837531723666918971914885908737022821238178003150339464206633028844303147783831506588205858722191152246155624113129746160978007792587907590394960085996151275573877962018214633119172337230346721350593246997071404166065138185967837690578318451545634122390028083682928028247140825962407571895040617890289183366211186413655849915232806522501179891654673231489888155625902070919405195064356717157973891284245237279899300118353767632570520181981347678772133088490086044227387650382038364966852455798561393105480757761391357123646267541440086512874298352774099586651100865045294087531296849759017079179284521831932611489661857996993484425947354495447517431773083622255176378665321720395877881710680395112594337092164537740415127660092590940567695149052542712995985461103254523270533220140132274295154847138623311814914887473876538792933797741938863224409119025787361611894626693001360231018973224812812132997969997598643917134829085722076548859487930994085188192322952638600439610531426823185292329449104255607920266525522950155518797347418397354192220102046317100000115823280824628313356022504287177169560631425914486513990793647883022539101135017307641953386459369982212525940992789178557637157243980312954008018251366184305016393322156964534973296187298346582455578425232674330746418667620235719836006213726851534885019710419003986843416386557485004748652606937238026503117408076238229041431533815847093264750264759970625109279241399143560834144221155714623692563662553432392919165837314777218862626699358321307123374984000154498940099479583139410952951296390369847982589278136166785480001971191923948114841112222953778734267669030345192752231254492636125422016042199998021280578304508658410926461130131966205927042127663595705414994206191830550584228184532777038155896773951179442990549072120529127987588882396036809529812671174371949352186304780143069796087463661008473275542338528376774698515478295704117803353672493459820840625139320888947039642508586107024825786990688035747750399504309858018892610803818007743325157824823171467375327274106390985335446642510668823544675649614961619416964495751894803855313399121458559879557458917093051134364917076287912316691393978758215776616544)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [19635670337933909090837194722650165, 17119695503072489515283, 210378477818914247915415828, 1099422539754488966100686383383, 470289707238377656168065314, 2654241377402945795910483224895, 673537420848982120299892133924655234582608993680009634, 37488107917043121465764, 233349839945703361250109861, 85744049908608323780847158708616178089, 268409131148009853921241514, 634604477260176992433486844273578429877686651641571756, 26287092325456124880535464565975472, 65086508411040700619516547221790364491449267129938655188527602, 12416793646376986158389764178221766627346343552759505878953243913858028563821727099543764337076735]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 30484867591560901296353234351609988944437381607565935554789619229248405553056382323133547368106607688529558373294951474454486577753698817021486605067142881706083899931104388507175690141548418455924523005565609632547086181496120040120228622010643475238532369495606904888838049037739611063157433142617837454185388689545966627211716006172129887965893196362035502135844354452368318317112817096025017974090888365088327755165235624351496161402053980385584327487766789056919044718637851446326497572431339493041974410216769822710191871154655555986817362266655620557525742521214844562163441821799025761144188685479618946871102164683772742055986235675836379368320107655439334482445244664254712707612941806591258493352556407930329197800394788749646291562504229780631000430318656450530953051289246112836323105396032194643238130891471830935032074986167685856460927209398237977799110258525648318535246568981105600963809932027339220656802440141146743703265101487525378370130539117980222306481461196312914186598086878919702999071920096043559083999929430047409968862078267225653332103005658918929568356598369208391178126371900571440900617406716265382898948837197646699911624883114550630806707056714109045237040261763272236128039747526303975972851167578706749959497132795082678706859400655775358250681669095234900522882096845617278989854481612695294713506246154193785176944643864380482547210199757412663480286200688220951136210480035126667400470120449675979173469794082382237551207674545023362776424815695867842421924586632234177192474547287220516579925515641959141180002372100586575674722109706156955228078945437499146710641939912008620109635125547262445589084489925525574851993626904432465670877803394002684499618565110316280677783237403354782850511994682309283941950592874643920082811616802303936100438604464049346605034898207768901834284373007343959973205491098748209612955255657073176469409970733381415836398912042177930226532190687043766350284551165903910770482130752773155910330179302790837671247010132026032416138922283142461168200569398031175817069254255982961219745961146601388375056021095996653695026090799434538121863062872909383369984519650051837115147026491187519773596279072417094479874248486425489096042788121810129819828627310460145272451651804891019363328527886948180243998635515144702973184950281050179438364310032800014658715957665531658780798241971027826410263962744044440867434422301025553933526747812054979495226748626763123219390470049064820284133997110489114818276092656578799396537042836045953369217126097638358478977592223196440350072584380349286684072460513683730007619082527944643213780481387043463613718545838931760750599703244462279420114461800178662239956105296617349996856369711364980820615562858034128055961223566065610883317800159738468503600808758646177099036479245307468099221822725645432289541830346210552387493085629276789489731130069)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [673537420849074677103045592079400419022264122592373267, 360287492483916774123055636, 272038565712720662167464469, 249059971903957827496389143, 673537420848933113657529537753795080572007047796009496, 299849319980403076357302809, 159525372452946321104907243815557278237, 308308848788181572785252896, 673537423212991779772386790190094453879022800265980450, 673537420848933099035372547012403625176563072671067030, 168830779581077659378291702577694714779, 166172972904023737047315053466485697453, 10466802967356610402755009189424094, 673537420848933099034561240715064213719772105420483568, 272038860860630239566867441, 5517618551594459947291125683937806042186988345926850358270, 31155058857672462869161808176884735]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 30929601475612771625720211138699756711897655231492501953480229482778569438818195882407692217530254760828702238533595085096845770843044285172846008441704945878237558466890995176191579007971698154913685699517693943194566994462204263908288980426233784976174481783117447778329978345613227201101235013242278821441002259663493392415498393499571106322524506358591584415806059803685479152580277520837423535757690585329008786335896795602253253669348555416212838418015615931946257456431044163259668175083424789740356488805526613070597718231832184472161509426434165830230184777833926091520343454118468626546318452060192203939424569333498227102840095297619693418733485166794991378646619218915419192968732876657788197358320868660682120341045006103062643515613618707870311374665176753097703556737581538050641585278833471098019763069003309381510346083883378190949372776353895922222975626986481339718409096878924826363213084168735783368370578396310663767037004799563193970408158889916444663434900331997573625636808913087499288600269623284239349223091840406590354789426277446142318989870805965117293146659224191896115848872235691920302324779024914881811812430321199106987942814415091904838168880350958465722925812593166840080501515155721949217583534184235167662492305752698136194560534092940487433156481944240901037495986848514287252517480911145179382524384690705710407084892426868625658444500602335710830348288828591611671247945264000247747334769229750616057478110414011938388183457304983026180561664870746496393106768272736364166265553565285081405059284193567600682564435570204215044338829080701670836013900467867955124563127257811471298369551300538862313562251009956931424083393577528799994945635438378989193627588162196130256912214474535338426902720981086507665871983974725751698572489617110076456745253049904255548571954680242012991721799885547714393979439329464407246463219393044017343068579423628562272022097662333621590563656391703320728711275730239765640073863809153094381993636375458742920608681536223499683943259446491887328725591553533874040555483838906494317019325435571627187153672299866807846559879043256352110569084383216484749832453652405199532134247615570373514940405426229723731134734783154703628554481546626971996959027777135361134205230248390562524931219377367933882662025218668956298686745588862956419770608853454254713470424426650019846405967627587315777643236186768361235475757306280525013134799410497836474222025615789797917800732951981388646304557973750584677544694330593727128915254494989957377787148306491500379922966137383826545444816087555712819703061413328091401727673811976760669017296338383404699449976088150121701209882457687336167552494997158830399793323935186870597291058976229609117663900345445596628760046450100438514774872918549587220166004313873299949355275464124647243672900256236777429340006652958451175762277526872903132709543847644860868646768309077280773346667172681571428437755829600)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [174105094051138692952042500, 249068384339892977583729734, 82218923443473278690742338954475612026339368283394, 291380788062413997530983683, 20609305258507907528644701544688902, 10259431783966164872354832054071775835709713681, 3624832313582800064208767003924, 77468507904263078741458220659449013389680397692181, 23412772806173371642630425267658874671196653389240537437318070929205636382, 30181503189442889865295428753206560, 210371984060698304326872353, 452175890055771206817885474, 452157295719664532207676708, 3350933222883732778, 2951475138871292370151339797805, 17444724361314515244448496246041905, 2951460631909877626118278196538, 155533956046569465811641776205675801917, 1377629191996698175912804582995934023658815, 250263879398455118403906880, 123632484147768961710797145768842407234, 1505500730385597359629683141956, 26287993595371863833196108997340489, 26287993586909383095893700479724878, 256314707377250719224180119, 42587585597158619353362640239313035148681549009564561505168792, 42587585558244311293177705619369679305426745166857341608832433, 381799645472655111198872608386679511547610187838081022773845994959, 2377115704920213329417087757779, 20609305273006161647842564264963541, 2495977294456058606493878463966, 93181970000896846801259834546398081192256770649598, 37193104089670059961855]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 873950301076787131829146704230873706938451959543917245072428008871310802769148386818705357277061006961479188782117444959796205947432761142852060127904133621682379940919224833188628859362192899940465960136984818578827008124760667746400729613385069659060981641517702061876447283223168010289166063262788425490585197452591102855167523743380564191368293349509939406362641415971615649793794267301175358033888971423283506088827729312943088114477305207332452905736397090562896680021555776779644408658562146525482710639576809512782563559906755963353159183964048339233680080967276686012936413930378510794744945587555333839656781326586359923210276456041050730560602446334773874615886921973589059823899493889574685026179228776416246523606188604554091978449092555976997177046156914791153340154362631866706409794343841764372007628722400869567872547523264366596440435757595323905167266326640927462969061721289974334610787937789549123970772202336434037685215781279971147043898873322143788138411734915892663789971445294879408799454791338281226786927499475969476186456518198450361039255454900935702272532608139048371504868421331600374300228168541490725469645494104211052045778938580362693139266961941202736811934487161737127702585183711127273485990178660492265714975246449043657331320017615989116031431072140307607294562459158879924718905485836552996743450117710114710061743581369667289046851339960790379484002927889568703515471050090832539341928507092622690350308400116289516453535121923000048665227560593541908059743105834337924895450097327529032930288753458869335997757884736419209385695689734345531287322243396646177033971138826465973586141905876413323006475592252002793102358449927805114041573552185386607368865449160308703985634684984339188699721501749454130364245061608122441864665348094215264014285979225812948727505382672317346279561052367557543108819527044141188675831906293338966764295378286341468016254837934883537990590012453880227928937970724268055181692067699714110930991593989606541143897705294890684805138022793089246049838711149853364102115926199045082437627486665208318668465108581376082600781063192634748636428490303609412900393676721157443005012423122863675761624754358077651916411563111325709466953261087489144450443868210086252052990751865655054289673975058465981909478903817913663712383199407080126236321191546521196909512724256886282559921369209571322237523176808860744951963999208462124197461782203146016113387984478954882125230610876601963776903767478777253813028062563331414521679596146052183221320243630747512922213292206137461169018489052681671088596375723019354588018452942082165686808980572736336227426505691275146667424977622031798859223884956929132459651284216562194584386831848410364142402287520285411447907709333308256752123860414811062999695859709000173934542354044263470485816824573069376566523373693248140561848182394652362223281517945420483108457953023267200048916)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2674084687134301877303188631045, 2525647945350136123577218870853, 634604477260182450908332664669025116043075481881718346, 19473094131524953856144291348753996, 45200576577516901219561691630524864878310836644683674343091844, 2376977868927691138046718619412, 2858045635979243519717905933418759893002749755244312378700708169822022, 2674026653971873300899346853703, 1306808585912270265159905597955025409519436, 35421766215062684905326, 3033342882577830717127046933615836062410090773020418485090156349403066, 2858045631559599939647375983637394439471312769876631273473609338105802, 19473331857123058894511467763019725, 291377245062381406393905108, 394966093221173234163490014469465467654597046785874097455004823509, 2515793999554016833115239428065, 2858045631559599945636609827430798133642478192633570543056775721431028, 312789502091901675989540977944842167472705590069935022256108963189379242212906501471028994617700233066117921889497087]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 40108149147725205676165366084652204825221129091598583908677340857819620829364641204178286962463066724923905019050863753764022086870336638068302041448646237052047573213098119206458715595254398231433905625700292634444501709936004286449962267927175145354374572328455201996901173073338431355473449117515118713680691437149029975840172707210097815539039076970878015376317694672071811966027686550461419294927273747185557498173177533636424803188412690517198514593989063382014288009712527109871111694812944950003974470954684834956177827248271498486304501894169005779159268109279161214275633374132715716313846677272567505104384385963062609810159575711795779953675140079288614757987287453522510774476191762628245602100219437380298636986782951508316267192614054942626869625975858602170538170520959411918838068969866198920813120040875182792964832177926189731354594382799368939435055403490875200780621428304990512522190962313427372092668611992104647397108250019506322695818990455575067025061958864943068526202216444550492975733177549929378064122936672670221435533186682979829931914903916445444287583411940651573767786225224679715042424368710700486553243201407089576188273514278163077255178180552358587392227364908644830930882688295924541637192077608696658910485763692296990418814982296665987430797570224597512690955539497545245922476222538400355173725066857769825548130586009235285008980093232424961434114565084569545419492216951463316116668138189229282758142734453722051759008409313787210585263381530305724657863699346704478809267261169381310211186678244209701954135557509019039723512928398666021211526720732561097243217681763146281581275306816893987329860031712222552985399415650567124836429816428271764892170260610707886605402573627343578085753577707056921603759442677338354514108187582605371726207739089700211534397218381021590971385003433134593429202560183436186659660061903259854444069456356509180872093032628841916487983470689789415874766109935961901324370348355260468306465134814991441054827336376516529718596553630380664198737585046041208486020665108547948918695509985465489179334994086363928936880305010843151191787723710751501956142182044215029695049332268163160662607095162007229086227371730752878192717292272698260741938025415062383748729603824541556573467247120902520659071457939160292505296063297939490262112076554731000448348773260486117210931878349643539801857698927844365090406609007078802831081314716633234061139704986103952964818433555619765535003758429826157038599603759200390292185451091977097704358493026936654036504212440023432965091228167366860716614925038059738153008145498688520314693296327475337986981020294896369896433910459990789922607392370880734554118007467280425739345896059415709798352749608592957053617025453028135140673359920684129011493170347201873703745247038428079533992223006896367200816443091275090744632177908569572877392244455364811342929703785834734282690176346612323998355616733838339288178032547215163566260897854781316093380609509520055942)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [45200331339316785457181065920638759394145885035820179060600866, 5885453424846582707398920298006699982276840475527104344113, 9545840633301975554803021404733602508275429427, 51226667779326275861614408185505499104929077081519815622307904, 45200576553569100765666849138568836130630002155356477677023390, 5517618551594906130982461124371811547582294998822626439440, 5198754718657437369340692680538836917982208671996992467278, 5198754718657437369342686522532514291791564382587412984210, 37635375503903801422228, 308313424265258995577434519, 1377622545451189873696080151643807203897828, 308308849076411951084450277, 308313423904971025387794936, 51226348915481646379754101248245657619519444571304255994376697, 1778758290881040526324592981261939862939095157710523593238131578617820542428164607]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 59749529309804937761312177079016047882591006006265951937771643816238828817007771474539220400224745561482024243019651567681107488843329775220459407266124411571873191745996660969594948497334242633966483928022973304293858506176371595516607785628345592351272174581717424084553311076812026256866973890566814399032648784085070985460262934499750403960857947897219342949406083813784400833024975817419794243200119427777985335434318656604972517017553458675698455232099697181721426730904385443470842574470849826253848950751438150026142412393471605344187967126510226458924556752584187185106886651614191651071498970115001375265566077584870154926741512694923787927359912539691755857531321107951122432403221436708148034069248947242637074432041277751284001172206990359502682171953725699960899846658285569464338653703180797866830378114426214583462669428613767701542714128310470289888755466642768213532611364958555273787642076954702422020968996905777568572634115089411914356144794060751674894411888896522479442485928760160099747601800754001517588187569094359252701442590819021697299939087008049234332097168590903508355809996033480741633974167364568801325566216092155771266934687964515954399176213417236547835760783201711416192713863454645835422438814100749860257903357067117288318608642721967158669947571875771531629399777735121400485891943642763196363441142657982347775670407053076222698402005866492110571307046618927151422507493176101423468368710378298407702609545930348211118208127760619316960124311968391376649925307545233548265953183514250061421513442333834441644311793028220286752858976021742766238154706868914116727750674188731852338694131736416018479908566007414907693483550954291414505998276116819448660648835520646604611573687286887479017942381988183762206652465238760205170783867177049832188311819209241735926703123157917097228211188434068451871563436230421907565638603859128027652232170480018723054139944522620728934903260004239443120626179147761713086842129716098769299950248825735653969057752305838887353416475340745356081425332640402591553405697842143802940193759821780573317525488309232989242807267671310032438400882380504715161147107136149729240550420768230362537340351308297544307801426736152761722840602295110038052826144525488974982128032963085319007627189113819814245154934965698193701922865516005649869674209791107643626958588910883304723935726406343786044058269137985079220086260988867132440117997177448481464001480961649036735782430542915322102093400766329062242404220795046985557274056731233037865049343311331873771641796176476576976229788058112974560277070557038338760699864293780732529889546250362757687254168621121365581775098354114472974270037934736184395953923586404082754178669958104091716383178776167858045085471442282693577374492712487401560656084365814835599219085053836205143058112513001656211464821533264139947890609223897887486123657106720875185702211457034481940834813362085717732423868151631598040)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20690256569472719170256491459883651, 74445693103762543197259886177714352944, 634613613117362960121513338309309272513332188203627334, 45200404914068523786114713003701795296001436856574793113580359, 50021145469081235230977350250179137558714629823240898221617995, 229801432819631991218231761859254668263719507511027885539295865333936948687703, 20609305273003947714228579546936155, 3235542488407910551090770804953083265820111673225067577041945620820914, 3235542488205743670493515511018348633146593048801005084247514390377402, 3235542488205743670493514886597483074289145085800893450093392222925815, 169493365328106230799860042708187263994, 217133580807257061722463312331820476902030602732252597129675328902726718764031]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 253265433420844300556228825237698116070917030440753598947139889537215984870321426926777255329922965989420338494652164099061670552255254619381524616139075602012202370441256186151794649278977298862450132389021873029190410471437650756370715763382352187274304618215681215633790348550208782155248632210116653659976306810035265476822189183589764559107476320132319518141681425013647352474592265243489257243282977787570918069834976540221593873964063770063821870277626866353884680370412187527469889977410034824260327402533443659828756732865253938999879463176457075785030205654180649862509064847163533540433068945073268883880394501972590595543277009488497807910162977926393554123263938920663247744143305417089972076193939081432042434808543848051905558110028945923098456684246937126132613834807432291531741822855001664177235984869431510541337721364226294648644615206546250409080035796361925279088845110944854875367269231433302190864648410883902454983194968219529250752468223211001687180480527787126267332520966576915953285703893107052231261060439802620589027561197064892821806737059619340167027896649358651464187516528685187539095977982256090475800423585301031220450290966798661499702666403889922845536368852416784560953008560245608650642649033090200150142616124575520136399813587825356550551094264511065083647525115426018595588576599044228732233919551813831663425386911095544088042610436651619004905096253172570343838876331885897539808606771920823318986276440784817488477274104074444693346754379399780946035729452897391669094832067225658215513845986158770768621594025147260325050116845124988931001455756833452822204845852984006174726674656721093787436944698635348101008816022428254647630165776228883308172855426383458646229516523515792672693760153300991464598471127749491306316765370843215577533841755052948445861550200322399717247225139846389226511460486630059727167603966105610348636543831884644141424906098485560601817540962912560636488142722257960124793779433391430718767250497345421504186888479128975841675503249402334940558333255111349688694286572476506419214961015949274158563619234782585092470058599994304108550385341958573120141259347206165501630651694097081016868908190995612700748135745273853904930470005932662625095198571294952209728711232933077666662484909390210215896434664991475437253684486009099757070192147108095420852726781838315179335351754041483515734000833299603866267437044376311800381204816322096549469939158620573706011045055242142066515385902586199303532675886392683074372321858339580915858997021985677917023258460732488442193860743168187331766193573397578830006206920090492190802673795996325314621793504622120346687259785943215429182190583416460931176428707871286979073120328838415172161001469434271637190452756250284620684612514581418531078760434500802758662338599318915211882264132694321403348957535274538321391267447786471319148642375818828032319823417894607835805888687173008401987068096551876)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2525669707490772845584223024373, 5198679881369525390637683758701822198522769253251540235693, 308311653053729267469759918, 42587585588179152356975724206447350629347405124896416965506542, 42587585588179153338252071078602642657616130426886179980228091, 149548616427810432338997782674657457663]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 28828501917654557090541758675451384072530639930279955681924652024399843597964662486425510668117752587322211874022969675587018071640530634704665829484738008482065550474579639028903084819977580076225353452860228699464875681407156909682319723144210906579802526964809458122809465282418618784429886239763749988828397125448700726443710574830306255874226726306732795429666363514176822055763330989681119087160576216630499057135959023683708333327770808496923694205857560068482620071503022593887965620548780358907943841236256344551170206863146197714905454049498093486044233477711008012468441547888743927196287972957661219053235424419485609787038519502810890843789328111980915434735053883843473568006650273360576648767732520612245895139481168240807912911287153798579520157320832638904255156662815541065600542362944028000551532524072667748863873051698516444088415609587944421698611552701992402727821183365422960004872354296216392261722963726814765385160780156871569264623650002184559352838195547916827772044416584015234843911942100362036147760576196596252793418802284369978779002273552688262129206801408570707980778968417204584073325831440815131426289470366121326087838635916781444786927273495611350880509835318018121665790936478781833201682233063146250500235323869495636476763306517125884363147496047829888396569562858290528325005616224524719538786681470775400833899908376748574257764438962313668869727685202663133341774690154034043311473668496101349754385065453092281993031453332783328005150783682924983976367171331780501719668826559138725844271397481893014361256285658743601683688188515216998215248937346975188940551843083987908753009630621156384506202732673048615372923218670976159911228324482110164417593943830895628114324292576856551599741182729398852929606609244312215386480478186357814099171980685884838131478065186933591005827227250035343204434180911363172101075070233839658246717645012566262070612144133277666805716182649468545880441179320398228723120958161101090427820619002697122458900914818072238613046349171800450733493985345374753074250907206302604681687009563381842659820402222270466782657693647353368837983938623998201231010632456582966915682638602597916651119888940164614569149865620121488217837769410056324501708006147775151166970431291329469930860156332188208995858399150382276767730264352552931175310388451463665280897079371110426332897905062896625754515267999481049926299098315845041957636401594754258282781066525783727791792152924342690138442873614078997364116204454150042994440480266906754713823022763719271358648075676072238015984361516180815532867542448088637934190437655542069825317278994655444290452704324187801777852404982255539928417772895464772831265337763334218939952011870986824806200104803762132443670863660405942910516352478507137712850937177930625928532996374499475315193994309317977082057149539535346246210758738788319084381025667575583284312747963380977384)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [59179118716245972006581, 290176732147164240895227576, 1459290315703071843458309947946759719368379, 640612714104193746846436983970621700739296648919168700, 640612714104193746846436983970621700739296648919168701, 440068037487537834301994686, 77466366907500108044554622170643647620009834231531, 26566284079401605412589, 267203895055708050841810670, 1094431843037058354735412693140554119263991, 2099701066253439867732233959162, 1079570767099565532580623496956, 360269192503145514781816575, 1079570767099259309800221488898, 308306635178870737406506755, 299840168881992301985478404, 21743545368518126211103211779143430, 634622016751723141714639741534664254140165348208850695, 634604477260062647588180134265646277774245657900922633, 634604477260209672832179905920309706860382839900649255, 5198823561230116134824657849153113533512535890313452369705, 8600514202149904067886383703996204, 365344600537104879292278948899536919194229095511515042254453913389, 282922292632477247669286704, 3624844405054641534735185590066, 3852552823155495500711284913972, 5517618571693943537253548085906533625291975939615896287029, 742379996114819178846795966242321919963978543751673654, 742380727400855729062990023481595516649049047861475127, 42588909799030510955651288414941725401604097598640812626196281, 35419730359301284771642, 326421482658777604305631035, 418006370899593985419778603120677641472508700136684069612142638908, 360275980941033026850567997, 249064398167666836959049534, 9655556106859548166354044227794762, 360285721668686233657030475, 307101692793106717904942924, 3704060476539822305960545466189, 1079575601179206242442594629454, 3704061686203619824910915843919, 42587585558245042088603305985760762446330101259199205289146192, 6328715964276098855688990739281745, 2377127780304296041726636013394, 24738716911389920406473305268035554015366079064422725336611820354421569415, 1842242183505600179739887810443, 3019862904222402366426636348240951705594622511529535177179542134896553, 5198679877715280675471540918748480915516412001420378027987, 243268276650150649057241252972808583125, 155538499375697313780556216756691679198, 23413163773126306746319815359899838518181102653939636628110698782201919487]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 168302821927875823800343093295130434048760555382047144976893506353845596865101422090963820689501355970403157505467027303026245274508925302222617785879696898702274238739158703920568082106604451266014798003022330141261072364038153548688596782376701652125528072883624180750801011760884921149107289745490655091952583754739849092062752927395605108484338127708129434988052730816747637264658257486485340137434575795351018410046384594333985813289300581850881922884372429586319555732055248594401359211161759888676015087263439594946841157208878117413545323336969924740795865980989220313029790553777961313568968266028593495197470731730436540609377218246130136446760388562285553366532219252870521203064118782103968041032042798702251136619661737580561152656203956504257869360281089901723361125596285175300281790157103826250257440205739670283799542542116177855223151225746071782665434124861341983939527617092618810471007302368243712390786312938050614658746010376553623014591205762638081022684090910266090772964659352260077813288669994019859494982946858395484046722893622757065800826167731892345315911690588201732051965489846218073474635608964739178832172956896568457566055467767386507070860097043280281198086177874871793849759401289722285880351901177201264640685344907265217838181249542841119814883953655102959867583854764038066270629300672112419191834332177342768894413727493067229958054524796056585430431167954854721528099329080986166115250645702632782902241833399154740428790636662778916533463124609847953861167262228878197751994813672994752929174659273838947567721396811103605247102333866315975854016396258630846021353457725828035603320840259602855366965337452116962535122905118180442256936982254001947072730920145481480992410912550130357597299665584580314466019296461789137976616379557608421318873114399144698663590993104844499267720445663314498902531912702334248057041106516719354718926584504861415159499737917595336345260384294308728201665042876069786736005814468147253632756918900836610847568841852146495508102039070609585253053119090395279534653125404671109991086034842447346818111462599110993425663712785901577463913630742113079737475401244061745938220242170012175768134242922546764651485344412188192876497813935200494244227986505577370547334589939835337628210978907659076963629255159458719246179604171712989907396790418197857745262923504518981441139687764234509518936105458745826003448725649246165108483464200036363795081865723611152578476802474389837335100803755528959688639684764629412167967462450610802188708887897807527534977764480170544215119687957433587168046642782121829694638635890636517681829567981129254654968119317053339043853386308650026948564557984502645670064610387992517469480258994950315515997855855095408752490008022268956384075773706324387657569664842695989581254821767865454998559087171586930750723839989678957835745935724550758834939269883413815587092111712654650362055894513326842929784874710650933176629339745463192092231193444476070610672135279268095458773529946198908540364719462222092682609042665461611138910784765)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [27451943967727147104309, 634604477260166098080022084805744699160509796778948785, 5198679877715682241331614850545460190037143801359644408217, 18986633218521449887476671715096989, 2297781142764237262135612815780, 2525691479666474420867973069257, 27388987508557295616726990707813738832954911199040684229379854080791722469, 1786188890222598300643817997148207646011688269135927691717546287366451066002913791]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 629916812132255865536403496989117416821156580297743588056451192441682084052418541445246884646071877199604715561627968689876755906629660541422151771820002814501396322015641825178702904196042242257522876923821949241643335392662596578239822433373036925082227249691089373126769094777468233492659958768287716518712235552697785538483019679499350445297723159732415615735637993881739935206321524216729719336591746455163444518360482242356787942847898912102533604907915669171618380767087472722407260732217866931734672060944931743086060546660862284273939063900804837527060304741973013065553480910805829014433091777360319213998007195251688050402601543901959297463068541303195127792808568145169289963486003280018575394516059382308615234815902707160490276857531565981386190067599557246241483088025713153709822076738932083477185935823837176041535101212715324013908850393911746341857401060868299905418313538915448097211405439781185217313841691880495442785187223123026123337144549436865962888969174498060538550039177104072700361405941170919053847735777781737464012369246942766234000844415672146949602928241930500709576186756159591952342146711548878056483160388907379382469603115702378658042541373236062531716719190583380362367196641046463863890383952249705324102308507999487590062763755764380447174308479695528822873465128408671882517671289725254279245443980165042146101488451977467476620590194372279425238729716559263797424291524024317638474566411145897734155962425871965351597598732864888345894880457226339477443534882649346419866714628956979333877996131547238207353812379354495454252782943112927534315848076901987950757782116311384284326431100334631469785963228731919727690631972864075680428313671181277705003497777967924758688357987365933139224961875181070838987794036625036300537950059918076144722417291198993494778959465265576660756570635661999079616758404750586032275196943874325023472272824343102926017507694089680379812783723026314159500540843693576180216378750687760148425423051052028901913472480667172177832808716757444798378582934213656893502353794590500948267595138244022372751124318965856397250331478919250338719661368084818636434203970630698851210504725734048026007168691598968566532951941519821731631362405924047348463542496165050658162381016290345143957562884943133578724210177456371079611248282190126048953730865040528760161186054101333345217169672714019342311145336924066000587752947406827772622777255552728146367654314369806682272418837885684189276717469819166056582627439454622714915660746260781729375675631000499663948415146403850721806945872381126141481679700860466172427131267154285211783692828159232049414566537281274064556606993599222621107460905509187985899988562423689140675758585535430692635642648702551407516177727147389138731596726989952350683760)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [391721630027473142579378904, 23413500772464065601314698835368828791104179753748104703812520960370064094, 77466366853047618583227648559727642669162512693984, 2495979712898353872487265745633, 5244308633007249932275455325917627400525914810764402451763311986260738, 42388498841533222030733599079721306821602408807199, 5198679877715414637846378100951794624666109064290381511495, 79098558966793480302463000820876393300, 278078618685200244643150678, 24103444548939591170484646113080220300530937448816399658274462408582795785285398870921, 392918454783041388986874763, 1079570767099259250422566960014, 1079591320609530551730579094417, 48816187153132462517021647608017197911021568532626992538237844, 85744861313944495621476521363697482663, 54038490418086263697345255475458049399698637552556671934839724, 634622016751723160988445680415944411245367722273848237, 5198679877715682257690423875859479374356334961043916110827, 5198679877715280675471540918738577395201786679051092933626, 2858085123668730443318442238916313039271133922189396343295543632804860, 9006162412356676710241217357757439]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 458584387250311647271240190754640908882865298498883477314102033895409769139590050804172706334273927370610527757916196768856986664007259383794563892436215720926826497073182761310979931529821445597589287972801966101142568357728476853459460181575735840558317226907468704299818054744692644740210590261756644084092556201274309024597478584671979865160570500925127342481637775153621156973598795505735947474645142935191900346869058521353787671617471687305430044455117738595918579633226847142196999575777359739630458318147663918291456331186919164875839790937242827703778318923186135800428727446228321133029203771682837300706725262808492594416688200129912763694134100006915017907290531843406055861389279307454685202695093273291337856061763214171157187383908299242740275475944426468865461685613851520940961957088760611966006068075939801750002480169516535549319775505087749209815374998392586024972821318198787552721119950514512068282605132838290727280888198209756106111676648218235137612282278894317750859150116378456220654892619963854738191535175860669234419903705760335335687531754417678505305155244078378657150295060235682720206372658608207590352689031752160432447575130465580813236222256725750728772509519553632132958906636984927100646308692790631244168680059649856900072558955336309007019345783876221462007800800814575667244468099479338998608961618846080220526008951344917983631452667557494185253635661986259680239909419192118320227157022924828839248208690609055901694558320071707959757990885698868846365023672112135016208924566025517441035193987749759435597630892813340795218690870284941756453241008186932387587064540029308775916487627340312524405424172128724257825367789778744578095381883855448252492423672253308000534651945570713796392826382607066144948207178969301428865711587511335517487426077637498221488827371190289390638519950064222551006502527362051198130108287344308231173873363110982192883988128959606355540529608942994003400317330380805910475089743654744642898779609553102833759450342277852248530925785044372881744580626668839129816644059711738753322956731143332789969927327911586192306521340124768960172397239405382236515279480513916482881462683429023978534197076716382840961981197380772088190916292503529760173501703608726216667937001148143368888804143222448715981536378611911877394508040882448135853656949611021622773919457906433728540395460701868006991527666308173751537086431171812189037242844758203678535920259297773810791019774612204460674598115029287055533862642739573301588210693586687514424025033028281700461247731749351623215700495748232886159898690794468771033935839600324096821993714764995001738755452364385053378206149674292953449930464167582022586107162761145765576919572844507866154673316269426195601030750402991794156134927760094485781107523457361997181173640741937522060390775298978648315498009254693201145746731161230328833959046187674706134963390120224)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [9456343609991164377835406318326086473265626460, 9456343609991407766750650138371173840281058723, 9456343609988081441663668469401301887654215142, 634617266871401816280155579558957926220351466696523263]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1494865728146010800143479437727041448794921631072929563406435821882406858963094629651909006753321581669142221367859793341509770727266372993541155463818067079122656168114318008524494731469846752815448105094779761342280459546275073177513614009530789578560627959169348154844129083457953826773063084592774952056151399281211880518253530133142136139129237161971050680439736492562421237923382892207968318972284205180533260584287267210355093998899575778593131254093527422823026536640842295811240253816622279079009413025934393723528744748825513509994204491197801779432985709106564167090191364970522304730916772070672851252921741923280463423712542984927979492033016306113417910585147084930164890358210201907075814073800073162950326080301487207920132584775931911759952531548815896787938913811864469401730807410973972780996861495192690620327978379262714913194569382155887560967707603553913631111094089744211042364997964507577048661687657196014086742491860411500158898210953637401447649692818539365777475607054776837669338740229140332926969635736516479385683491809686549293314621097536712605897274524350795173200448916260824608630732236139372206968950112918909450596827116990061362330881066044166654746340403242092968110155420341466015654002125821746818403278677448272374068989666114005890849458675601814611767339970491283667189077607677427637546981305203986009554061442375745053596075349504937230765425294441064914467164628123928068162978305287122114637579330022650437469217758224362422664645640245894932816230003871064540470710529430389758271395586001396721762069727874752506343529784082579136714738163738030076215203685602921157687356949971651570059383007475860793209448240164937080752061191794719745718155212297203426233951338346895324463240295088004942685054567883432387442717478990644368795011538615159815580582669679048153541533166072925286598375566583740086336305745942197126640337913003082942869957833676484564924152905357306410613758291708259841071717435201384857006854286782541511978592295777913872602469002038789858581946344963215923167077816863423686708358502155293395837971779415794653499925595639910737700675893915780983096951431942316220468397186628893827739673072296455265966664220888615972442673462279785683462517845592085308703810218667335884190147818297781730907660758605953684497276742348500122386357143785035606612629731199428377759057378027923439842824291441130136823831618362120051740675551306627805706334447218435987227618072287609793361888764513290050046426574948051980430478872101014174730130118517753242249912076530088739817796305295810218336953902835731514436447231633354848205872500862806691319603417356787598815200857021404517091771424269814090953600584361183686601486507202747425418020210777340008796914850794422865189755401601578918253708870030019904589192652437127904242750455406567514238183540648)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1154338819578623222859186757785865895198279]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 72 s23 15872 (Replay.Compact.unpack 72 15872 5642831979170455602163061114686584242575524610464747083404160521353524613578168960178514305071842105256844312830545646351547860924258954392078518503152977428722426337987696970785054751861788505949169217192549349795074651900505117442976293214287447987431008707657743539881595882080167932699496988458785457473208846079160666319377635768314344289129502680528307856682848711162620247096111033249794143401)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112256.Roots f) : Sat f 6582018229284824174328867501717855542056547049978603514312531968 := by
  have h := (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 15943
  rw [show get s24 15943 = 6582018229284824174328867501717855542056547049978603514312531968 by decide +kernel] at h
  exact h
end Public112256
open Q7.Orbit112256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have bit8 : assign z 11 = true := by
    have eq : assign z 11 = true ↔ Seen z 10 0 := cell (x:=10) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 35 = false := by
    have eq : assign z 35 = true ↔ Seen z 34 0 := cell (x:=34) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (6582018229284824174328867501717855542056547049978603514312531968 : Nat).testBit i → i=13 ∨ i=20 ∨ i=23 ∨ i=50 ∨ i=61 ∨ i=69 ∨ i=70 ∨ i=119 ∨ i=152 ∨ i=212 := by
    intro k hk
    have bound : k < 214 := by
      by_contra! e
      have lt : (6582018229284824174328867501717855542056547049978603514312531968 : Nat) < 2^k := lt_of_lt_of_le (show (6582018229284824174328867501717855542056547049978603514312531968 : Nat)<2^214 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 214, (6582018229284824174328867501717855542056547049978603514312531968 : Nat).testBit i.val → i.val=13 ∨ i.val=20 ∨ i.val=23 ∨ i.val=50 ∨ i.val=61 ∨ i.val=69 ∨ i.val=70 ∨ i.val=119 ∨ i.val=152 ∨ i.val=212 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit4,bit3,bit8,bit2,bit5,bit7,bit9,bit6,bit0,bit1] at ok
