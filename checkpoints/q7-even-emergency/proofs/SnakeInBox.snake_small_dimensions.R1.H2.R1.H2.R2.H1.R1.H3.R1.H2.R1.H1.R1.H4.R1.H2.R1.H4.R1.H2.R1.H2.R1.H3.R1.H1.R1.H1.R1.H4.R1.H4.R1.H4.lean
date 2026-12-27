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
def trieLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))))))
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 8] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩⟩⟩⟩
def trieLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90719709601923)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 78624276406403) (leaf 7305658333200028598407))) (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 92918464454791))))))
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.upC 3 0 [7, 11, 19] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩⟩⟩
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkLLLLLL m, linkLLLLLR m⟩
def trieLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 7379382255801213173892) (leaf 1138699)))) (.fork (.fork (leaf 8247209713667) (leaf 23640372502531)) (.fork (leaf 23640506720259) (.fork (leaf 85221748859011) (leaf 94017841881219))))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 94018647187587)) (.fork (leaf 111611906973827) (.fork (leaf 7453250302387237781643) (leaf 1155085)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))))
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 6, 0] (by decide)), (m.upC 4 0 [5, 0, 20] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 20] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 1 [0, 20, 36] (by decide)), ⟨(m.lowC 4 1 [5, 6, 12, 20, 36] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 13, 21] (by decide)), ⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
def trieLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)) (.fork (leaf 81000834017453136398098436) (.fork (leaf 1171471) (leaf 25839664226315))))) (.fork (.fork (.fork (leaf 43431850270731) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 113809185431687))))))
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [7, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 4, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [7, 4, 38] (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 0 [7, 14, 38] (by decide)), ⟨(m.upC 6 0 [7, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩⟩⟩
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
def trieLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955787) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198828687)) (.fork (leaf 6420178585566483398790) (.fork (leaf 7600842263877932630150) (leaf 7600842271574581174410))))) (.fork (.fork (.fork (leaf 7600842271574581174406) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (.fork (leaf 18143082831885) (leaf 44531361898509)))) (.fork (.fork (leaf 44532435656719) (leaf 44532435656717)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 88520417992841) (leaf 114908697059465))))))
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [4, 14, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 1 [7, 2, 14, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.sepC 7 (by decide)), ⟨(m.upC 7 0 [6, 5, 15] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [6, 15, 39] (by decide)), (m.upC 7 0 [5, 15, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 15] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩⟩
def trieLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97317584773263) (leaf 114909770817679)) (.fork (leaf 114910844559503) (.fork (leaf 114909770817673) (leaf 114910844690577)))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 45631276212227) (.fork (leaf 85222151577731) (leaf 98416291111043)))) (.fork (.fork (leaf 116008477155459) (.fork (leaf 98416693764227) (leaf 116010490421379))) (.fork (leaf 99516339626117) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074))))))
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 7 1 [6, 15, 23] (by decide)), (m.upC 7 1 [6, 15, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.upC 7 1 [15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [10, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [0, 24, 40] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩⟩
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkLLLRLL m, linkLLLRLR m⟩
def trieLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 30238247673875)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 84023517546408279848181778) (leaf 84023517546408279848181766)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 48930482233367) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 50031738740763) (leaf 120407194837147)) (.fork (leaf 120407060603019) (.fork (leaf 120409073885339) (leaf 120407194820747))))))
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [8, 14, 26] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 4, 44] (by decide)), ⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 4, 44] (by decide))⟩⟩⟩⟩⟩
def trieLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 6862900449933387776138)) (.fork (leaf 1286173) (.fork (leaf 33537051025421) (leaf 33537319477261)))) (.fork (.fork (leaf 51131384569869) (leaf 88521223397525)) (.fork (leaf 121506840682645) (.fork (leaf 8117414157133615939724) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022421519) (leaf 34636831121431)) (.fork (leaf 34636831121423) (.fork (leaf 34636696838159) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 105014166282383) (leaf 122608365609119))) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))))
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 5, 29] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [5, 29, 45] (by decide)), (m.upC 13 1 [12, 15, 9] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 45] (by decide)), ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [15, 6, 30] (by decide)), ⟨(m.upC 14 0 [10, 6, 30] (by decide)), (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)), ⟨(m.upC 14 1 [15, 6, 30] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩⟩, ⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)), ⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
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
def trieLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681)))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 87046201075363972919820304) (leaf 88521357631633)))) (.fork (.fork (leaf 123705863954589) (leaf 106113677910161)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 123705863938193))))))
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 47] (by decide)), ⟨(m.upC 15 0 [14, 7, 31] (by decide)), (m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), ⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 47] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
def trieLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084274890716363292816) (leaf 8264866511433774596240)) (.fork (leaf 8265006124671624773784) (.fork (leaf 8265006124671624741008) (leaf 8265006124671490523280)))) (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 8412526040113556504708) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 8486322024707295297670) (leaf 40))) (.fork (leaf 168) (.fork (leaf 3825606697) (leaf 7046832169))))))
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)), ⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)), (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.pinC 19 0 (by decide))⟩⟩, ⟨(m.pinC 19 1 (by decide)), ⟨(m.upC 19 0 [23, 27] (by decide)), (m.upC 19 0 [23, 51] (by decide))⟩⟩⟩⟩⟩
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkLLRLLL m, linkLLRLLR m⟩
def trieLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7046766601) (leaf 11342766245)) (.fork (leaf 11879653543) (.fork (leaf 12416524455) (leaf 11342766217)))) (.fork (.fork (leaf 11879653541) (leaf 12416524453)) (.fork (leaf 11342749833) (.fork (leaf 15637749925) (leaf 12416589993))))) (.fork (.fork (.fork (leaf 11879653513) (leaf 15637815465)) (.fork (leaf 12416524425) (.fork (leaf 15637881001) (leaf 15637749897)))) (.fork (.fork (leaf 70124486732194071539122312) (leaf 1400875)) (.fork (leaf 90067113590792198824411146) (.fork (leaf 90068884532267570048622626) (leaf 90068884478223274941366282))))))
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 19 0 [3, 51] (by decide)), (m.upC 19 1 [18, 17] (by decide))⟩, ⟨(m.upC 19 1 [18, 23] (by decide)), ⟨(m.upC 19 1 [18, 27] (by decide)), (m.upC 19 1 [18, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 23] (by decide)), (m.upC 19 1 [17, 27] (by decide))⟩, ⟨(m.upC 19 1 [17, 3] (by decide)), ⟨(m.upC 19 1 [17, 51] (by decide)), (m.upC 19 1 [23, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [23, 3] (by decide)), (m.upC 19 1 [23, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3] (by decide)), ⟨(m.upC 19 1 [27, 51] (by decide)), (m.upC 19 1 [3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), ⟨(m.lowC 20 0 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩
def trieLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 102816082665643) (.fork (leaf 102815948431499) (leaf 6862972516324592599178)))) (.fork (.fork (leaf 8633913991695816810658) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 130304007577771)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 6936768500368374268044) (leaf 8707655931444491223180))) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))))
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 28] (by decide)), ⟨(m.upC 20 1 [21, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 29, 5] (by decide)), (m.upC 21 0 [20, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 5, 53] (by decide)), ⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
def trieLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039)))) (.fork (.fork (leaf 105015240155307) (leaf 97318524510351)) (.fork (leaf 131403519221931) (.fork (leaf 131403519221903) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 131404458745999) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 26941189333009))))))
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 30, 6] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 54] (by decide)), ⟨(m.upC 22 0 [20, 6, 54] (by decide)), (m.upC 22 0 [30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)), (m.upC 22 1 [23, 20, 6] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 54] (by decide)), ⟨(m.upC 22 1 [23, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 30, 54] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩
def trieLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783081) (leaf 97318524493969)))) (.fork (.fork (leaf 132503030849705) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (.fork (leaf 102816619602099) (leaf 6863008549520194945170)))) (.fork (.fork (leaf 8929061901273753084066) (.fork (leaf 8929043885775664726162) (leaf 8929061900174174208146))) (.fork (leaf 8929061901273685835922) (.fork (leaf 1482805) (leaf 101716973740181))))))
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 19] (by decide)), ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), ⟨(m.upC 23 1 [21, 19, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), ⟨(m.upC 24 1 [25, 26, 28] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [25, 26, 28, 16, 56] (by decide)), ⟨(m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkLLRRLL m, linkLLRRLR m⟩
def trieLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134702591025331) (leaf 99517816152213)) (.fork (leaf 134702322573461) (.fork (leaf 134702591025301) (leaf 1499191)))) (.fork (.fork (leaf 65425170161687) (leaf 105015777091763)) (.fork (leaf 105015642841255) (.fork (leaf 9076653869361651826838) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279021593)) (.fork (leaf 106115288719529) (.fork (leaf 136901614297257) (leaf 106115288703145)))) (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 34638710399019) (leaf 105015911276715))))))
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 25 1 [24, 27, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 9, 57] (by decide)), ⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [30, 10, 58] (by decide)), (m.upC 26 1 [27, 24, 30] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 19, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 30, 20] (by decide)), (m.upC 28 1 [30, 24, 20] (by decide))⟩⟩⟩⟩⟩
def trieLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610995)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610987) (leaf 102816351084699)))) (.fork (.fork (leaf 138001260109995) (leaf 9224227824150619963546)) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026781))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 35738221977629) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 95509714830349899919687724))) (.fork (leaf 95509714830349899919622172) (.fork (leaf 95509714816837451367415836) (leaf 95509714830349899516968988))))))
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 28 1 [30, 24, 12] (by decide)), (m.upC 28 1 [30, 24, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 20, 12] (by decide)), ⟨(m.upC 28 1 [30, 20, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [24, 20, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [28, 31, 25] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)), ⟨(m.upC 29 0 [21, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩, ⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩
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
def trieLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823216705583)))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216607263) (.fork (leaf 96114251527134608856891422) (leaf 96114251527134608856825886))))) (.fork (.fork (.fork (leaf 96114251527134608588390430) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117023))))))
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [22, 14, 62] (by decide)), ⟨(m.lowC 30 0 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 22] (by decide)), ⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩
def trieLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (.fork (leaf 105015911243935) (leaf 140200551866527)))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 9371806279240076607646) (leaf 1581121))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 70922862583869)) (.fork (leaf 70922862583841) (.fork (leaf 70922862567473) (leaf 70922862567457)))) (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 106115691323553) (leaf 141300197744801))) (.fork (leaf 141300197695649) (.fork (leaf 141300197630113) (leaf 7121298999747529801888))))))
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 26, 62] (by decide)), ⟨(m.upC 30 1 [28, 22, 14] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [26, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 15, 63] (by decide)), ⟨(m.upC 31 0 [29, 23, 63] (by decide)), (m.upC 31 0 [29, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15, 63] (by decide)), ⟨(m.upC 31 1 [23, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkLRLLLL m, linkLRLLLR m⟩
def trieLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 1630279) (leaf 47834058006599))))))
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩⟩
def trieLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 98531217821735768226848834)) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 127008023060679)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805))))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 48933703852101)) (.fork (leaf 128107668971721) (.fork (leaf 119311039013001) (leaf 8560262142083443769540)))) (.fork (.fork (leaf 7969930299079227113608) (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288))) (.fork (leaf 8560262142083443769480) (.fork (leaf 8560262142083443753096) (leaf 50033081294923))))))
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [39, 43, 51] (by decide)), ⟨(m.upC 35 1 [39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.upC 36 0 [37, 38, 44] (by decide))⟩⟩⟩⟩⟩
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
def trieLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 120410282221707)) (.fork (leaf 129207314800843) (.fork (leaf 120410416439435) (leaf 8634004080183119200394)))) (.fork (.fork (leaf 1679437) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59928820162573) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 130306155323595) (leaf 130306960662733)) (.fork (leaf 8707854109071898132676) (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260)))) (.fork (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 61028331806791))))))
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 38, 44] (by decide)), (m.upC 36 1 [37, 44, 4] (by decide))⟩, ⟨(m.upC 36 1 [38, 44, 52] (by decide)), ⟨(m.upC 36 1 [38, 44, 4] (by decide)), (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 53, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)), (m.upC 37 1 [39, 45, 53] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 34, 54] (by decide))⟩⟩⟩⟩⟩
def trieLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535523106831) (leaf 61028331806735)) (.fork (leaf 52232104501263) (.fork (leaf 61028197523471) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 131405666967755) (leaf 114912858300559)) (.fork (leaf 131405666967751) (.fork (leaf 131406606508239) (leaf 122609573945487))))) (.fork (.fork (.fork (leaf 131405666967695) (leaf 131405532717199)) (.fork (leaf 131406606491791) (.fork (leaf 8781650092566125297862) (leaf 8191291231262545068174)))) (.fork (.fork (leaf 8781587041621250719886) (.fork (leaf 8781650092566125265038) (leaf 8781650092016033906830))) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 53331750412365))))))
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [39, 54, 6] (by decide))⟩, ⟨(m.upC 38 0 [34, 46, 6] (by decide)), ⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 54] (by decide)), (m.upC 38 1 [39, 36, 6] (by decide))⟩, ⟨(m.upC 38 1 [39, 34, 54] (by decide)), ⟨(m.upC 38 1 [39, 46, 54] (by decide)), (m.upC 38 1 [39, 46, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [39, 54, 6] (by decide)), (m.upC 38 1 [36, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))⟩⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 0 [38, 37, 47] (by decide))⟩⟩⟩⟩⟩
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkLRLRLL m, linkLRLRLR m⟩
def trieLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000))))))
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 37, 55] (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 47] (by decide)), ⟨(m.upC 39 0 [38, 35, 55] (by decide)), (m.upC 39 0 [38, 35, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 55, 7] (by decide)), ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [47, 55, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩
def trieLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298487312)) (.fork (leaf 101553901350691461164236816) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))))
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 37, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 37, 55] (by decide)), (m.upC 39 1 [38, 37, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 47] (by decide)), ⟨(m.upC 39 1 [38, 35, 55] (by decide)), (m.upC 39 1 [38, 35, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)), ⟨(m.upC 39 1 [37, 47, 55] (by decide)), (m.upC 39 1 [37, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [37, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩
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
def trieLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855446076609906966672) (leaf 8855446076609906933904)))) (.fork (.fork (leaf 8855446076609772716176) (leaf 50033618231379)) (.fork (leaf 133605361377491) (.fork (leaf 8929188018558074372242) (leaf 64327403610181))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 1761367)) (.fork (leaf 65426915254343) (.fork (leaf 48934106488855) (leaf 65426915254295)))) (.fork (.fork (leaf 65426780905495) (leaf 8191327264458147414166)) (.fork (leaf 9076770979996205891734) (.fork (leaf 9076798002144061472918) (leaf 9076798001593970114710))))))
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)), (m.upC 40 0 [41, 42, 44] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 56] (by decide)), ⟨(m.lowC 40 1 [41, 42, 32, 56, 8] (by decide)), (m.upC 41 0 [43, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 0 [43, 34, 58] (by decide)), ⟨(m.upC 42 0 [43, 34, 10] (by decide)), (m.upC 42 0 [43, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩
def trieLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865689) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))))) (.fork (.fork (.fork (leaf 103972048106303450790821912) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930377)))) (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784))) (.fork (leaf 9150593986187708924056) (.fork (leaf 90) (leaf 218))))))
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 59] (by decide)), ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩, ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), ⟨(m.pinC 44 0 (by decide)), (m.pinC 44 1 (by decide))⟩⟩⟩⟩⟩
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkLRRLLL m, linkLRRLLR m⟩
def trieLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6376104027) (leaf 6241869899)) (.fork (leaf 8255152219) (.fork (leaf 856691382891383663476418887706) (leaf 14967087323)))) (.fork (.fork (leaf 14832853203) (leaf 14832853195)) (.fork (leaf 16846135515) (.fork (leaf 14832853147) (leaf 14967070931))))) (.fork (.fork (.fork (leaf 14967070923) (leaf 16846151899)) (.fork (leaf 14967070875) (.fork (leaf 14698569931) (leaf 16846119123)))) (.fork (.fork (leaf 14698569883) (leaf 16846119115)) (.fork (leaf 14698504347) (.fork (leaf 16846119067) (leaf 75566055071195379099320474))))))
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 44 0 [45, 46] (by decide)), (m.upC 44 0 [45, 36] (by decide))⟩, ⟨(m.upC 44 0 [45, 60] (by decide)), ⟨(m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide)), (m.upC 44 1 [45, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 40] (by decide)), (m.upC 44 1 [45, 36] (by decide))⟩, ⟨(m.upC 44 1 [45, 60] (by decide)), ⟨(m.upC 44 1 [45, 12] (by decide)), (m.upC 44 1 [46, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [46, 36] (by decide)), (m.upC 44 1 [46, 60] (by decide))⟩, ⟨(m.upC 44 1 [46, 12] (by decide)), ⟨(m.upC 44 1 [40, 36] (by decide)), (m.upC 44 1 [40, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [40, 12] (by decide)), (m.upC 44 1 [36, 60] (by decide))⟩, ⟨(m.upC 44 1 [36, 12] (by decide)), ⟨(m.upC 44 1 [60, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))⟩⟩⟩⟩⟩
def trieLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725718605909) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766861)) (.fork (leaf 121510733389981) (.fork (leaf 139103053766813) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825364451407)) (.fork (leaf 52232909873183) (.fork (leaf 69825364451359) (leaf 123710025195735)))) (.fork (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (leaf 122610245099727) (.fork (leaf 140202699612375) (leaf 122610245099679))))))
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 37] (by decide))⟩, ⟨(m.upC 45 0 [44, 41, 61] (by decide)), ⟨(m.upC 45 1 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 13] (by decide)), ⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [44, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [44, 38, 14] (by decide)), ⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 38] (by decide)), ⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [44, 42, 38] (by decide)), ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩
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
def trieLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612367) (leaf 122610245034143)) (.fork (leaf 140202699612319) (.fork (leaf 1843297) (leaf 70925010280529)))) (.fork (.fork (leaf 53332287299617) (leaf 70925010280481)) (.fork (leaf 70925010214945) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)))) (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 123709890961569))))))
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 38, 62] (by decide)), (m.upC 46 1 [44, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 62, 14] (by decide)), ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 0 [43, 39, 15] (by decide)), (m.upC 47 0 [43, 63, 15] (by decide))⟩, ⟨(m.upC 47 0 [39, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 63] (by decide)), (m.upC 47 1 [45, 43, 15] (by decide))⟩⟩⟩⟩⟩
def trieLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 141302345441489)) (.fork (leaf 123709622460577) (.fork (leaf 141302345441441) (leaf 141302345375905)))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))))) (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 7718396003))))))
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), ⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩⟩⟩
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkLRRRLL m, linkLRRRLR m⟩
def trieLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 73148646198864834995962018)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 130307766132963) (leaf 134706081079523))) (.fork (leaf 130307497681061) (.fork (leaf 1892455) (leaf 65428391780451))))))
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [52, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩
def trieLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 65427854876743)) (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 127008828350631)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 132506789388457)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 1925227))))))
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩⟩⟩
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
def trieRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030211084387) (leaf 59930565173291)) (.fork (leaf 61030076801067) (.fork (leaf 67627146567723) (leaf 58830516477995)))) (.fork (.fork (leaf 131407546245347) (leaf 130307900334283)) (.fork (leaf 130307900334251) (.fork (leaf 138004750229731) (leaf 131407411962027))))) (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712141)) (.fork (leaf 68727060930637) (.fork (leaf 62129722466349) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 110016824881924623227781164) (leaf 139104127639725))))))
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 52 0 [53, 54, 48] (by decide)), (m.upC 52 0 [53, 48, 20] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 20] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [53, 54, 48] (by decide)), (m.upC 52 1 [53, 48, 36] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 20] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [52, 55, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 61, 37] (by decide)), ⟨(m.upC 53 0 [55, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩
def trieRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127393965)))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574799) (leaf 62129856700463)))) (.fork (.fork (leaf 69826438324303) (.fork (leaf 61030076637231) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422))))))
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), ⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 62] (by decide)), ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [52, 62, 38] (by decide)), ⟨(m.upC 54 0 [52, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRLLLLL m, linkRLLLLR m⟩
def trieRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110621361578709332567638062) (leaf 110621361578709332299202606)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735787) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485263)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762366017710)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 70926084202577))))))
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 54 1 [55, 52, 62] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [52, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [50, 62, 38] (by decide)), ⟨(m.upC 54 1 [50, 62, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 63] (by decide)), ⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 63, 39] (by decide))⟩⟩⟩⟩⟩
def trieRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 111225898279995991999184976)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 132507191877809) (.fork (leaf 132507057856721) (leaf 141303419347153)))) (.fork (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 141303419117745))) (.fork (leaf 9445818464107210014928) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))))
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), ⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 63] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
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
def trieRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 1990771) (.fork (leaf 65428794531939) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028083) (.fork (leaf 139104933028069) (leaf 139104933028021))))))
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 58, 48] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 48, 40] (by decide)), (m.upC 56 1 [57, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [48, 40, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 61] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩⟩⟩
def trieRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298276040563618513108) (leaf 9298276040563618513076)) (.fork (leaf 9298276040563618382004) (.fork (leaf 9150688575524852891828) (leaf 9298262528114529304756)))) (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 66528440377431) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213253971785714155574)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 2039929))))))
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), ⟨(m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 50, 42] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩⟩⟩⟩
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRLLRLL m, linkRLLRLR m⟩
def trieRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926621139061) (leaf 66528440393817)) (.fork (leaf 70926621139033) (.fork (leaf 70926621122649) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956283609) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 141303956185305) (leaf 141303956054201))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))) (.fork (.fork (leaf 9445854496202495295672) (leaf 69827377979483)) (.fork (leaf 140204713140443) (.fork (leaf 139105067229403) (leaf 139105067163867))))))
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 59 0 [58, 57, 63] (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 63, 43] (by decide)), ⟨(m.upC 59 0 [57, 63, 43] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [57, 43, 27] (by decide)), ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.upC 60 0 [61, 62, 44] (by decide))⟩, ⟨(m.upC 60 1 [61, 62, 44] (by decide)), ⟨(m.upC 60 1 [61, 56, 44] (by decide)), (m.upC 60 1 [61, 52, 44] (by decide))⟩⟩⟩⟩⟩
def trieRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067032763) (leaf 140204578660539)) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 70926889558125)))) (.fork (.fork (leaf 70926889558077) (leaf 70926889492541)) (.fork (leaf 68727329366077) (.fork (leaf 114852675792889672658419804) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224653533)) (.fork (leaf 139104664527069) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))) (.fork (leaf 2089087) (.fork (leaf 70927023792239) (leaf 70927023792191))))))
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 44, 28] (by decide)), (m.upC 60 1 [62, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [63, 57, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [63, 57, 29] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩, ⟨(m.upC 61 0 [57, 53, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 45] (by decide)), ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 58, 54] (by decide)), (m.upC 62 0 [63, 58, 30] (by decide))⟩⟩⟩⟩⟩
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
def trieRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023726655) (leaf 69826975227967)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 141304358887647) (leaf 141304358887615)))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897))))))
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨(m.upC 62 0 [63, 54, 30] (by decide)), (m.upC 62 0 [58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [63, 54, 46] (by decide)), (m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), ⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 55, 31] (by decide)), ⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩
def trieRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 116061638510497148659695680) (leaf 116061638510497148659564608))))) (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002337)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))))))
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [61, 55, 31] (by decide)), ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), ⟨(m.lowC 63 0 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 59, 55] (by decide)), ⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [61, 59, 55] (by decide)), ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRLRLLL m, linkRLRLLR m⟩
def trieRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303419248833)))) (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (leaf 3285391) (leaf 3318163)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3178765))))))
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 47] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 0 5 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 5 0 (by decide))⟩⟩⟩⟩⟩
def trieRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195149) (leaf 3244301)) (.fork (leaf 3260685) (.fork (leaf 3293453) (leaf 3326221)))) (.fork (.fork (leaf 3162383) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3260687) (leaf 3293455))))) (.fork (.fork (.fork (leaf 3326223) (leaf 3375377)) (.fork (leaf 3457297) (.fork (leaf 3522833) (leaf 3293463)))) (.fork (.fork (leaf 3326231) (.fork (leaf 3424537) (leaf 3522841))) (.fork (leaf 3359007) (.fork (leaf 3178785) (leaf 3277089))))))
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.bitC 5 1 (by decide)), (m.bitC 5 2 (by decide))⟩, ⟨(m.bitC 5 3 (by decide)), ⟨(m.bitC 5 4 (by decide)), (m.bitC 5 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩, ⟨(m.bitC 6 2 (by decide)), ⟨(m.bitC 6 3 (by decide)), (m.bitC 6 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), ⟨(m.bitC 7 5 (by decide)), (m.bitC 10 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 5 (by decide)), ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 5 (by decide))⟩⟩, ⟨(m.bitC 14 0 (by decide)), ⟨(m.bitC 15 0 (by decide)), (m.bitC 15 3 (by decide))⟩⟩⟩⟩⟩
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
def trieRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162411) (leaf 3195179)) (.fork (leaf 3244331) (.fork (leaf 3260715) (leaf 3309867)))) (.fork (.fork (leaf 3326251) (leaf 3178813)) (.fork (leaf 3195197) (.fork (leaf 3309885) (leaf 3326269))))) (.fork (.fork (.fork (leaf 3162431) (leaf 3211583)) (.fork (leaf 3244351) (.fork (leaf 3277119) (leaf 3326271)))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3506497) (.fork (leaf 3547567) (leaf 3178821))))))
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩, ⟨(m.bitC 20 2 (by decide)), ⟨(m.bitC 20 3 (by decide)), (m.bitC 20 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 5 (by decide)), (m.bitC 29 0 (by decide))⟩, ⟨(m.bitC 29 1 (by decide)), ⟨(m.bitC 29 4 (by decide)), (m.bitC 29 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 30 0 (by decide)), (m.bitC 30 1 (by decide))⟩, ⟨(m.bitC 30 2 (by decide)), ⟨(m.bitC 30 3 (by decide)), (m.bitC 30 5 (by decide))⟩⟩⟩, ⟨⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩, ⟨(m.bitC 31 4 (by decide)), ⟨(m.conC 11 (by decide)), (m.bitC 33 0 (by decide))⟩⟩⟩⟩⟩
def trieRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (.fork (leaf 3293509) (leaf 3342661)))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511))))) (.fork (.fork (.fork (leaf 3342663) (leaf 3359055)) (.fork (leaf 3490127) (.fork (leaf 3178833) (leaf 3211601)))) (.fork (.fork (leaf 3244369) (.fork (leaf 3293521) (leaf 3490133))) (.fork (leaf 3211609) (.fork (leaf 3293529) (leaf 3391835))))))
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.bitC 33 1 (by decide)), (m.bitC 33 2 (by decide))⟩, ⟨(m.bitC 33 3 (by decide)), ⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 (by decide)), (m.bitC 34 1 (by decide))⟩, ⟨(m.bitC 34 2 (by decide)), ⟨(m.bitC 34 3 (by decide)), (m.bitC 34 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 5 (by decide)), (m.bitC 38 0 (by decide))⟩, ⟨(m.bitC 38 4 (by decide)), ⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 2 (by decide)), ⟨(m.bitC 39 4 (by decide)), (m.bitC 41 4 (by decide))⟩⟩, ⟨(m.bitC 43 1 (by decide)), ⟨(m.bitC 43 4 (by decide)), (m.bitC 44 1 (by decide))⟩⟩⟩⟩⟩
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRLRRLL m, linkRLRRLR m⟩
def trieRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761)))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3162467) (leaf 3195235))))) (.fork (.fork (.fork (leaf 3228003) (leaf 3260771)) (.fork (leaf 3309923) (.fork (leaf 3342691) (leaf 3178861)))) (.fork (.fork (leaf 3195245) (.fork (leaf 3244397) (leaf 3309933))) (.fork (leaf 3342701) (.fork (leaf 3162479) (leaf 3211631))))))
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.conC 4 (by decide)), (m.bitC 47 0 (by decide))⟩, ⟨(m.bitC 47 1 (by decide)), ⟨(m.bitC 47 2 (by decide)), (m.bitC 47 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 47 5 (by decide)), ⟨(m.bitC 48 0 (by decide)), (m.bitC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 2 (by decide)), (m.bitC 48 3 (by decide))⟩, ⟨(m.bitC 48 4 (by decide)), ⟨(m.bitC 48 5 (by decide)), (m.bitC 53 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 (by decide)), ⟨(m.bitC 53 2 (by decide)), (m.bitC 53 4 (by decide))⟩⟩, ⟨(m.bitC 53 5 (by decide)), ⟨(m.bitC 54 0 (by decide)), (m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩
def trieRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3375473) (leaf 3457393)))) (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3178869) (.fork (leaf 3195253) (leaf 3228021))))) (.fork (.fork (.fork (leaf 3277173) (leaf 3309941)) (.fork (leaf 3162487) (.fork (leaf 3211639) (leaf 3228023)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3277175) (leaf 3309943))) (.fork (leaf 3342711) (.fork (leaf 3375481) (leaf 3424633))))))
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.bitC 54 2 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 54 4 (by decide)), ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), (m.bitC 55 4 (by decide))⟩, ⟨(m.bitC 57 0 (by decide)), ⟨(m.bitC 57 1 (by decide)), (m.bitC 57 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 3 (by decide)), (m.bitC 57 4 (by decide))⟩, ⟨(m.bitC 58 0 (by decide)), ⟨(m.bitC 58 1 (by decide)), (m.bitC 58 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 2 (by decide)), ⟨(m.bitC 58 3 (by decide)), (m.bitC 58 4 (by decide))⟩⟩, ⟨(m.bitC 58 5 (by decide)), ⟨(m.bitC 59 0 (by decide)), (m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩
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
def trieRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3506553)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3416479)))) (.fork (.fork (leaf 3441021) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3178881) (leaf 3244417))))) (.fork (.fork (.fork (leaf 1116999919636250640) (leaf 954852741401444376)) (.fork (leaf 954870333587488792) (.fork (leaf 864785690750451747) (leaf 864785697394393132)))) (.fork (.fork (leaf 864785690951942188) (leaf 878307491996762156)) (.fork (leaf 1135012667535654947) (.fork (leaf 1135012670153392192) (leaf 1135012667535679552))))))
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)), (m.bitC 59 4 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.conC 1 (by decide)), (m.conC 7 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 2 (by decide)), (m.bitC 62 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), ⟨(m.bitC 63 0 (by decide)), (m.bitC 63 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 59] [32] 0 1 (by decide)), (m.poolC true [11, 41] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [11, 41] [32] 0 1 (by decide)), ⟨(m.poolC true [21, 31] [16] 0 0 (by decide)), (m.poolC true [21, 31] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 31] [32] 0 0 (by decide)), (m.poolC true [21, 31] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [31, 61] [16] 0 0 (by decide)), ⟨(m.poolC true [31, 61] [16] 1 0 (by decide)), (m.poolC true [31, 61] [32] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1135014321366990912) (leaf 918844286085726280)) (.fork (leaf 918844288233209928) (.fork (leaf 927851479636181027) (leaf 954873083104755784)))) (.fork (.fork (leaf 954873085252239432) (leaf 1080976068271767587)) (.fork (leaf 1080976071694614604) (.fork (leaf 1080976073842098252) (leaf 1117004868713644108))))) (.fork (.fork (.fork (leaf 1117004870861127756) (leaf 1135019269370642508)) (.fork (leaf 1080980469741125716) (.fork (leaf 1080980471888609364) (leaf 7600743184681767469072)))) (.fork (.fork (leaf 7895891089861657165840) (.fork (leaf 8855121781696298680336) (leaf 6346382602065745772560))) (.fork (leaf 9297861653864642740240) (.fork (leaf 6420178585559972954128) (leaf 7084261372214724771856))))))
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.poolC true [31, 61] [32] 0 1 (by decide)), (m.poolC true [35, 37] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [35, 37] [32] 0 1 (by decide)), ⟨(m.poolC true [35, 38] [16] 0 0 (by decide)), (m.poolC true [35, 41] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 41] [32] 0 1 (by decide)), (m.poolC true [37, 55] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 55] [16] 1 0 (by decide)), ⟨(m.poolC true [37, 55] [32] 0 1 (by decide)), (m.poolC true [37, 59] [16] 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [37, 59] [32] 0 1 (by decide)), (m.poolC true [37, 61] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [41, 55] [16] 1 0 (by decide)), ⟨(m.poolC true [41, 55] [32] 0 1 (by decide)), (m.poolC true [7, 11, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 11, 42] [] 0 0 (by decide)), ⟨(m.poolC true [7, 11, 55] [] 0 0 (by decide)), (m.poolC true [7, 13, 21] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 13, 61] [] 0 0 (by decide)), ⟨(m.poolC true [7, 14, 22] [] 0 0 (by decide)), (m.poolC true [7, 14, 31] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRRLLLL m, linkRRLLLR m⟩
def trieRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7895918111459421437968) (leaf 6420241635954756255760)) (.fork (leaf 6862963493724590800912) (.fork (leaf 7084324422609508073488) (leaf 7527046280379342618640)))) (.fork (.fork (leaf 8855211853688846254096) (leaf 9371720687753653223440)) (.fork (leaf 7084333429808762830864) (.fork (leaf 7527055287578597376016) (leaf 8855220860888101011472))))) (.fork (.fork (.fork (leaf 9150368766067990708240) (leaf 9371729694952907980816)) (.fork (leaf 7379535378184181071888) (.fork (leaf 7379562399781945344016) (leaf 7527136352371890192400)))) (.fork (.fork (leaf 7600923328666862616592) (leaf 7822284257551779889168)) (.fork (leaf 7896071233846752313360) (.fork (leaf 8265006115321614434320) (leaf 8855301925681393827856))))))
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 14, 42] [] 0 0 (by decide)), (m.poolC true [7, 21, 22] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 28] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 31] [] 0 0 (by decide)), (m.poolC true [7, 21, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 21, 55] [] 0 0 (by decide)), (m.poolC true [7, 21, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 31] [] 0 0 (by decide)), ⟨(m.poolC true [7, 22, 37] [] 0 0 (by decide)), (m.poolC true [7, 22, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 22, 59] [] 0 0 (by decide)), (m.poolC true [7, 22, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 28, 35] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 35] [] 0 0 (by decide)), (m.poolC true [7, 31, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 31, 38] [] 0 0 (by decide)), (m.poolC true [7, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 42] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 47] [] 0 0 (by decide)), (m.poolC true [7, 31, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298023783451228373008) (leaf 9371810759746200797200)) (.fork (leaf 7527172381168909221904) (.fork (leaf 8265042144118633463824) (leaf 8265060158517142978576)))) (.fork (.fork (leaf 8855355968876922372112) (leaf 9150503874056812068880)) (.fork (leaf 7896134284241535614992) (.fork (leaf 9150512881256066826256) (leaf 9150539902853831098384))))) (.fork (.fork (.fork (leaf 9371900831738748370960) (leaf 8265105194513416765456)) (.fork (leaf 8855401004873196158992) (.fork (leaf 9150548910053085855760) (leaf 8855446040869469945872)))) (.fork (.fork (leaf 9298167898639304491024) (.fork (leaf 9371954874934276915216) (leaf 9150666003643397701648))) (.fork (leaf 9298239956233342550032) (.fork (leaf 9372026932528314974224) (leaf 9298275985030361579536))))))
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 31, 61] [] 0 0 (by decide)), (m.poolC true [7, 31, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 35, 37] [] 0 0 (by decide)), ⟨(m.poolC true [7, 35, 47] [] 0 0 (by decide)), (m.poolC true [7, 37, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 37, 55] [] 0 0 (by decide)), (m.poolC true [7, 37, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 38, 42] [] 0 0 (by decide)), ⟨(m.poolC true [7, 38, 59] [] 0 0 (by decide)), (m.poolC true [7, 41, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 41, 62] [] 0 0 (by decide)), (m.poolC true [7, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 42, 59] [] 0 0 (by decide)), (m.poolC true [7, 47, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 47, 61] [] 0 0 (by decide)), ⟨(m.poolC true [7, 47, 62] [] 0 0 (by decide)), (m.poolC true [7, 55, 59] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [7, 55, 62] [] 0 0 (by decide)), (m.poolC true [7, 59, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def trieRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372062961325334003728) (leaf 7895909108658213191704)) (.fork (leaf 7895918115857467949080) (.fork (leaf 7084324427007554584600) (leaf 8264916047727113371672)))) (.fork (.fork (leaf 8855220865286147522584) (leaf 9298023787849274884120)) (.fork (leaf 7600959361861928157208) (.fork (leaf 7822320290746845429784) (leaf 8855337958876459368472))))) (.fork (.fork (.fork (leaf 8265060162915189489688) (leaf 8855355973274968883224)) (.fork (leaf 9150503878454858579992) (.fork (leaf 9371864807339775852568) (leaf 7896134288639582126104)))) (.fork (.fork (leaf 8265096191712208519192) (leaf 8855392002071987912728)) (.fork (leaf 9150539907251877609496) (.fork (leaf 9371900836136794882072) (leaf 8855401009271242670104))))))
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 59, 62] [] 0 0 (by decide)), (m.poolC true [11, 13, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 14, 42] [] 0 0 (by decide)), ⟨(m.poolC true [11, 21, 31] [] 0 0 (by decide)), (m.poolC true [11, 21, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 22, 55] [] 0 0 (by decide)), (m.poolC true [11, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 35, 38] [] 0 0 (by decide)), ⟨(m.poolC true [11, 35, 41] [] 0 0 (by decide)), (m.poolC true [11, 35, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 37, 47] [] 0 0 (by decide)), (m.poolC true [11, 37, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 37, 59] [] 0 0 (by decide)), ⟨(m.poolC true [11, 37, 62] [] 0 0 (by decide)), (m.poolC true [11, 38, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 41, 47] [] 0 0 (by decide)), (m.poolC true [11, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 41, 59] [] 0 0 (by decide)), ⟨(m.poolC true [11, 41, 62] [] 0 0 (by decide)), (m.poolC true [11, 42, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150548914451132366872) (leaf 9298239960631389061144)) (.fork (leaf 9372026936926361485336) (.fork (leaf 7084261378811794538524) (leaf 7084324429206577840156)))) (.fork (.fork (leaf 7822230220953321111580) (leaf 7822257242551085383708)) (.fork (leaf 8265006121918684200988) (.fork (leaf 9298023790048298139676) (leaf 9371810766343270563868))))) (.fork (.fork (.fork (leaf 9150503880653881835548) (leaf 8855392004271011168284)) (.fork (leaf 9150539909450900865052) (.fork (leaf 9371900838335818137628) (leaf 9150548916650155622428)))) (.fork (.fork (leaf 6420241643651337650206) (.fork (leaf 7084324430306089467934) (leaf 8855220868584682405918))) (.fork (leaf 9371729702649489375262) (.fork (leaf 7822230222052832739358) (leaf 7896026205547059920926))))))
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.poolC true [11, 42, 59] [] 0 0 (by decide)), (m.poolC true [11, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [13, 14, 31] [] 0 0 (by decide)), (m.poolC true [13, 21, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [13, 25, 41] [] 0 0 (by decide)), (m.poolC true [13, 28, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [13, 31, 61] [] 0 0 (by decide)), (m.poolC true [13, 31, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 37, 59] [] 0 0 (by decide)), (m.poolC true [13, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 41, 59] [] 0 0 (by decide)), ⟨(m.poolC true [13, 41, 62] [] 0 0 (by decide)), (m.poolC true [13, 42, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 21, 22] [] 0 0 (by decide)), ⟨(m.poolC true [14, 21, 31] [] 0 0 (by decide)), (m.poolC true [14, 22, 55] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [14, 22, 62] [] 0 0 (by decide)), ⟨(m.poolC true [14, 25, 41] [] 0 0 (by decide)), (m.poolC true [14, 26, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRRLRLL m, linkRRLRLR m⟩
def trieRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527136360068471586846) (leaf 7822284265248361283614)) (.fork (leaf 8265006123018195828766) (.fork (leaf 8855301933377975222302) (leaf 9150449838557864919070)))) (.fork (.fork (leaf 9298023791147809767454) (leaf 9371810767442782191646)) (.fork (leaf 7822320294045380313118) (.fork (leaf 8265042151815214858270) (leaf 8265060166213724373022))))) (.fork (.fork (.fork (leaf 8855355976573503766558) (leaf 9150503881753393463326)) (.fork (leaf 9371864810638310735902) (.fork (leaf 7896161313535881281566) (leaf 8265096195010743402526)))) (.fork (.fork (leaf 8855392005370522796062) (leaf 9150539910550412492830)) (.fork (leaf 9150548917749667250206) (.fork (leaf 9298239963929923944478) (leaf 6862972516317008347180))))))
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.poolC true [14, 31, 37] [] 0 0 (by decide)), (m.poolC true [14, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [14, 31, 55] [] 0 0 (by decide)), (m.poolC true [14, 31, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 31, 61] [] 0 0 (by decide)), (m.poolC true [14, 31, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 35, 41] [] 0 0 (by decide)), ⟨(m.poolC true [14, 35, 47] [] 0 0 (by decide)), (m.poolC true [14, 37, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 37, 55] [] 0 0 (by decide)), (m.poolC true [14, 37, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 37, 62] [] 0 0 (by decide)), ⟨(m.poolC true [14, 41, 42] [] 0 0 (by decide)), (m.poolC true [14, 41, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 41, 55] [] 0 0 (by decide)), (m.poolC true [14, 41, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 42, 59] [] 0 0 (by decide)), ⟨(m.poolC true [14, 55, 61] [] 0 0 (by decide)), (m.poolC true [21, 22, 28] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084333445201925619756) (leaf 7527055302971760164908)) (.fork (leaf 7600842279266732589100) (.fork (leaf 8855220876281263800364) (leaf 9297942734051098345516)))) (.fork (.fork (leaf 9371729710346070769708) (leaf 7084360466799689891884)) (.fork (leaf 7084369473998944649260) (.fork (leaf 7084387488397454164012) (leaf 7379562415175108132908))))) (.fork (.fork (.fork (leaf 7527136367765052981292) (leaf 7600923344060025405484)) (.fork (leaf 7822284272944942678060) (.fork (leaf 7896071249239915102252) (leaf 8265006130714777223212)))) (.fork (.fork (leaf 8855301941074556616748) (.fork (leaf 9150449846254446313516) (leaf 9298023798844391161900))) (.fork (leaf 9371810775139363586092) (.fork (leaf 7600959372857044434988) (leaf 8265042159511796252716))))))
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.poolC true [21, 22, 31] [] 0 0 (by decide)), (m.poolC true [21, 22, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 38] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 55] [] 0 0 (by decide)), (m.poolC true [21, 22, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 22, 62] [] 0 0 (by decide)), (m.poolC true [21, 25, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 26, 31] [] 0 0 (by decide)), ⟨(m.poolC true [21, 28, 31] [] 0 0 (by decide)), (m.poolC true [21, 31, 35] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 31, 37] [] 0 0 (by decide)), (m.poolC true [21, 31, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 41] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 42] [] 0 0 (by decide)), (m.poolC true [21, 31, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 31, 55] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 59] [] 0 0 (by decide)), (m.poolC true [21, 31, 61] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [21, 31, 62] [] 0 0 (by decide)), ⟨(m.poolC true [21, 35, 38] [] 0 0 (by decide)), (m.poolC true [21, 35, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def trieRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855337969871575646252) (leaf 7600977387255553949740)) (.fork (leaf 8265060173910305767468) (.fork (leaf 8855355984270085161004) (leaf 7896134299634698403884)))) (.fork (.fork (leaf 8265069181109560524844) (leaf 8855364991469339918380)) (.fork (leaf 8855446056262632734764) (.fork (leaf 9372026947921477763116) (leaf 7084387489496965791790))))) (.fork (.fork (.fork (leaf 7527136368864564609070) (leaf 8265006131814288850990)) (.fork (leaf 8855301942174068244526) (.fork (leaf 9150449847353957941294) (leaf 9298023799943902789678)))) (.fork (.fork (leaf 9371810776238875213870) (leaf 8855355985369596788782)) (.fork (leaf 9150512897748741242926) (.fork (leaf 9371873826633658515502) (leaf 8855392014166615818286))))))
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨(m.poolC true [21, 35, 55] [] 0 0 (by decide)), (m.poolC true [21, 37, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 37, 47] [] 0 0 (by decide)), ⟨(m.poolC true [21, 37, 55] [] 0 0 (by decide)), (m.poolC true [21, 38, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 38, 47] [] 0 0 (by decide)), (m.poolC true [21, 38, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [21, 55, 62] [] 0 0 (by decide)), (m.poolC true [22, 28, 31] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 31, 37] [] 0 0 (by decide)), (m.poolC true [22, 31, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 55] [] 0 0 (by decide)), ⟨(m.poolC true [22, 31, 59] [] 0 0 (by decide)), (m.poolC true [22, 31, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 31, 62] [] 0 0 (by decide)), (m.poolC true [22, 37, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 38, 59] [] 0 0 (by decide)), ⟨(m.poolC true [22, 38, 62] [] 0 0 (by decide)), (m.poolC true [22, 41, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855446057362144362542) (leaf 9371954891426951331886)) (.fork (leaf 9298239972726016966702) (.fork (leaf 9372026949020989390894) (leaf 9372062977818008420398)))) (.fork (.fork (leaf 9372080992216517935150) (leaf 7822257255745224917044)) (.fork (leaf 7896071253637961613364) (.fork (leaf 9298023803242437673012) (leaf 9371810779537410097204))))) (.fork (.fork (.fork (leaf 7822320306140008218676) (leaf 8265060178308352278580)) (.fork (leaf 8855355988668131672116) (.fork (leaf 7896134304032744914996) (leaf 8265096207105371308084)))) (.fork (.fork (leaf 8855392017465150701620) (.fork (leaf 9371900851529957670964) (leaf 8265105214304626065460))) (.fork (leaf 8855401024664405458996) (.fork (leaf 7896071254737473241142) (leaf 9150449851752004452406))))))
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [22, 47, 55] [] 0 0 (by decide)), (m.poolC true [22, 47, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [22, 55, 62] [] 0 0 (by decide)), (m.poolC true [22, 59, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 61, 62] [] 0 0 (by decide)), (m.poolC true [25, 28, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 31, 42] [] 0 0 (by decide)), ⟨(m.poolC true [25, 31, 61] [] 0 0 (by decide)), (m.poolC true [25, 31, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 35, 41] [] 0 0 (by decide)), (m.poolC true [25, 37, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [25, 38, 42] [] 0 0 (by decide)), (m.poolC true [25, 41, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [25, 41, 55] [] 0 0 (by decide)), ⟨(m.poolC true [25, 41, 62] [] 0 0 (by decide)), (m.poolC true [25, 42, 47] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [25, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [26, 31, 42] [] 0 0 (by decide)), (m.poolC true [26, 31, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRRRLLL m, linkRRRLLR m⟩
def trieRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810780636921724982) (leaf 8265060179407863906358)) (.fork (leaf 9150503894947532996662) (.fork (leaf 7896134305132256542774) (leaf 7896161326730020814902)))) (.fork (.fork (leaf 9150539923744552026166) (leaf 9371900852629469298742)) (.fork (leaf 9298239977124063477814) (.fork (leaf 7896071256936496496698) (leaf 8265006138411358617658))))) (.fork (.fork (.fork (leaf 8855301948771138011194) (leaf 9298023806540972556346)) (.fork (leaf 9371810782835944980538) (.fork (leaf 7822320309438543102010) (leaf 8265042167208377647162)))) (.fork (.fork (leaf 8855337977568157040698) (leaf 8265060181606887161914)) (.fork (leaf 8855355991966666555450) (.fork (leaf 9150503897146556252218) (leaf 7896134307331279798330))))))
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [26, 31, 62] [] 0 0 (by decide)), (m.poolC true [26, 37, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 37, 59] [] 0 0 (by decide)), ⟨(m.poolC true [26, 38, 42] [] 0 0 (by decide)), (m.poolC true [26, 41, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [26, 41, 59] [] 0 0 (by decide)), (m.poolC true [26, 41, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [28, 31, 42] [] 0 0 (by decide)), (m.poolC true [28, 31, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [28, 31, 55] [] 0 0 (by decide)), (m.poolC true [28, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 31, 62] [] 0 0 (by decide)), ⟨(m.poolC true [28, 35, 41] [] 0 0 (by decide)), (m.poolC true [28, 35, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [28, 35, 55] [] 0 0 (by decide)), (m.poolC true [28, 37, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [28, 37, 59] [] 0 0 (by decide)), (m.poolC true [28, 38, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265096210403906191418) (leaf 8855392020763685584954)) (.fork (leaf 9150539925943575281722) (.fork (leaf 9371900854828492554298) (leaf 9298276008120105762874)))) (.fork (.fork (leaf 7527172407557188288576) (leaf 8265042170506912530496)) (.fork (leaf 8855337980866691924032) (.fork (leaf 9298059838636526469184) (leaf 8265060184905422045248))))) (.fork (.fork (.fork (leaf 8855355995265201438784) (leaf 9298077853035035983936)) (.fork (leaf 9371864829330008408128) (.fork (leaf 7822347334334842257472) (leaf 7896134310629814681664)))) (.fork (.fork (leaf 8265069192104676802624) (.fork (leaf 8855365002464456196160) (leaf 9150512907644345892928))) (.fork (leaf 9298086860234290741312) (.fork (leaf 9371873836529263165504) (leaf 7896161332227578953792))))))
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [28, 41, 47] [] 0 0 (by decide)), (m.poolC true [28, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 41, 59] [] 0 0 (by decide)), ⟨(m.poolC true [28, 41, 62] [] 0 0 (by decide)), (m.poolC true [28, 59, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 35, 37] [] 0 0 (by decide)), (m.poolC true [31, 35, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 35, 55] [] 0 0 (by decide)), ⟨(m.poolC true [31, 35, 61] [] 0 0 (by decide)), (m.poolC true [31, 37, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 37, 55] [] 0 0 (by decide)), (m.poolC true [31, 37, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 37, 62] [] 0 0 (by decide)), ⟨(m.poolC true [31, 38, 41] [] 0 0 (by decide)), (m.poolC true [31, 38, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 38, 47] [] 0 0 (by decide)), ⟨(m.poolC true [31, 38, 55] [] 0 0 (by decide)), (m.poolC true [31, 38, 59] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [31, 38, 61] [] 0 0 (by decide)), ⟨(m.poolC true [31, 38, 62] [] 0 0 (by decide)), (m.poolC true [31, 41, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def trieRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298113881832055013440) (leaf 9371900858127027437632)) (.fork (leaf 8265105220901695832128) (.fork (leaf 8855401031261475225664) (leaf 9150548936441364922432)))) (.fork (.fork (leaf 8855446067257749012544) (leaf 9298167925027583557696)) (.fork (leaf 9371954901322555981888) (.fork (leaf 9298239982621621616704) (leaf 9372026958916594040896))))) (.fork (.fork (.fork (leaf 9298276011418640646208) (leaf 9372062987713613070400)) (.fork (leaf 9372081002112122585152) (.fork (leaf 7896125307828606435400) (leaf 8265060189303468556360)))) (.fork (.fork (leaf 8855355999663247949896) (leaf 9150503904843137646664)) (.fork (leaf 9298077857433082495048) (.fork (leaf 9371864833728054919240) (leaf 9371873840927309676616))))))
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨(m.poolC true [31, 41, 61] [] 0 0 (by decide)), (m.poolC true [31, 41, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 42, 47] [] 0 0 (by decide)), ⟨(m.poolC true [31, 42, 55] [] 0 0 (by decide)), (m.poolC true [31, 42, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 47, 55] [] 0 0 (by decide)), (m.poolC true [31, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 47, 62] [] 0 0 (by decide)), ⟨(m.poolC true [31, 55, 61] [] 0 0 (by decide)), (m.poolC true [31, 55, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 59, 61] [] 0 0 (by decide)), (m.poolC true [31, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 61, 62] [] 0 0 (by decide)), ⟨(m.poolC true [35, 37, 42] [] 0 0 (by decide)), (m.poolC true [35, 37, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 37, 55] [] 0 0 (by decide)), (m.poolC true [35, 37, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 37, 61] [] 0 0 (by decide)), ⟨(m.poolC true [35, 37, 62] [] 0 0 (by decide)), (m.poolC true [35, 38, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265096218100487585864) (leaf 8855392028460266979400)) (.fork (leaf 9150539933640156676168) (.fork (leaf 9371900862525073948744) (leaf 8265105225299742343240)))) (.fork (.fork (leaf 9150548940839411433544) (leaf 8855446071655795523656)) (.fork (leaf 9371954905720602493000) (.fork (leaf 9298276015816687157320) (leaf 9372062992111659581512))))) (.fork (.fork (.fork (leaf 7896134317226884448332) (leaf 8855365009061525962828)) (.fork (leaf 8265096220299510841420) (.fork (leaf 8855392030659290234956) (leaf 9150539935839179931724)))) (.fork (.fork (leaf 9371900864724097204300) (.fork (leaf 8855401037858544992332) (leaf 9371909871923351961676))) (.fork (leaf 8855446073854818779212) (.fork (leaf 9150593979034708475980) (leaf 9371954907919625748556))))))
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [35, 41, 47] [] 0 0 (by decide)), (m.poolC true [35, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 41, 59] [] 0 0 (by decide)), ⟨(m.poolC true [35, 41, 62] [] 0 0 (by decide)), (m.poolC true [35, 42, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 42, 59] [] 0 0 (by decide)), (m.poolC true [35, 47, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 47, 62] [] 0 0 (by decide)), ⟨(m.poolC true [35, 59, 61] [] 0 0 (by decide)), (m.poolC true [35, 59, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [37, 38, 42] [] 0 0 (by decide)), (m.poolC true [37, 38, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 41, 47] [] 0 0 (by decide)), ⟨(m.poolC true [37, 41, 55] [] 0 0 (by decide)), (m.poolC true [37, 41, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [37, 41, 62] [] 0 0 (by decide)), ⟨(m.poolC true [37, 42, 55] [] 0 0 (by decide)), (m.poolC true [37, 42, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [37, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [37, 47, 59] [] 0 0 (by decide)), (m.poolC true [37, 47, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRRRRLL m, linkRRRRLR m⟩
def trieRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150666036628746534988) (leaf 9372026965513663807564)) (.fork (leaf 9298276018015710412876) (.fork (leaf 9372062994310682837068) (leaf 7896161339924160348238)))) (.fork (.fork (leaf 8855392031758801862734) (leaf 9150539936938691559502)) (.fork (leaf 9371900865823608832078) (.fork (leaf 8265105228598277226574) (leaf 8855401038958056620110))))) (.fork (.fork (.fork (leaf 9298122896727891165262) (leaf 9371909873022863589454)) (.fork (leaf 9371954909019137376334) (.fork (leaf 9298239990318203011150) (leaf 9372026966613175435342)))) (.fork (.fork (leaf 8265105231896812109908) (.fork (leaf 8855401042256591503444) (leaf 8855446078252865290324))) (.fork (leaf 9150593983432754987092) (.fork (leaf 9371954912317672259668) (leaf 9150666041026793046100))))))
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [37, 55, 59] [] 0 0 (by decide)), (m.poolC true [37, 55, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 59, 61] [] 0 0 (by decide)), ⟨(m.poolC true [37, 59, 62] [] 0 0 (by decide)), (m.poolC true [38, 41, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [38, 41, 55] [] 0 0 (by decide)), (m.poolC true [38, 41, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 41, 62] [] 0 0 (by decide)), ⟨(m.poolC true [38, 42, 47] [] 0 0 (by decide)), (m.poolC true [38, 42, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [38, 42, 61] [] 0 0 (by decide)), (m.poolC true [38, 42, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 47, 62] [] 0 0 (by decide)), ⟨(m.poolC true [38, 55, 61] [] 0 0 (by decide)), (m.poolC true [38, 55, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [41, 42, 47] [] 0 0 (by decide)), ⟨(m.poolC true [41, 42, 55] [] 0 0 (by decide)), (m.poolC true [41, 47, 55] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [41, 47, 59] [] 0 0 (by decide)), ⟨(m.poolC true [41, 47, 62] [] 0 0 (by decide)), (m.poolC true [41, 55, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372026969911710318676) (leaf 9372062998708729348180)) (.fork (leaf 8855446079352376918102) (.fork (leaf 9298167937122211463254) (leaf 9298239994716249522262)))) (.fork (.fork (leaf 9372026976508780085344) (leaf 9298276029010826690656)) (.fork (leaf 9298276037806919712880) (.fork (leaf 9372081028500401651824) (leaf 1163278))))) (.fork (.fork (.fork (leaf 1212436) (leaf 1310752)) (.fork (leaf 1392682) (.fork (leaf 1458226) (leaf 1556542)))) (.fork (.fork (leaf 1704016) (.fork (leaf 1769560) (leaf 1933420))) (.fork (leaf 1949806) (.fork (leaf 1998964) (leaf 2097280))))))
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [41, 55, 62] [] 0 0 (by decide)), (m.poolC true [41, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [42, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [42, 47, 61] [] 0 0 (by decide)), (m.poolC true [42, 55, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [47, 55, 62] [] 0 0 (by decide)), (m.poolC true [47, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [55, 59, 61] [] 0 0 (by decide)), ⟨(m.poolC true [55, 61, 62] [] 0 0 (by decide)), (m.poolC false [6] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [9] [] 0 0 (by decide)), (m.poolC false [15] [] 0 0 (by decide))⟩, ⟨(m.poolC false [20] [] 0 0 (by decide)), ⟨(m.poolC false [24] [] 0 0 (by decide)), (m.poolC false [30] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [39] [] 0 0 (by decide)), ⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [53] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC false [54] [] 0 0 (by decide)), ⟨(m.poolC false [57] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128, 5100441602, 2953023492, 5100507141, 9395474438, 9395605512, 9395867657, 17985802250, 2555188035206958122131335024651, 36243148812, 37316890637, 39464374286, 43759341583, 52349276176, 37316956177, 39464439826, 52349341716, 39464570901, 52349472790, 43759800343, 52349734936, 234555518615963271040208921, 151736094461978, 327691245096987, 362878838411292, 50581561643037, 156134677909534, 156136825393183, 314497105629216, 32988838858785, 94561490014242, 94562026885155, 340886995439652, 376071367528485, 446440111706150, 376074588753959, 446447627898920, 182525104853033, 393666775060525, 15302430772, 28187332661, 28186021942, 44834132023, 47518552120, 49666035769, 44833214522, 47518486587, 49665970236, 44296343613, 62550872126, 49666363455, 47517569088, 62551265345, 49665052738, 62551527491, 62549954628, 280497946928769688548937797, 107764756549702, 248507077791815, 248502781775944, 389274098110537, 424459007135818, 389274097193035, 530012123402316, 424459007070285, 389273560322126, 530012123336783, 424459006152784, 530016418435153, 530012122419282, 142951814238291, 125358553469012, 266097115566165, 424461154881622, 547606457192535, 424461154816088, 547606457127001, 547608604741722, 25504419934, 24966959199, 33020612704, 3426765531565534634112317198433, 59868352610, 59331154019, 59330891876, 67384545381, 59329319014, 59868024935, 59867762792, 67384610921, 59866189930, 56646537323, 67384217708, 56644964461, 67383955566, 54497480815, 67382382704, 302264220284761723038929009, 213330223075442, 213330222813299, 274902874230900, 494839563456629, 556413288878198, 494839561883767, 556412214612088, 486039173894265, 556412213039226, 213330759749755, 279301994811516, 279301457416317, 279301455843455, 494840100655232, 494840100393089, 560811335454850, 494840098820227, 490439906398340, 560810798321797, 490439904825478, 560810798059655, 490437757341832, 560810796486793, 27652165770, 28725907595, 30873391244, 27114180749, 27113132174, 28725973135, 30873587857, 28724793490, 28723744915, 3505984024444309669313946652820, 62016098453, 63089840278, 65237323927, 63089905816, 65237389465, 62014984346, 65237520539, 63088726172, 292594584795459331124433053, 257314983678110, 239720649101471, 257312835145888, 521231064535201, 538824324321442, 521229988696227, 261713567125668, 244119232549029, 261711418593446, 525629111111847, 543222907769000, 525628573192361, 525628572143786, 508027796164779, 248517816914092, 266112150573229, 248517815996590, 266110002041007, 530027157622960, 547619343667377, 512434433724594, 530027157557427, 512433896853684, 547621491216565, 530027156639926, 547619342684343, 244120844341432, 239722258862265, 244120305373370, 270508584439995, 235315622416572, 525630184984765, 521231600554174, 552019000922304, 525629646016705, 261715178131650, 552020611797187, 538825934344388, 538825933295813, 552020072829126, 534419296850119, 279309511921864, 560818852565193, 556420268921034, 556420268658891, 556420267086028, 560818313597133, 552020073091278, 324003336069812545592398032, 394124871142814690421444818, 3624840776063411265823424483540, 360276276088938206203384026, 296222541981125046874837212, 4413855304053756129, 47815924366840888201446, 54980145090791, 160535408840936, 318895152140521, 442040454451434, 442040454385899, 442042602000620, 349686847082734, 345288263176431, 411259498238192, 349686309687537, 411260035109106, 11543875827, 44297195764, 44834066677, 45907808502, 48055292151, 398069653999864, 380475319423225, 384873902870778, 402466088915195, 508023501197564, 18524246269, 19061117182, 56646275327, 173743509180672, 455252849824001, 450854264344834, 516826037850371, 455252310855940, 191337842970885, 534420371640582, 394124871142814690421739783, 394127379954051910449205513, 452156853015887138560610571, 336094070185633119392731405, 336094070185633119123902735, 516816371061008, 25800502704165531526938656221630738, 4630230437648011539, 34535746049770661581080, 310730095529271242918334747, 109798920476, 1079570767099259276810846015777, 282916093679866526156788002, 25638243434589873081243650963673380, 21905804651392263586285934392578341, 310731423748850355696341288, 4630195255420916009, 304685909243114665285390634, 282914322756406653020868909, 107653337390, 100674015535, 3238603484987180466337155322160, 310731423694782967957623089, 224887064150640360269877554, 291381820521664366560678196, 90473468213, 74445043937909463438844556570116952375, 109798592824, 30343762465062882207128401290662201, 310731128582974769842229563, 35126348166483927306557, 4630124879697416510, 105504936255, 104967147842, 80271085891, 22555218102154975379804843686433092, 4269792922063671621, 108725244230, 286543609098567353704354122, 104431194443, 80271020364, 34978467907539690819917, 108725506382, 3892221316701348315082473410896, 31885126557318233953961231252525394, 4341925277524824403, 3961560467929842546878243869013, 109799248214, 4630230445700157783, 98524696921, 106579595610, 87787278683, 3238588975958667529935735820638, 104430276960, 4341995663449788769, 234558027427200491067674978, 302264220284744116625576292, 104432111973, 98526531942, 307103760846306325154500967, 307102579966384845667209576, 307104351142116683860152681, 108191781226, 3624822641880590838839899525485, 27260836193215470459009814088651118, 1990839720690510475830170521968, 4305826111223566705, 108725178738, 97987760499, 9493247306380592208505414705647993, 30403369086298324701563, 3624840776063537419394381975933, 288958951331945668921430402, 3704060476982382040746234155395, 28189849836450980663686, 29532416551224362213075976638009735, 29532466068825933628286972602978696, 309518217960349259887186313, 34535439789593975918987, 107652419980, 360275980904997632761565584, 100673950098, 3441099801617240467, 37783273856428839276949, 309521760167592162867515798, 327693926732183, 36159978269180303151512, 4287710549592543641, 37783417989211248923035, 43756622236, 2426655065237541977100422648223, 37635771858063805026725, 309522645232970145708020134, 109799903655, 307102580146612414583345576, 107651502505, 109798986154, 106581103019, 4630261197396971948, 92620886446, 302264220284744124678640048, 20447125249741073805923780265382321, 20852743725208092383191436968202675, 20609027950267109417615259238306229, 3477190172362084790, 309513494981306462778692023, 360274800259302933496500666, 19473331854699303774644513859703228, 3441134990283706813, 34535655962376089702847, 6277844125613842262215721057105874036006419397660054557183]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8821311814204357760737062896192448616444130724272698730105940490051945694516248178544560334012425625744207794226224671850167194416741543997930702298963220051127837779333799726976008920340145269870930336074500865883218190138959212248967104263455955936525413766430911381665938938140455509845906683642800850145953646042553257460004939627745469434138631051718984579344653068359974983779503848112343577353579789306989240574433485143948742352993238071150452329663752213478057733161147047600467354165614152281730179716421595891487951693767732055130594428446787607997346004627738965092253663939249405283325134262735923328115446003111500857792178435525928107575686340642299152321215442622565012651207042475418728740564851649420972443087282165500036586523015811130760766461760426175918717227042943001974693676587029563579109262397998692836423433969158590801751056390314515499119919267450244223114307800056015360031811931026085152156096648813190009930064460368289055268022561029964923820983343643484281913289592749230627991564007744618728607665693388035057210191041016399469139394209366288692207495857448792907194726386303040681995070516252308698839380764236158044336025440222807166096476401617303754716004824905813760355117855255539861290174872102420316730757579684399691396701736008441848328570179832119904883027214126469008314442677685074890739696538589616483600621723508237176962671843941886169795867267430336998868958957881511536102646196959957578886782306767099470468276256869872353323782707292269260457908595246117902152195678472694856410073777430407325313433816876518204686616893375399664420386266543327358804740936725132213481868098121103487807214764107822139570127712872381086582382979906484234068957247227676948923053108448709675681554012579505664476399377454287775134350567646698359433755457641063182509921684642162587527877963842455184904836975098539599520175121999632602484257459493247720429133750171838982295855838035069865772308056053939381418823316953432792320417071619610821833874568275629271236711418509654388217321680924402846492433631883325218243037247827797077541835363743433749150696859869562819704278595162202530493799698202441865022424891197443979601092438136101878773600215760148662781493115679075812200509404037617183780642416521715866917226106565381308694246142381567533745774424225359670702466840980860568849661187278676279833199202393348972106819885386984925773491596053718977600309190253969729662386027490311169681430264512399766627199383970316836247493363969648496832527019313793850710166217202022673792166723981251525416892784928785888844822842125952910987060346222978382007926515595396165070073436348559935081934056414955643796189374532497584074793155269333161381767426536304715231584253680230897036493235889165564952418838605785982570868901669014203961488103485917774370662675926120575182541857562578584417013589776225505826388270265971312256230966124284812515829308177228504375693504068706680173261525509525656896490165497075341244139120913089773583566383467978401872135717760435145666378330059080478507131686978435664001518689535797851713509005181047166755651713761655950309621437617597076022261150889449530891783164738418874176008562034864065697047876347030404619307942869452054493666945239599480512330253151395997501626409124977583742269545640075534444753235914457106840866654301298582478438121190519125514783364793401399773791851563466726308188975102942374758700687671263464578662979284661771160454146528795638138690323511674105018285594280662821629080403311743432001105244653694486586879045771819841266582474560676986325384354181790739825686317082715393667727896970988290170716302434297641599556506689080059837776286583828280552627259376514793041352475166233301561788049967843424318170311129493210984859263243894131588780870801239200639714280267331705886625311168223624115637169966846767096992820378884225075036622243486173954338188237008895120726094557781412148542255939691767590376920687996253522108367530264843769747140085496920875569232602083201762681354114747028108372676482684549422757261289288196760230587538206945676914636752939114000690135529737226124498161253761328232109190250911186600639908182386973265996611036906995952856372573838926083885826937474093781442808533642257729847298)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [31289191152585741603619, 757345771676847384009602724677441740662788312843850686, 35716139512100710880193, 282914322738392259615364035, 302259202175839141010314181, 37783526042610782114761, 394140663879629980116947921, 3605016810178294709234698720212, 31288920883831541240791, 37192960029464009774041, 282914027590487080262538203, 30698264761310705488861, 35272750967625133495263, 307102432572666420636619745, 286549955751376606100591587, 3477190176657052644, 3369077393026126822, 2515771034687251805319251071980, 48111108300817796928493, 292587500344869952759075822, 2951380835130802579240790332399, 2367221857783500861493517489137, 394127379900008714920465394, 3605037362212430174480103773173, 4594096081605694454, 3605037364130927606744595436536, 3605037361917120086937607443449, 442483232651439309501961210, 27260836193215470459009813014811643, 292586910049059594053424124, 4522025259873407998, 299846663685329249328960511]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 334560015536038419257863631739536318746400728636840027320337174503132253338355219449445135045653777602953471479715052258602847735863654357797268295084255828899949656091392831348345045312799665818217370592072809566169615362691481036420433107924849531891938260876218654351218012299235235653395563786187430230819699291770603232507081450193457985077776015297339522382041080444409191568675432047684023038293758247388153926582889521094959649532864517535225576304617922350333704162293446199001300792983080785685694111985081186480398732979913343953701254912031231449681913725660505533901114108432077634649034905204009774944620487677030717972232975386823725737799778161909412931734904665119310933876422558462502832134914889522553273623801652821252844533819979993261053218098856620614662426067724014626895104840715794243252168458856395499970751981854665345480151035234574662667429883482026777796009771404937929840006723867026012784363261204653394957036354717072549564758086293354710515474030265276657783890785713983088785076149277628518027001420579084402283395535035767613487355362785887809663520576093499341259196740449014375041820748590017958736074183101067483169357477905205755621817265186777566101261040094685518000014716347662227512075935130499471404146016125191934287944997020804127841603633556803940229590423151528861952912346472718388287173903366215953295375418429835315004313964399295637329365971130384638642423071356988123241346817638186918594517533000588721283675076977099645703225968773761362921159296716266549266221881278597289021277360695409124927676656545521587273297737438288572272806255440461501522028377733809536801397267269018071653420961935491840783881344208896393209267484470404993858269899407060933616819844557483379697376383446616903121661388291730696139246688231637524835652270157838601579002334072555677625020414845008715737546706954286832084230142829656756798848018741777192255377557869787874031072259773648946112688932211709670365596199431778493616819490136416496919027641084964804221909926668832283561665333004507049398223691005899066494010405598955438204743441159138992842252566026489674491379128591981929418157707663949192706287010685399342042670902264130518124949656247151184845369934075181109920688810754224866569856773276438380034379515139738377886903487975039430079559438212731372913661143327704058962930170865270688975466418146599714952353968901870852844631231863930727296677511138361496653578097042126047249493637719495896074449474880431699200370407978927294581034393592464684080206519992720998590366258714031922304746281486084204462499634302733028079841543038735650238021195284566399427214117183181253410018141898381384315805803524057053113207201958675614058584863973658929161970660795083827624818752941176748159212829240380639193824889651853361470152422260145227237697812018109106253017648073937046148581844385372608597616580200982572986480910565113590358555689139734036839217359021865709417299386607702762984796547449254)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [87789048832, 392915945323200061246739457, 67798741580862183426572985267740873731, 307104351286267064898032644, 20771713129247969029543278313673735, 210376411891831531817604108, 2297847644754470472701245133838, 3228797887663511510783455597585, 87700090111742944734254992885722490369705230078997, 35273363595746747782168, 138921120573315355418797496849968272410, 3624832313582673963419201541147, 43756360732, 305675507274782, 3369072989610251295, 516799457465376, 516799994336290, 3152761648361837605, 3152656089875944487, 34533421908654306038827, 3368828874138129454, 243014161403552267396879410, 200701758545680574599107637, 30549807962437513090105, 308308847743324469002736701, 212796476509676338263004225, 209168370885259143651169349, 212796477500573814232618056, 4053690518358987849, 4341920894510699594, 265993936614647516295763021, 265993934939246879039722577, 265993936614647516293928020, 3693393737043940437, 4558146454257275990, 3693398125158339672, 3981632899356562522, 4341920879478314075, 4341964876049552476, 4053690503326602333, 3729431345188312158, 3729431330155926623, 4053694917479240800, 4341925293630952545, 290175256984305821800731746, 290176733120148493290574947, 37192959956887650309220, 304684728507378757650486373, 307102579263682555568723048, 290176733156181688892986473, 323269840999530, 508019204363371, 299846663649300452309996652, 290175256984297025707709549, 270830968239023455352919150, 280500454965218425595663473, 280500454118524100779611253, 280500454965218422911308920, 280500454965200830725264507, 280500454965218425595729022, 301056769555954510351602817, 299846663685355637608027266, 2612263714325730437, 4053433200155825288, 4053521161086047371, 4053725670248813709, 2864634648582952078, 2864630228256298127, 4017560528956167313, 3333061760885855379, 3260861230336316566, 3260968982475838616, 3188928996193932442, 3116853809969960091, 3369077396783568028, 4341920886995424413, 4558093669109208222, 4558172833946408095, 304683842955524043387049120, 304684728507378749060551841, 304682956502835046387160228, 304685909243079472323368101, 304685908990877893190620326, 304685023547162355132142759, 304685909243114656695456936, 307104351286231871936009385, 256315298033415040828839082, 31288920883831537013931, 3188933376522785965, 3188867416025666735, 3188867416026256561, 4341859296895046835, 4341859297431917749, 3188933381892412599, 3188867403140764857, 3188933394776396987, 3477168156090307773, 4341859302263755967, 3477168173807047873, 212796477500468256284513476, 222469359833067532183114951, 301302425261256, 3729222405496181963, 3152761648360920270, 2864425711039878353, 3477181380564030674, 4594074088151913683, 3369094989507138772, 3297019798988199125, 3369094985212171478, 3333066162154575064, 3477190178804536537, 3369094991117358298, 4594074083856946395, 282916093679888522831795420, 224885883414904452634973405, 30403369086298320475358, 307102580074502035397350623, 307101694630786497338873056, 307102580146559629435278561, 307102580146612405993411810, 307097561551136128874452196, 292587500380938336491607269, 292587500380898749778040038, 249064399302741100230808807, 4017666086903682281, 3729426914658948331, 3729365359456097516, 3729330173473395949, 3729299386074076398, 3729330175084008687, 268412083401786352044578034, 3729330172399654131, 268412083401786349358388470, 268412083401720378660721913, 3729365363214193914, 4594126864711619835, 4017666094956745981, 3729426922712012031, 4594201640092243200, 4594179649859687681, 302259054007147488467064068, 265986852200126517369804039, 307094610216300691375199496, 2612389071536198922, 4341912083385292043, 3729422534062904588, 2612389071536788750, 2612389058651297040, 4053694901373113617, 291372523200387456384275732, 212792344925436560028374295, 175314315360912277386990875, 21399682364354142311711, 212792344925436564860212514, 212792344925436564860278053, 212792344925331006912107816, 3477128595951850793, 2864608257618941226, 3152869422780585259, 265993936614585940421547310, 265993936614647513072702769, 305895129814099975651366196, 305890700956185632717051192, 259950043891098259366319420, 247859604923169672389891392, 4053730070444381506, 4053730081182061892, 4053730081181799750, 4017666094958908744, 4594162036467242314, 249064399554942679363556683, 4053521163235104078, 4341751545292395856, 4341751544755524946, 3477060403950785876, 4341751545293313367, 4486097635642185049, 4485866734979126620, 4557924329017709919, 4341982447566067041, 4558190444386719074, 4053521163233531236, 4594219241405683045, 4558128841401701735, 304685909207077066805089640, 270829787503287547718014313, 290175256984305836833117546, 290175256948268228688745835, 270822703088766561677219180, 270827720603154610675258733, 270827720639183407694222702, 270827720639192205934728559, 4558190431501817200, 4558137654943683953, 4341964872829900146, 3477163784083019123, 4594201636334736756, 233348658525275176330892664, 233349839116895893742196092, 233349839963572623687849343, 4594219228520781184, 4594166451962647937, 4594096080531953026, 4053664118804059523, 233349839963717759760504198, 4594096074089502087, 4486115245277844872, 233349839963717759759586699, 3477181376269063564, 233349839963717759222715791, 516799996499345, 552017923085714, 516824960996755, 4594188445952710036, 305895128174763323009439128, 305895129814099977800422811, 212796477500573809400780190, 291385362854904694544307617, 2089791186801399203, 3152886992687404453, 244225744454949858303186344, 4341711962336925098, 4594201647608436139, 3729426922714174893, 4593953124424553902, 3152761642992211376, 3188933394777314738, 4341859297432835508, 4341859302264739254, 512434430743991, 503620620916152, 512433893807545, 503607467578811, 4558190441165100476, 4341982442197358014, 4341964876586423743, 4341925292557211072, 291385362854944276962907587, 35567646675640582182343, 4558172842536342984, 4341982442735146442, 534393791256012, 534419292624333, 552020068603342, 4341964874975811023, 4197796880008615377, 3621195390216836563, 4053681707233580500, 4053694916405499349, 301301888587222, 4486097632420959704, 3152887005571388890, 3152887005572306396, 192241932842404528985183712, 268404998987265353118619107, 256318839880334787100677604, 256318839808277193062749669, 299849320268703838433318374, 282914026815766776129263082, 4558190444923196907, 4558128838180476397, 4558194808878142959, 305895129814099977798850034, 4558172847905707507, 4594228039646189044, 3260951412569937397, 2828601423183877623, 3981527325837235705, 212796772684512183819146748, 212796772684512189187855871]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 132186507142692297110531967931504926535962358965717778273152506828386932752376414510800049529565275706318158005328705190001056345164514743486433843967360761236146250136766948386724826252722404668627142758480510421595679120987834289619996026084672336992211928734136065267457835964133188934658424720310514451281371324407241322937858079227900325181509019088515492762325952802919390725463633002987231816478192620985321800648140507356049687480058424643769095733032956631941417726207619143196420690887666280997520688839777476201039531813524334446829692162034646725983809634129589597450845327626622532874941519407501929315163021241417321786205376468732167252823262178202992063882678443662432839815191743173094686825366002918834423299281943138376324177244255724777308124436678649923398936580347557049548058033729162410118384570740589031540434643783854453540333897483990340231788294792009228293105745885979537344352414646427035397524606883782809547921224918681080465060587946156457755562114238034484688224809932100457106653345678469676059264132807923063015938948539274062237824546107469415022368044498465176582307671147265822891731471523638559334123241758777200212551085311162929640409354228446101002449875994045647862185276526882617161889247442972000645617985776840111220298695158082158988514473593417369299382700179628994139204795984671763957441812975338484725906571239881866980466079047241191307082670471382440879842763206414937605519939235872135324143112398038354968291767666313458191471993152027596491917146183352614082667660138847180201645131195689109576399550258433115324980696613347731855494246667966037386709356658040745268979297274099464118871016366242773365718034830219609886903537877557638620091661049745770264798076283988267927275625430130918486548062106402854437644618553449666343343300278740185583950264298691937656767790989286354497026347666318998436414949538090419823507894208814296505857092696754894236209793203323141609127492152232918510267480593139523377371576317217931334079136700412048067349192397219566022763140108941507964120922500864715409758113650797169144753478300091073751953346408758952581305917210221719875023313755330608813953650692553743856254248453140603944889826313695298721715855186363694957573045312675821169521961456688894215010565929358283453664622560196355236631820709944560881597663527696168097768204668216657903261283036007900874846153490054286554010343132484995511192858730704230236817357396742474357923559597576623574669126826806979097967507349254074004763187803138022500444093926046076070294966229744681125685076813112485197758150353703926035811404140294273926097048535817221354509202422503630426788969784528076539894164330982463948422273721268719243547554545285952484915062801848616300319021401736641982832497754756276851325719131360115158118567614531849376349242691921844095430023846334739994256959158676752675411009820669288774213897936686863309060975080084846862464429402098534984085038123121766752898684110652395011633632457844815990235595981822563986114271162131295352420429109770371206317225656823155738765600558300834549893871707666777340651824379271584563568667067679296532281000705585544899406643326252221129244864917953333884290652170190298685759457276165538673568866345307868194775114238187167210941112930889061903986829074716874032892999457523843821816060927232336390089878898942700774129714074100594163877897095187658668634483236161008169573553742309832060642212745780599295158131343135259709656266746357669398318486400088083745581800413372220237249297151692569448868840978104551138955163096334658210290257620876260031337466997705268214700801245187716610516965983372807346296171444764504725351262363749563340035527429917742886307663834793863732070607597511286168951806504580094410427179883802480882529612454576720920927555521121194331484450999755845236208845297408108818825235163595191400144694)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [291385362854944277499778562, 362874539742723, 4485992079304693253, 3333061778603578887, 4485992082525918729, 4558190428280198666, 534419294787083, 552020070766092, 292586909724699240042206735, 4486058072819373584, 4486080063051929105, 36748238313952327276053, 4486115253867779606, 4558190440091751959, 4594219237110715928, 301056769555976501121029659, 301056769555976501121947166, 301056769555976500584158753, 268413262498163611971327525, 268413264137473876334188072, 4053712508591805993, 4486080066810025514, 268413264137539847031854637, 3152869420096230958, 4594201631502308911, 3369033386522121777, 4522025259873146419, 3369033386522383925, 3369033383300896311, 4522025256651920953, 340885917603386, 446439033869883, 340885918520892, 446439034787389, 4594082879949968958, 308312981489358033705735745, 308312981489358031556679236, 308312981489336041324123719, 308312979813996979942299211, 4594228033203738188, 4594201644924671565, 4053725672397870671, 4053725683135551057, 4053725672396297811, 268404997347889115373737559, 268404998987265350434264669, 272041074794129879372699232, 268404998987265353118881379, 308312981489358033704162918, 272041073154819615009838698, 272041074794217842450404973, 272041074794217842451977840, 272041074794217840302921331, 4053589348255274612, 4053589351476500085, 272040778006914435657012857, 207955165403007216254260861, 15939103882355078010498, 234551976624915120000734852, 272041074524001864809748103, 302264220284744116085528200, 308309291834298509080172171, 37633447716947449484943, 16087488509268107662994, 2396847779158969285203496408727, 35716175402330537727642, 302264220284744116084545179, 2297866990223140689090638419614, 16235098453261743986336, 2515771034243106792465317729953, 19473371478459641291338581168363173, 233349839909674563694270120, 302259054529776151474575018, 282923030196155967268591275, 20447125243694673370006793206765229, 37635519722441945355951, 31289191152585737377456, 307101694684818697751041713, 282914322576251677373175474, 282914027428346498020349619, 35716139463721658947252, 20690256598491366239852415026697912, 2297837972314625583574156908218, 87700090084480475133241728534952800611393259837115, 26123688377415978260157, 137584752981169769264569077109226608318, 9010546521963980497945483540546256485663282883, 5517603600435074312316069575475414391743791724766588999377, 24849144943450761699035924852000015078263999707605155527919698381357094666, 394124871142814690422003489, 108727015224, 5517618569501111370787675449229439162308504715706986272618, 291372523200387461216114539, 16795865605627152950091580467189612, 268413264011439057465481069, 31288488529466653022063, 17201503903854231480567250690643839, 370281113963785402531024203208781698924639122880573488183980234660, 2525589922076189270553789962166, 2495977291504579616255553968080, 37488107866465586583513, 23413312046250957821033922974738972115431473372711995366744302053226878947, 348885536883040634111075494633878113477858108960631718528000890854, 23413312046252163441453809068661845369530877633975537003578551418722097135, 5272359409258145261822041012745284585091575267411744233468, 1388512909203513079090481596687647413508093, 2218630356816279636290822412287]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 242261126060998416560939479051795217320916322787370877794784769538931187224150286733041292425233303892522480277643982605002342237721402364466020233774842899508000792118260209394215221987746641059784258643962326462727793716687938130488089151988100120600064439448073032448977894166161407822747267879066086680528331601489514504935329083645579764980096819112294248581621765312769647489558862266492162944848226443854577055609498875485837692071253131586157506567115276756304178907803280390804557011500540259258744611740215067033710815962879885174804212648418754686375469546068883481219045052095583678124016414883634809411318619556892344079498752944513275230822399411964256452527113107281462557908516617889255755894045140371886761104758879388907983928961653800672985323025918621194015437884627324733459607940372294559682751359087917395345102382563918116675712930073901889544433070416103294454988856998378040847691339079043864391666371818827369345785700342111211630918806946642726160668838141927333342163579231960009221567762373942098849676433570912037096490569277371591207283819309876116451516330670468834001158881304964371820560183655299783375254222908791151765115903506954566464478734649900740556906369993044814652782747588217894078956980755794113142820138712449250284170027728693024603378935526815685515936497162108922430640174051054093890041086410838623636279315952948465773823001926436149250915508410199700448714184044131514166076362545296939731765466481490537008026700392244056273839675944107574437740375561331626576585479534525529823025780500340481838753055639030486180103475373935308752469778989863038833261069691019541641778093274002140763682485167544769972717820799279103135218293057755231198951349944391705058294441973483250568602111590959415787499467342675874613400579208673587029812981137501015468444032681325783969562011092766827020803013469923326479268037406992692463643947176758845588260617976215024974802326687158606371014344351223437827078629862256705698591700107802472041939394192904660489621923011213383184223534162314378562680944775331550989738549626274206684889350989268665547197611896418106156482684995123181746909693644710090043451210012671664826844970705643599452516487301714269542652464730204282402676473979540437875831160834470845892587443612988687434798700694103064553489112938732332318577099623933556651617583255262655854611120800526425812237743507934161895806130342117375885145814379068923462715730667860475469217067848373994848429255847129700337279167506924929826633392744839955216401574619361988906224431378180193691176608735213823203372578961174346314821620162168023638347226493906008790257745646673757206652295859675483465852954015845788103748776678975520346030958496664183744776779521777615221713591701165520712414938801695503044319556152655505956486667514787113007388618309042393824104942303086609436770414479851435943466386320336926134684617141369007814894989876869564526667945114268853052017397455732648029637194246294062838596971247068656995178428423990670953767945435925092698174510691184268909760530963528116341612990960387841648290896123481960124910055151640772912565518792006521914515424595648662220963963404251100628943645895132585425491714246356866290833216602941685798)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [88065822311212802699703118262223626470429325400195, 348885536883040628263373990672526806400389781027498845216197482804, 191803288115760359085211484437861741175238368789211312366644853554883036879160, 61250096586261068941561659781532950146798815939664728429946182097501923781458952259890819107016579448, 92815345820615060531635494533207868567435174386052, 36886370219334371469665786925879762665799981431876814312778937778026486188, 444903593119983967995959762, 44998973580431531257190654375412247077220485568815674161535456, 3931818468569246801255500749282, 202659569666123531113409651733367933619579066919870833560606046813353637485055]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9619047586932691542675560836024894056107537706978348902060961147241194450994071323017216957489138425820047041536744657796820262243463836818120396041788032242866502460493909603593622661742170468256553561061776824389233483847611177733741357390074341268362288718241947705805016944972993837680047250732734557982789519057374811121264254595468815513513239268613864565802133000503645216122061238706111034086551772493889875396756477977592141086194918234395007752686391922339904552100745510492763590097014352226329828199020052839086039915154795676163623996560574496437007757692642319841648002381853662229623216516675511398047912272683212982586526626714389184189516218567348277435428219572220106783711177133560965120645685260786886575457147917925921348382716951159829828287236416619403090660645702188069921979951971954792517936327571785208719153909018029705029733055025759642287253079174630150486540298471950620208250515854971039809573316463970356240608245241166086855013462563160933505392295305657337861780503855521724095572990905951676597149604822993432521204357424165275735729904338435589306749605014977006727228734789090498461136593291953611960653306821287032791948425657205389077106096061041610745558882933169775008869309809111453654737584704636606475040478253564771219875866090118492770155550893155756921215293434827059885306507499913799526427750820850527255746318341531729519492130905250572334519771651537531354228841134464113206789319132538806847912508350053249944381591478124442048067554552546666765362725419660543923647685062741598738017024637387228340675607581987969374830432179378392604035711650627592339054008888627732054528767097548114526438941642263876343883964520913246735752339835097103635422552624915318247311751784401785684453393588772250750509175945796287956511456940783853225253048344424038351634441763215716046998317444216580598020073444922242353052070395725521450344148422678559545015078239033309458904702973849702536913567130459260837582872003950004002597043850335809977042901449772666932028673719014490326722678601138539449176217410562892883970856174740221819280625979430171623186906538744573550038107524471240875425303165277562094411351923030260481076544335035205224547338423344911599814125508536532428761236238423111412270611037691599351025831400394881446319267183236585383307212020040337315684440542759420971604787683845120715163732320007984028948034086639745516985060495956014591707547876161747023376226782085038217972458605495995431665594100235130520907431449050309176249821291405406802580763435390130617424451406432727336067322298840876414784387944005801491401168136672988425819914849508466131737038728305771851656070682298155534928630601056648176251736080631020412677536504707899967898648801123055165159455326925729651556226704322581139165828721746921971971118739315627045443992)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5493098642308758786384841650784352464139576952155797887492, 2858093361839271711995817633928514164947102672915346498314992680868416, 108191455826, 29663967930132247779989, 42588566514043045442306395345767432421923466333702877939669764, 293801739547441713743796997, 305888488661930279059233542, 265994231816534315302820615, 3228670945582637651057015757576, 94766930705, 4040774121415593948070368320375, 17201503903854231480567250690644871, 2525690273841113098646178962313, 42588934372843269300948914175376955595493206487407853094476743, 37488107917051711396809, 3424283507842095039325241672645759494883364295655983808558035070524387, 3424283507842291258624888105514346539925453218097061449195580469713895, 28051730512700301061726297993505455619276790467332025327125036543875914751]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 985028169956835739104140356816152301969979558954212662619615568149206469832942533953113344336017104286776026927049394979852789051727343004615668550001051296537670318031349226783383577616938896492331173217674660740237819483311424631229492523992811820032277504069594942113787443125479428097743725429392623876527168927499126088428827317075624872063500054239899210492225535452932728621967963741686105724989198209634668519881526981129998917839907761113762667424165095033331625540059103473269736623602018197175911857880986605370746961850815863291747608213581701991638924988992371946553862572711251691664672152694169232812819781505225476139170234502990050795082439239887173875690515659650875548823655555411885974291191412934619863532911787451388560353325745913891416096714389154478009325530560226038184257272748708385973530679500073686188058504218137807510134879091910436473780695820224720631392530613181713892957835642375909124685982144349136735301380844479435821794052949509749188277673047480245814637630437525778417791573193717905077878098817081408764821829232171072337497193511335501348247392522948405621356148293649997974525022284225701821164048221117011323480400135377782135753140180062425894017129772756544476261101548608108483342598284297670318130034433802688578013560696452957979904191327085162433848984983768785131351258405247606295502443170531887199787039023572277024601762101467654967197823934020300769659935902678906973940625008121874049449255100016251243859372381780869515844377596915961854530179670530616232433503772831053572055608938340921677479913556167659703796202277798095643284763084993539658325358428725329847780056063018547214293159079555734178957265612846041784482152683470969829548557834479247495459376795018782970512004513296951708643894875322589401303957446450209962573727354723846867280620299371112560894774413567190307000039380772715165208458070112569488456728155431445136703256028839779813989066931805350976390609974843455791652986269242831888421270838240548509155485059172449213642916763177601173541144110249261917215692109496423990991566456675180782469970396983551940428216067099729926799551228120645902619197729927249317661814503339070406284327190621776651038487203466057854123535956411789248453792938369945328730382539851714757940309764461832412590878571363789249145195684016137339428874469066488044676805565888963621262847590469930113850044007689907733006347932340605204008103461185150112279922750181440999321583467622974137982934146388952331015330979348637809191577033328522272147028951368621548406977567611937544487311347557179964469331221173215828023704260093516720009625768676354456202807459042965161949604014363667591743184134825499835530181605534037308153137618755655850784022101710277726632403434284972767704372966388361754235852087978215010796597813994098120110862403580708492513521364905171931499553587980310045373605183776051458548671497087513882175500056878787643367146701229873622968422793153084412244)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3852607235444216146285701438537, 259950191465050849042734154, 51025481704846237518652883827930231283469461703897290167983277, 394122952681431024628636848, 110876400817, 304684728507325957470035122, 107653274803, 2515784336561048689147613879477, 292593993850884312383429816, 391706724409723447711014074, 66467972062519014142640450392861908159, 243020065370462155950169282, 9087509970536210232593884373228744, 3218760170975567169131119123658, 30550672781107170155725, 106579533006, 2218620686590602464784986610895, 234553157216535835264359633, 442485446314837322753318099, 3605037363097909938616860548308, 2674044790368285033117981547734, 108727409879, 272038860914713019663555800, 291385362836929878990298329, 104433425626, 292593994463545386056621276, 34535655966783263022301, 37044341041611545320672, 258741414876944389992160481, 18823898569095245257308885923208418, 2377127798014863833503931243747, 21905774886426264671610257950317796, 3278875628845800678, 268409131148009856605592807, 105503956200, 34535655966774136216809, 148890086924983041907068074948745927914, 290176732687635788263202027, 272038860914607461176351980, 2218579583112735712536635120879, 2515794008852941274910431386864, 2515798844556219733427130211569, 3624844404021623921592429387002, 104431852795, 1361277029841926040398204488271463630576894, 4011017612140681148184454634751, 104433687808, 26123508178437047524612, 4050631693397597144199112826117, 2515784335083471707809371659550, 702417250936721806210306556525461570231589, 29665553214793268239671, 3931835397958480483879245389161, 105507102058, 4050619602663697494209477090667, 360275538129065881878470086, 29694725366207623957085763255344583, 360276275998826623721086442, 3624844404021623928195136298476, 22555218102154975253693058198478317, 5198844531222455871604000509912737806774993675670648167924, 18986643155901722977191106756124152, 107651440121, 243020212782285174075465210, 27451241410577954184700, 48615467017192111163093308240077932573359464597500677901983231]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 103158858671969458487308686896415503002863983716701163573282227302039489718852412629525674209195916280902813401599226116805146492917115146720066320238645936312655211294313501731030096416173783431099202596218580596516026746484140361697677772454193149749141321325493916459081945048073470049135641483723877420634658880085218562377433045548798540082614080761067864395076909752897141389072386105271091214154118799094378741249774923101970208548812619824202361543166945541878126732501786337753638392473875568191851315156749963966433167460333991267987506525503778867716026947926420337199225358581804393359285367270923321886508314927707621981999274398480732934900810269184384282299138684045418334448447855472015796876985804276881510919523399933221032504001520602373355553358698645919947681619967276984354230064878712693702727101763338210178396494991089070087320966437881021299080278141977259954153835836051496045529492959314920817284957051891877117643873613070364630392324355174787195600278056579461645087640859444675629293391368794787928421524317605726246115624196261146871541331301567696296306047056585147071219809546043060572076558033564480160654365497321828568061325192540518949118675050711724973526696113105184689675593359105814309572845535328592501853967205508935923640763739788233362969247365952813671213727962558145201983373505356828603542883239934136076911969783725987200491152075102750558087252258796701692453977567818420713167718118986194218938123836115663870965639425194723778301142091264007192789829242972778794990204110608934757658099666735724873208324900676624876883327984852743559017444239425171758998545166493510563574270063026628330925753803502431399278066304579867322127284805404933097223322046144471303259227182709059075783030667152789485442915404267070868290907254035787558611135276586112247736960015718929194325851102717289283841934885296003146969882366947577374973093427960679447114630014469986910009396533980160115649747641050801831241031172304078315234639591402361489168011776166660376893638462144761159098114980490681274392282796705778881995706835435104201083686653515034451727554697613941370861754476361995481070617864811470936418772496846609102327318344177987604069480832545873670967561094579414558495185095540884739625535635436749184749153642700662839143043865881149359497927112034303320940832614397579470960204661301880245745163176098090541805064708534606861115275176034385128859265010190245080019323839381940358973327502178194377668134884702483052557394723549763059472944582061688454019148522614827159732322487176527576701920869534139082404509282397599290679002079303086366879976440328638882746492577398150169080403479990912448866840171480198817558488910946107819455834053195291927525851205424161391704304403094262057500922183628640958307981067622377620568852493512096485595431668581808107428637186385594904374166109302528385025718606551765566889365312672070067246353529134946694808431075065691859800938026482336583823637642969142534028249576567237377382769179375890441752517625440439805011218894544440497523233251094159126587916011495817900549914187626173189142584578472038692)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30344950887500448129830162980871686, 30343762466272103174648203644182032, 29665697312389158051346, 305895129543883998009138707, 305890702001047134546075156, 29665553197201082195477, 21743178889907103536528059204247062, 34535655966778699619874, 2297896001934774940866585239075, 30107392426419431022117, 2050276550936630888902439640616, 2050276564513938930310935125545, 275666375883003297808326188, 2297839181092871245626539843118, 3188786041964666415, 35716247600687834799664, 33650104160454225042994, 42588566514043045442290061792155227375677224352546153065520691, 34535439756613190491700, 34535403727816171527733, 27451890065289508101686, 35716175543093796871735, 35716247605095008116280, 27452034198071917747769, 35716247605085881310778, 43979037597513015598652, 394124871286943072907402813, 394124871286929878497304126, 394124871286943072636837439, 360268454363168795296865856, 360275537912893099764686401, 391706724463775439332187714, 391706724319651455163309635, 391706724463766643239165508, 440065528586136245032623685, 276874415214073870297308742, 394124871286943072637394503, 292577168042243332768407112, 440068037487537834303037001, 442485889162795889671478858, 2495986968224159184870197042763, 2525618937033747818792083758668, 2495986968224375331266177801805, 4001160040158461779273596345937, 4129915473879630630255019761235, 115170385492, 115169795669, 116241505878, 3852549196378036650225617215063, 105505529432, 105505791577, 105507364442, 106581171803, 3931777358892300987819161165404, 3971449479215612652676017364573, 109800496735, 109800562272, 210037658152576924868560225574723657345, 1459290315703071843453439701262126884724375, 248576102123701069501577730465754390172, 634624576565241195264159822351975648052832393656442547, 3892221317439218078030855773877, 30343732754501496419936062021541558, 97989664439, 2753322520022105463802932207289, 30343663423814224618709752767815355, 3931847489282982213199557435072, 243020065370462160782073540, 327627457233573807579799237, 3624840776063537419393575624390, 33945288098829180444387, 18823789585632971691195432419598064, 159526183590784667462922350841043754743, 2674044785940706134471613816608, 2674044790368104856147001024359, 77468820381499169343323848731274986383501783637923, 136666996162537498058491593550658790234174229389224, 256319577678009333107531690, 249064399014449144450195371, 249057610288366435768410028, 2040366991159184876707498172334, 37338534119910838017968, 2456329359733481754792225677233, 249062038119438073429696435, 2040371835126604675848029609909, 103359946702, 186374981145958745383758309152014744229919644759472492553239537838487165673433, 5493098640480097418745214026676294365843491284724402560991, 453362236448046708057907168, 688501004292309796316329274108469544336435890054995948, 278083341051683114288357359, 307102579641945334869336048, 22555218102154975433848039214882802, 75276255268594314156353271797458759384189110788087, 299847992139132921294757881, 3605031317288022013791733915642, 82421385597051088730966147978096910334, 31560558476385796129216356066336767]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5946228314244656952688954948156066624170948816104550783855042814069064475591548559821280925851618664089809707148685089140390809521450560056651263636941478460250615300651867968540571557174304593099733266233443846361742672234976235869209223715742031864499832393284030146063573448005134795018039528077770253975540198131354039307808267564197642827005759193785331836745377079627780368548531776695089465788523142662849515757269486719474478394842222065639351333504826405342209822644890283383560937330898462985322384707371590421036950556066392001597567970075164494649511805232893124246941521843446284053488307805434072946671733669654234203299007205481775298766467750213732476895828553765324508212956238494222418413244850575687313120241334423719764953162408364742477568066817343746234375215789648126794959485061628759199675838568252154180944437940719644938514298271575482113974769260608964697988915466509742487745685321424034639035926284342794318871142100203811746761453624997734133011251435565145376297611676445293176428471722845656188379969708659244970622893997871861579458068710121038482191293016923024392775760304735141767325866993929535392047999723011820460253674522998381148721921611740980357365596634798015872889547758434288575404041453825698586196414536010528438860518445803080369639477388216117333766657778565919972644360724119122357854037426896746492134591540323851122543348563216481620478213805970125011607285830187155497550138756352180452241443930403583915222199728900469492782204550198429916945821894256071732359508807005674870413347994690400744804340292705379581188161667868447433750901817888488283376851103532150526334340343100635159280556739424449739994354675825735002390423829686847503893359387281036140466820903822936653033924782126148542258657218574337850733948560323111953829570397802508937783954362696566255344783664649235826720831768035048919061939277578313805973824336252653435172173164054626590942948833342779424749508188503895882650507201027210598073942711817390730350475847894951208971217762047335567468508412274328075331381191013180965844759967803776861864586238566787256518313904867945687743306049149990606044617859433773872865889138549939922610141798780442968927404920948165827187668277376253104306560596452220233553358219902462904098836555346207430494877973046499575027125650858143718781576271689681365649859652335788539720266419084784981127000620524428067278713113204672481208910462879087249597296252724178703659693898477724859152027265791982042226901346162223141684738759309562794221096112375399956789735369667301180990615963992611729441920193649927532311524693197998415870836420103511537330230151029354385933068480142613105013235106478466856307927526503558038192569170281327181479429196197867993238580139553181139933085544067219907525195215543390936126419201113940302569915619613640667888999280891591818271275160704148746903295072977337520340051742769417700712542702895183571242567460243272492731208430547888483147219032119986867763857219418060673743600204057524282952196673995914227949443061923774950818367884144169588161888394344168618183116365308893032430387640235002175957743945829406406687309749232425625852849337478130316607990361902765075233769256263625112607879841478608)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3852607235886938004054730973184, 2297835554463022383109604253698, 391722220017045323693301763, 23465393441438588968965, 30181414054132545845193612034220038, 97989599239, 249064399014449136934002698, 77769087611803883175802823267115704331, 9188996004467322525889642941523546946195071176, 7805859757662516025648341715231430031209275599, 67797605706494788367496769191675109610, 41383559146262152023671204208349943988110667133180241903001891, 16234251787534430839088, 2287933243074018466409696862581, 5198841537701727208582759668007818355658740012683866055128, 637084365715897410975143710536084048224729, 75775002159884200477032914427408982493, 2040366991159184872309451661791, 282914322143697177750610400, 67798741551143159560084475349125472757, 35421459970279433773558, 2664196880789602537204108632568, 990449964898686698221354787323, 343045172016122324378191282272507848172031]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8714695638130661533757504598100498376552210566067648636296873342799917383380937553784806797233893075694752498926264345731704302931807194702822260815733858114837017538750628205712741356888470000109855565284007252149611033749640319336571516104053538439061759386458018033201411861376637760505778397823330343013813275912655973854803482586806944958765576592360073239848276968043154185071743871886904542963071915257330267765559953883987230273896885003972904822772955881923907597664478032239057376909640722829347565091942255179391958097814903468963099241677933402673509080148917779438525511865373596338217403247386712484562285184474807511060305027408451858159120616463893542206270356390534788339210047404406098418109432305579269289914320246436875415285678871781280303391937411004429746454463455593154285012647996145061918351839972331906695446830306163864569859712211513226541234269536390722256894022039636520767620941099106293585631892636308022534080064393870628991376928819637975179927384846545425471317355804094959262376670254861100741549085632388884183955487370051628028098669963360448767389574777234331539611226558496340056091420398434359619231279254045448837327264578053539467556528681408052984810148268708851959380795341534086996810382460369408002116598425918803643898521029851290882572372014028506801427326490205910934575561589411462978239916654299489182464171553533819512920134612550853487754314502619008799535252073251840029290245891174979988917744253140238144059309336111253021338353503575480973695768739525571841447501106105250824187523027975912303625164152388001511414486464219190767932945340262263053610177973121126268640169086467891217761980946276895047874442069490793025510908987560206436540473894415141853851945988149658805592398449142846233791751623068712969278504245229186259268607634336749738008442183338329516746841507728065494044680425291204827099834285281772193062072657210553314442043151116855241449228083899485894000315494911410621486358260415563503263518265689493767952058077618000491813090849575654793172662215112663210345075589591158417611089460515239919845775609289504671491150622761869654850537793447426849951217147732214105963484677998135845356771410616188018318726976956098295265705079144381004632120650772116965248676618113159881646133984954041586936775402802841852537599611546425211840327429392361214365627608147813495762200139940575145063626496346890665358190441791067099150164217906545180917855610556324302300422207214021075805019530974905546734031420307258145582560685746177509426005216977847211384668192913375142207890384953867393079327441516982010135885817395796601130340199413579185895370120607638768119604849170840352153587759056641940247915139230297870541723174532639668336688187266900913211048384078131861876422753497653932199621480445599829797843868683624497718404477216180108652168382346183628)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1306839825366418701759288751102272631087844, 100675527457, 27451241410583323812675, 20367187177564253004616, 391706724409721248687760231, 1010279976593601101029750252395, 79763173043892338169964794945569366902, 634624211145230372141450154786110639118476545666491265, 634624211145230372139097395272087045349298664517313534, 249064398996434745941304319]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9566002616606447422954795173190977846895597741942046686985583961853220110607349530917167328931177634418131575961405043713172498182357278096527541029657845338527265140350618287812129861509325625472837191986584563253888289138051891735961696131280562709580419131384151711614073814132161431506217724019623287718052610781887473372239805858481158923406756094641659882452671924278141526307550298394073802614867718207910855562208829032124731733125377130113672850478954872940326832434577547115445595041063751518614185369669673152797405812183234455272289105280724287394802271080634950874964691293091468409025377906356877501828732535020318226931206367956061399200130316963928114792425465777869562487391260977524041293796440307463743161326448447580445644192414248818895727016026441551681475250172065736226118139126913380729089160613874057646274155119825538583357909510873058829328124691103417778114273849887785696265456051967311104247591419776769681628367217187447743232152168564370959002550380300301600299716575046519479153034420217656311792287465223904506527270383241862002532472134273001409403868114414486766625790540121902835684119097801675930747201140835729496269577240882087628808726706551633304306801883059951497898782706814101045778948738832699173044503953480479972916489076929671818077139732470797530379444873132919173268504633944464566828418225874556427080002034138802945945304016161189596599002857828678578228296421330188459129931608405503125036780701745395363729589314286679714343430387135723927140194552328889304514968240774377500443506787109854850669954900543901673139506913388896391131110492462299472552668754287501019722918602519621445997759489958818640624626097520622775751087333180619294907299907705977013544289937878298553635496628668693451009474569168327154185536992416567459084787001955506849055513087664309116617798487555202524388468592365687597657404384910636024556056987570795538356068858406194567378666275170182953478473624121865187940576633018843833102732966719734860649544861067996905898396540597581181476790015417133639288790220604184391661371082798075073520774795760810997082124676259487468972916979652571684196787521493659364983849212141654158885505119535035769018042221345482779490843175183124222547165252555723545385244549457779201318705384588426237674013493459146470742403517484024524476453439731822448452914038308761290944096461847514602121652918348044334994281392246422808902671752563232410827482784351061012211593978472771994880083205261570687255576223052970940668960457781406584415182455151168650317591299789432677503273588376276107660534362569383429296631694273603083295630120200657933725768676428527548229943268599670469376741612006593820876779903124903083373967763343998531729850458403635045724833938100518930907839592196333078709293605151311311617646255420215152)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [77468775774564254411342550244424447367870480294950, 26122985765296036717607, 32912360258573954294825, 265987147402074892251079724, 18174940664540770676567274039256111, 25800502722299418767114894823892017, 25800502722299418695039708599919667, 391708052719409743851332660, 3605037363097909938618470114359, 21905457973776207596241087218525241, 10466902015862365026056536476755008, 72754832449, 1158843665329896339607646544969, 31288920875002426434634, 31288920875002426434635, 3238545445773174822701036151887, 1842243393761098788265232704594, 391709233311030461262341203, 9493177961186948621889650984887382, 249057610288304863118173271, 394127379954049710889083992, 2654217195196700223848793121882, 308309292104514486720832603, 2099788114225474763814206973022, 391708052575294555775476831, 307097561551096545918067808, 83751019290545677142694348514153145441, 3238603485134844517311954232418, 83751100469716202791954002869844386915, 28484096845770111624294, 305895129904171968198780007, 3704072567569050066696677303408, 19473430892327972900689478554100850, 2654333256797947865103962612855, 1459298291557883949641107398667874947179643, 394126199362431193037612157, 1247977766452750789623197443201, 36602538036926642267266, 3350920026596516995, 3704072566535491898433466999942, 308312981543401227085128839, 37633682029488774292617, 3704072566535996336776103568523, 3852607236182085909234083800205, 25680353975108355040399, 2040335554512758104694913442961, 2951380835868942558166813942931, 16234269826126759535765, 27451889990514664350870, 282904876023585360170099864, 2396873176047661765922477647001, 394126199362428993478042778, 211366886148364258593139290690909316254, 470287049123583471292392608, 609858453048824120306032950860796936725666, 360276276052869819249632422, 292581595260832020325278888, 360276276917560947704767660, 1247978975673466085855648523440, 3624844405054641596322871190705, 31885126557318233881824466203387058, 2951380842214622550309225178291, 360275538219137874426045621, 1197930193171867273683174385377368403780796, 10223523006553021049989742014997745, 1263269058458537306579794138549253353121109, 6106096857191828344178083501892481681921400533178221241830, 3684254645279851787739065132519, 31730543715935186560488, 30254624028460604368362, 18174584137816539478323852594357740, 20447125209841503433360908019049967, 20609384489086502220505898102236658, 418007977886857714425838518920221490365260153469936817918378976767]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8487620180725039923811473440082523975920359700279578262758880619873572446472146878279240693178711966063539002153480334293970552142995944131507058614127796309435035163115150166234185460496066273544428415464953498163943521462728868778195592967408956643547744381610430747671099396584466632562477690557553742005584137594910653066794735246284236490590053661979302878589324640615784368523708982717492805651382865212384417225673527410285757520881422896040735682026859486625062222236594335718299987288162961154044993545824759067269477219227114810856630429585531707388301041862244927051095513139512738861998644508914375276632120794045373438090380115077174288856085322283072738008192210327703936221303110829414540999147401929830177870204126403328768780537293467012219175525441262127981570036528444012641119642724145997830641832842621701350702585413525673845634091299083627746726333796655360548108974812615544125359306267267022691246347993703024669620122525577180838465819573743014050254831738828384621963818448911311448788794054287611344867585835549758735152032338811796250224052783101384019909707084059563256430693469717072317059037692218355644540203066116966348201278230976933028391688374603838690001625227605571678191194347394537349949735611251430257701675716428494321539247075354650225997379465868561645223159086697989771200967229714071742939584817224058062132609968798483925346119215278725741847130041340648998740668788280142626493460488394107927043056173586776271744830526709164312729361260608174271288230232269811828486088429827129701553364695576726113480981760767179304734472156633954306785677681775548390554887872782354505116031763678507780578925384184252290869841289298592031543920332994460759019712027254042503751674595026052977540408485796138280891871010850368973071239674664684748956497153018433669606068660286450819135056074277780833247448001097307684933582054748935802799917641679038937586415134335487043142646009173802128990789215247006827494285552034691265615260472677459586032969558199237819710645901862463732384138270278220081066695594283778844507955676382582977343814456566127589987818948682000855314277056641134595612071220678054718894159943555433106981419441946800637738817373882766628608772817165224532238626573852671714934426410005699059776700812408063887172711529273018528170550904186399013313743956958167993334368538426642154813506269087966622089584285106417740491802145735147828572928019051267098663718779759738600311019009218314266139945860512696780264461378305078907967658157968472424372416227872386176097365998104943047765600924912666215141730920836637625517532131356901422351002076635202558510863119834912148722236220699223686940149715803859438587126353692877380705396051938447925876831342113468295058142736724611157000569947711205697973771153598329915706212468599105452223163181984014776635048065112723841655348929946053846577965359788237553404296532109289153128014144714797358276193317735095794332318786798926403717082500884209146555000823101577283944238002605223126377378479853617081575019775468247623905568338765551460034491949696933580149695177733142926801819819997296982912912937875024091282591613093306467307742769447845)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [210035224322845608553807622691913082378, 1247987438596925246033464370749, 17119695503072489514702, 210378477818914247915415247, 470289707238377656168064731, 673537420848982120299892143828175548865651192873002766, 37488107917043121465106, 233349839945703361250109203, 394127379791920111955420949, 85744049908608323780847158708616177433, 3892227362953885971902400669466, 975846111527555694560637917472001454556380040565827357, 216690450118067072145650106160591873868, 290176733138167290383509325, 147556802922704397307050063075993954129, 673537420849074677103045601982920733305306321785366355, 360287492483916774123054932, 77466366853028345020697499237049163149261763159894, 3238596231432262778562107090777, 154207648737614417306923623875175130992, 16234233762133288855410, 391709233166915273186781043, 272038565712720662167463796, 14541240208261544921407667814807559766987417500, 2377093933186098715808565241814, 249059971903957827496388568, 673537420848933113657529547657315394855049246989002743, 42587585579200053010848386356339149387116864711100466259732472, 673537420848933118309827532904520950018373957970208767]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1938248743417871363009245754512570450170994043636165784985318035340679546450901104875380903703660811713343601660818826342722014489345716502199508141238160837227101475421955657260827978451504715796361418336518538083021963345853868732277207527390176482875488441594689483893362628031612201606186255323240750776050703837285970444725638458496042376755837541311606636190075989230460807779420671330242097528854694117197389879730604294028573682296714574498431527585789255289820717232585269337533921021488573785686423629556040153478131971140006874385763277031510678226743655343151427852648074186379597704580451197517295107827615843646766192369543693271572588052352666028392378789969682946730623272146442225555678792601374757764363466652935645063435927208885146271403511388564058420921249658853202717317320190279701051126409789501893723639356895823756910232747645485867377208401478431907640325568708834347513234011055755403133798568276460108475390027769439673613460794882012193689875083593936907858962491794470378928074680128782184603887862869500715544344471839928160036696383842878600543952188120171921921864152934768272260849443260958132109458552378808312044491559630542086483202709618156249891356508101645379833599809652485200300406083318396383453244800624655525437439682562721060079658634068281893754848425429610033241382811179537798974518241543843283054727089760117743197034520549822698800067474613838752126383871644035400363751719325802302971447363033849188538294177920429082137103463137230896636540493986389408963768975092839509945125700608269743846513182975736020720504665829605608092911640275107222040276119329302801357399172406923913146665058989257808433092958603042191650763518701532123137195448618262381895337097912444314327877676927782923877907083632388608898477281838325072854265895253401275819491574937744441678017828111218769301519830775845112437205325906546457400600526421532844624786189929243207643519258465310039644215693156124131903222351918130177719187988507951401729490100620040682778892620348855339407882271478278365831794025921731134593439197046906667311296563657489173765361013266104601611316104657425881019246344754915525416785313350539390584301254710484818252203932262996730051467810160119395576811626655082451205885641556659159543366844282034085576041841940552851906639661655682131090326091933734721806806880595393823355281670570169957337565582456698974559738128091166590833515484092145511071262652216541153476896426894242439863029179652111045341105295126129163629769216699161284657996200540994149941216778848447351532408215253276837684474556238472524871222135739290791720994674277282168553422886173056863514689337805269183154441062861156169861598835080323253015328417628628826259236298585165530438151537687913777452061998110383491459575419627923015240252141043105033647487509142909908789959541675433774811561086262351743648320461778002674854779653162209789929935332647755851747316296347931586451271648817011825613104975767129855945)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [299849319980403076357302272, 10223523006557153661109603549292633, 308308848788181572785252452, 673537423212991779772386800093614768162064999458973798, 3605037362212430174480102762599, 20608968492866528388149594242394244, 673537420848933099035372556915923939459605271864060395, 168830779581077659378291702577694714350, 166172972904023737047315053466485697009, 10466802967356610402755009189423604, 370281112982829604526376888125164407569610823243008686269059738111]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 125576101832261534519590809516009903084555380605326748371069428570911237230318170020687869521071369695198097568684779354280176919230815189859790683059923068694625858303794957518158827980669846907189838478975940276244195305830922813830614456940146943699570959346663156550482528160636241383972783539791772344511912436255591991729889710800263411719002960569747542804122032435311773762052117408650910141288411247913910929506543980345313359019536569044854238230313203843980090574985324799608739271771925516162655515120562685833642682850616267729487046945413802574672477211322233034215111521092252389710573283422751741175151712767499458082458075185719208329472956077401839796009317300744300934649420900781309202547378199516944015748303016889756305390852760907237464426518149294099584137625134951879166915532110813696768985969376569197371139239530851177249255807612339946724225161767072947000575393886920559602750686354124185251098064118794937661888289456121212933653677452497275341312536803562426489115230178408878529948878681800413822420179771306094884412902407535207345155860725936346696770296386709625826152688208653332112068979220339630794203513460707378463254171845493534290721436523285610223194760025417101614153213603670814299067184459500313935649444377339948566758047243872011084365833041438361447489796142365158458877600101483933783524464381980869166498349178835477646031323583561673379412207295413720185419499433884990459106098432701281084499646402443143814650640804558864738938057289486997398051150952581070119416178804837538096469785033966414184430125888932582695309274999759876261404059917380069313761370086177529902928972551713853268861255429124294256987329091912756353436449235598990520140582975828624057863282160329747318349189635577479310207347265376545841029857433140155997224742641404593708279816733317975230105187501465029433583522912437985250552217283142854466860128826367908431985345453246268400635112383346517784865302517542870441637128314870540896282336255761569907464851566167012844925428044892882356660358057574785031316560549067748854207292584452959498338590563519500543515304597212741668177515589285435186714952178087557747190887162479342739721268953078611093954657167588091594722715215343242686256007165346786389923784986465877680969577643834692645961428889677684672583947258386850043838258803689505506162512644814062961933032962356773653919995312221790657474731624881329820654550968552021286851825013295302795640881496657086919694154949418049073108525624696344432264660399325015569939726137650059981997416019886481706583430220349906741670478180975975614146274579555669807965348238970624579997847348126466168442945010740890766522165626256087882227222037678466573294095205844540188609610867846840300419590015718210858101477821897515636892580701641466967402475039371415371376764906353207563153262113474942401264014284534664700979095877415507801670931919018260138449003369504903157658)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [82218923443473278690752242474789895068538561276423, 3624832313582800064208767003146, 48111252416005873052171, 452157295719664532207675917, 3350933222883731984, 2951475138871292370151339797011, 155533956046569465811641776205675801110, 1377629191996698175912804582995934023658008, 123632484147768961710797145768842406427, 1505500730385597359629683141149, 42587585597158619353362640903927033041139485461468091645340402, 42587585558244311293177706283983677197884681618760871749004205, 9655506562658361966576625225247671, 348888549401376263379269032172531638753194383255611874379144014800, 2377115704920213329417087757268, 45200576577516901219507221195674288513415700258520062358891477, 20609305273006161647842564264963031, 2495977294456058606493878463456, 15482510455015535429245751137922911012707175380165144641939278625818743839346462731263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 12013955284200060361506839857883623543111576112710845102997930668009875804474245913168226981832398798423978354871177463743543854111769490282858877010708497281519954554803645778976271306219385869462342203397437381278076156772370833987123533858631056883384357083294079801007057432781647684908192419573169094744403313695906836338285558960072286661538743556258167012476547545363802487283744490521486811359681797295612268180048537172708831234056056797415430610336626932791163666707369085269001754719404307357589091296544473070652779673286491333777829335594757884390467485199878929464573024731292790308732760830371555985787272769939273118764738953273028083146653630504408853580260123061068125308918114854674389456183829196990337619268408308830316094004712948458555198884888358722235908180843638301978074685162763846474583138833421379427702875629017367717416566031066802667214320989516480771462053788144433628381905709016738789709213673487727199014359477080949128004122966074597129190325898735082607029180021013971134884001858641569810272428486351605317832867671704410371258125388056540694374156592140855311842493504492958623357796695651204170813059179036448348989196982860305653682506555788959506257566817768541993470726434695115986711903460993527105116280020385722307793539058921041025553327674572269888941015462780296628364149354949556846817031565272656349029832167921321897377080644268861988282638197700844069937470484722536657974298384796211495263314144593601973355063390184938536411666432483704765660679604047629605390797494877819243543772368052909460119532048348561749530821240732494442168706300112793954198248928844795884642787741329845595451361407841404654772080013033252012437469217756797692728997297395320508316574184234258830988183416515930436742619056968885489958998235456048692329099667095317359492752927781647481702583685858649280406038986239093497161563895226059822308701775036828369295830479151842221284837222525142601378881855406359094996076218249363552789401187375028461638125039086175172161526566369977165724822481142964824565647096027661100368087930165692522668571180999193125285517750715141130442688320681399174228867729945955209665915066351649786041069358993947461793463600708793756452810043986140717719316024875551255279172193115712168430285488743812593803577893745867704346136420230954293612154385290930340794619459405125034207303960130310433698860525913668579624038133513241541443624444225726432783418216347193176121103743297163581705451935053175900968564937451601665689403804914595354233167696995152586296139318962512740466589335638186242693547905248627239866099562979370918096434485743154314985121707467995941918286152450613386182260275102839147093508777488757785367109384375790235432679733826481076750967875365926128536591473949262592373619442748887402820393223828167559697251614336016996526862896825990744743522070740128892809907256)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [230707383975598363221091752630402380262435647766251381379350700009232747899906, 721427906501133703926743946581367895293391919353605223, 414709737011398100004024815636834447352706168928229382287337630951, 9087618891125042073987087065427183, 1116255111355068604074216285910719300807927, 19473094131524953856144291348753689, 634604477260182450908332674572545430326117681074711958, 45200576577516901219561691630524874781831150927725873536085399, 18986385628099578112956569034927514, 23413096369968629583438416396135780366475213946354081964349402684695424500, 26505564012370810871725491028707454122525436234486020871366873401941995006, 15578594155199944307244275390131711]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 145258618095367504227138331815490760661110901115896387807819780464081166201865192963218255713168451569304784676167987181044804770794216811183991791402539361170002643009223553778277237103603640249439904764927481095744613843500183839817269655962794329379197052466307426642463358760985103072350430206530587908384675210468888213910986085042204682616639040270884218569020687669463033056800429442480070032561667975076067222767814499341765440940037157689144523825166414341904331142342799625867612967498250910252365395571284313361591041770154219665026683573943440951575015391917701518665583303187545269721372759891965520689600991846274842166344587237502418329834112522181233236721571248061402787813993997575855898223178290183509732890339648360746626650233253067284124147871291784427731111738050378841547587848340735532242098817890683032724313752236437033647631280944126264277628028036399537478786112646179253743215466486153601973684152290970158578429426887312191832172196712366481822181093623753337656509394249568061241762786493043473699026867267451886839854823092782077211145398755720296984805937909987936753425645628225136256569191866735737139972007176728523127133374739172536253673081712932169324873375449985536081848302256801161168612279895903858431478109565972877323388131020246069086566026097889408133694952948859445944288870925777115640130103339527447599499517540439778985699417716072075437714931762017702198135213098491213708953433918229596050230103390204910537525945670145617588994298782183344321660343654745651354101743741488618474578682036761792930376822087786300903846060388780440693593407663355784156827219453224219449519782324275111898944844203436619885573429844315386582564582278721089824681839273025992230709439855178056234349640508779440280800478919975209835124064913705579603754029032421502094327457354087968626242918847006647767104030092594294695122353079033246425524682188961876956510175125018491988508190201733661496835978118609880128236571668318954209021900632045580416688811530452336092939794624542742383916065499897369085580491935215522098471870595139252960227514186504295684048533454524315989304166443121499759985020871344438037712309535602506782074250759914657730921614632186588510008884246415081696657425128831074957699586636226221101138708331121363386489927127246964537931571348009622230789590380749210977414153726570542710889202909398212331612389349300309764332493795322155587681309111905193932238261602355675010359828137644926100190974154104267469635726749221948553031956170753926064780795543870959008830443884164300052542590279635831367005430828300069154690749476655271208553720208874356877979532905224350736749632530313279243843440741303205062792010240172116137779525460049765426154217246190664648274855632932262807298040697930734761341430998988811688073225512763152201644822575173982141231481384881493405219461912900934025757797525723790995571498022184924258944787553494286964184738560828080707943447806472)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2858045635979243519717905933424204410873484770659726372419616461205058, 1306808585912270265159905597955025409519175, 35421766215062684905065, 26505725851047086474967313398424129779920114811133211089308943651099291350, 45200331339316785457181065920638769297666199318862378253594416, 5885453424846582707398920298006699982276840475527104343881, 17363495734849300059998524170284875, 42588198655241726929638955103588149924568190235183062958124886, 45200576553569100765666849138568846034150316438398676870016952, 348882523383740227007691724637879178663634871103645292637232476095, 2858090065204892988813374051195264918082458706723418279433890657906677, 1667597888305482457722850061081869938016916833307334003189915802786644630641750012, 14571676878884470060638172144214939640561853791042477887559457702320832813256656990207]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1584852409913955777193089906242652353731807118017446415608104048504504382398963059517604221452748958208616022664001622878050254261179015998074867953072044164390934318153282150488981361050342195775533745418229389215263112232657651752726588332437944849655598485370832624031594674122775410156472203964431368511506382393654224713116787500526610622890296943447267202625693899582463728945098886280899277253423750091245574751469895087352670784742177327887804635755671509179998729207882070121527772879112525231357715940222741785958729547145661416267041278157932311744229270180151448509389449876935985074725254717580064176370493533189566023701896982306449537455938748673607827703719752647579575343618344689320901535037767873136717031085091195935240383880461235985479395615975784492602152047322096787779630803133224132527601642885438648204595861796028400895193850334554348401505899152838450450929580151437762006964679729630015138843166106799408188977898266451050641473962811352969867271694961335533902533900961646446856517418417870096720221563441648879335884502558048678226816864826579170675479729187012450160599612641476317048926748228060384366102762248800421804024863769429756375017144918074571621436309231437798712189185193685248714967687102450773991957036338362138941017362606008630563759454847295086150058937140629451989591937497589861289164770396728276068460426296191470418197188359287781659744943740567661587169240722628695003047588343100825659733050419317155778780063479914184982545528296867875317948895666252428761922088336275680168231909198786991718729361453340573740862786803183402324926093672956808437103646495823477652685968960561673888658608840032425196355736443887022943694971135768171433693924843236130941449342586984009760185459666808920872109351495939619585504982552234837963983497501668981842394505830701444131836723807745420727356889106370399292687395193172920338286767377494388039287238335204682946323094481960055827565518605027944881177574746168014992331912892570180656389461961969607534451282636582088998155181071349737738506741744676202159541417147623886486292421408811941182257863271072054290734283538130879850386337558369318671079777647062510906140085855841636469555399598240874959418125498473160061120614981464012757120851192537041238568227618349853366251224443588281926436915049002744319249000544455079752920899851387770126729239513514746764913747946100712390772238576465352058322154411681553679677655495299430835256745590042769574732546373699721080504372741547840725024941511935151186438797141164714038069964463280318025155248295590263606155778884532310385426706695489039846571607769514049236819453796717082002265573667819233001538671101094704339513695926548946693263025095180908326194939772754867943892600308858721965768212372561797393648599149281733909209272194974980593085192188270083893873353135415125761077784274898826203428410925552354010363581475866568123188273201907515716)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5198754718657437369340692761668475332588890367785997611141, 5198754718657437369342686603662152706398246078376418128100, 37635375503903801422054, 1377622545451189873696080151643807203897669, 51226348915481646379754101248326787257934051253000044999520602, 51226349005277768479002107445679387064855196263680196372509093, 51226667803274076315509250676650221555270500294206628544557478, 15578594058479089975905275336962492, 230702966278239967238819419593246184654759553190837916600074989416450351346175]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 51626353742997149053844385234038645119980855974255043055911115013170059039141323489753101259830015812491645879525396929317822852738607412356102335624192519062790176694092207684148902138173222865646437724473907032439352315862796438940505914013365864577022312419384783767697590654197928774257603114659825639185013761847994098775925802938727072575329036986380661136437594494858499140012029906701353832737518187324828803161230473928743025087029523617724480910655887526983765208499801013620037150454915150065504698508925762512164184754910114066743457130308964728814540949780537063797799398364295645889412833290441170598123486536570316116522249860111668888175680772080365969574213697765640864630847337558866368549797451867158833553703128050304240951398501673283797476049803089706441470278948632565495155126322527346640213886657949910843126650188931170554059345342970553735417136773212141588025098402584385528789474991154445198984179753585714308767113317179021184314825899463719558539526219921412260309597412187456459081612675300496176231745322658834248704543105047496366257474884653184450152269333782027559804914635119314592921647220314932325499125452384397528652595997200831850614379479893470039217347469324902509909437924565184240014075180767124517501891564891829655633868166516540371185085238602593350654610616161312356338134370842283318342157451606156761828754975492490203224422934646459678923193839397521522000094513786295164133590655621820267392190534867292706674494074503732460902851988228998867857121184814256250321518860990523948565256752094469980855114304851367300034835548359131153428449133966626783050730970510117839913044659804009680351572322210477913066060069347628531834332065734632254161620926103540197266026772012794347089712370522469380646884250644564916497047520796083652708955564943797682219490030317438595916256587527912049643080750155281731396250233445498618405828432237594436784272953902667331278050244664197587781575489183115284693939558648137445774657195989866159077011095350257273053054184007913157322029341812898051617675774537393191383644229113665004543913851733313873408715144461889867177045826382543477175115612498212024753327276370442416544618910678981511914706149607120344971541811408317512133071218873988202915424799531977752954589251986773605255270901746785086979613663888035582445263273357545707794086863546081468739307998849692774976286570639072107524747576488969688866778725624920096239940464748186370312489842677461245697104142384903291012328736430441658458268368141645127894092320364782830142798216192016382603040227601573531025838608061953188777672969340464961673324678878504444341313972146212756322684223092090881212253529319030084485406142362439133806475091175247118644339842926258090264427715223571331703405392591272666753249769838811449933617322289098040370280943140974638080845944744610523867814135226906656877974711569513317559355196849733720005343329895186896)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2218637619226517184973420638798, 1459290315703071843458309947946759719367427, 47817581772867621008132, 5198823561230116140268511187019874905596759401480608723717, 440068037487537834301993738, 2674125790611574281950518784779, 26566284079401605411663, 77466366907500108125684260585250329315798839374713, 8276074918970379554485582982099836, 299847253944926065679545214, 1178660374855937887839881147266, 9493177961186948621889653400810372, 1459290314891498126891011409327259474080648, 224373678461361864580514894945850386782684282727912156263928549267295502152595, 634604477260209672832261035558724313542078628905792414, 7994131345633736418632098656407719116195592294455916573600, 26505698874644368066217766101386850751485368926773367409894605386775180195, 634604477260182450908981711679862283779683993115866021, 391709233311030461262640038, 282922292632477247669285801, 3605022855102594730760285369262, 3624844405054641534735185589168, 9087618891124304150075388159505330, 1224281662054743663752719393019619202209201262925624251, 4040734221697863662586910946239, 5517618571693943537253548085916437145606258981815089279936, 742379996114819178846795976145842234247020742944666561, 742380727400855729062990033385115830932091247054468034, 6081582918869951183712767440726300982614179175672645596099, 33207868763986945553348, 326421482658777604305630149, 418006370899593985419778603120677641482412220450967111811335631814, 2396828436788451208116164080583, 360275980941033026850567112, 290172599265881190891467721, 3704060476539822305960545465290, 1247988648261371243743729660875, 2218577165260808039586408674252, 3704068939758483381523330085837, 8276074915343602095641695457981390, 6328715964276098855688990739280847, 634604477260209672832261035556304838445255696039982032, 3397302157562511323551974559459227199639540425903039643818522818556902, 119371784164810383502089057649272534101777339115191222331681170408450877996896537863959551]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2080117399484662921694044887488504548927273358199024049848826122062465688321854261745252815281476885665726864251155736934185039805698358352800858157502371058295226462858049045327707617257880131888425560313284173672533231976906778408419535835291862614964898019967733499937783730673060053239191617934171935252099780704628627884014480739947881962998101806487911233736593054571838416530877736546630768485737739435119659539734018276072690510688792359091546433406592954309734588497416361876317133288484947141179348265960863112513711399179343575653152307042033969155096250605922091817631758929439500870298230073047419169412709560127996170573154851531064955947651596316033961739202741602992870202489795288679182665585886933618852592878063543656729479593546927259829165130965265346102974958967248155110315698387886761061752847422432933716090291637753286524537875514006693804571846025617546213255377178235101936179632156261174817189176220908399680338460082929131945543381416696718654987189177425324448256044272025566910368436947977042413654725270808111349506788587181366931660032433833626098588761021113386386449677186275603082024916406082262730491834837690603413462376303181885627758115243014074409597568511360292788242865173048905238434100965974119326197903281143732849354877976025124048929546316272123374669604518208700721639045507404185714147409333777107656543381969634789048755476004878438027186964022957632895968997510300596408776031173138109650350685194953739041244690711951321637123392758761307467261127925457763329821585934691384911953226918304783077120817484137729962319501491732761502286189881659082487285094945510022751813256481235619601987528040799735418578868644825598203034139450484214665934210287982997825910924393664735651645646330290473999565553327167954778380192078448502410728092639728943835852470310862818020547883965775527899792563485327825280293198245019200187301951927503676576142231458347989928083961176305277244274469376639057098453287927914902900770374452277010274327178886737463402748605836609105086138963703728192999608974531400396227999407218445561599508215170239003186822559760491733892071247077842768904416037335854478414369927866919569962377390138738239140271031006791431137822495209189298354712455533553831570336557534740575936235866465968639623944968370265421600781522423353607154617272129923584768605355512762725799622100688417809873671360101030371854522933457898738874749191252849019806910599017545469440664211087080097442304604631236460565174166644545803791024158825216887174256559242629113873814889466600022124201859091151291940622795846536367646908424582567290404986602415923382158152467243930445931821988034214673665369182681985768599852931315191395020592843863108013912636220462439628105032416217174680551239189785640271040252002799338959575559608077012207386129176229135007030742550245428864247009047631168214181571640299083154834051869488610291234481287909620666476548178855690015920040058581931934516419799674479748379425346720633568208647290195662994574089458508881511229239799785365622491546344972404372)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [634604477304827500770618474242789610779953257632937024, 3704224891189267711882395628669, 27451943967727147103466, 634604477260166098080103214444159305842205585784091966, 67797605736205354180412432038947534144, 5198679877715682241332279464543352647973595704889784579420, 2297781142764237262135612814691, 5909937410056127652947136268462163932286297029744301356437, 5198679881004150177332856869850067297932048638124633798141, 409777642909454757677561561237878351802575704020370415016756033023]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 447209467871066718024459002182046107439597913147517728062006475249853293612237006029816294291176380593065394872963594096059936140776166982968635318262099688112199365640825290135353604089205819084571518667319792512912528593984120747276140909169083365808914510933973346433340887552049460177628940126970404312099274229951260849276565636430632095464262564508634554272497987688768985948615960797926585172163690747028684540844000106392766342142780512211919960184810218246697480919741223810647895452331291231987085499565245306744887167713556875705558131784732677956387394699677123855176257057584173710573775484661707432536598266087181192273124092926188162012555331219762682651904567958937054259517398766357016178704022853666550914009121554085924704486198174557724779972096650157452534573219849859676707927057932182328799413987002748778914634016457804119112316282262899537280956079427316421548615245848133603524799896476818224895966556276615431109828983115011345055868103244588002493873063684054145693625097763839492378570465204946722766296468018886418849743868580179212286813440460966910465037057635519298895931465847989253222620625074471391765983253611594649290923680385691161792158718679073952723924807933597083705603007369877914739421689315797231351747684153174670365413682911129379821263882716833769246299887711983735293898747853349096208828309718152396947819196970901554047345061801956463550708549322859862520971177092935582705139609187419598469742599523145279484207203508865058305199592104485432611265370925456696613487370128695660452904881055849348024180945545252358557903485361472493953484801862735446616571721559619841387119755569121867256945606457365994441292530861231393998311399379386697627427607454013927739822899467399675288526303302636632851605885522424536981833395090316915539323884225041174877906824343057738349243169671953962826712392147380269035783278932454099553882514911389509694474172405476206654219778596119048220223089049592379625965769561537383255869769238318123040555348366497916371241845476747911788581701984351134018685649349323350342603953768708449439398118338046079193193012966432192280184603917869035599690802884121263194042812225245058493787571024964850733933085257311639575192344085906274072523856976751940197669263633045259733883786817927109717466941470636105468333933198878730694250135657842781535162125455552690563525076801695893008092133854679506225765006642006333642686076050894312589237345028362139055196573333775029723811863204802897718933013237595742460536170884937042640052851439327311705141247266651534814703338385793192713772858056374405974610817988151534030214814700284293121918176287726195192962050701111641877164200424543711171500898405789935369469310316031227628942333249183404725896320763440269304561707813584665110750879314800402790173511477979898272328056284297117649266363031654026695511430138777005346944)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [9456343609991164387738926632609128672458618769, 9456343609988162571300872526463509202876151784, 5198679877714299393681479552789932902205773327485448173567]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 369149876309198059141109010642919220768684078159703172377963488859099822412405420468409252073739708681869004958777424812885896707427327512114553345440585764809846662976576575616287657794460799705360337119277727539451178238519002030340571936774537634201997450241645774322439130646132448945272541296867723293625113936125945422397163848179983470660065171730449331023179545378968049932230545931708332661895417308929193490969842348548640380348613053096275554831353357642340526829801203595690023226890370923831458421032844558621983085371574000960578727326835863391136240730370345510497140325073773339880714633872110373010042019296962993074569251966406544297406302915199535020655953840462003507142089889998542247151992828989604724185481668719639769422699459097222285229493507444547292539303660394521875974834047706147794417870271597897170845991266365154885278958446961599602205732508606451484611359078788564787378159066862706502333491448960992250415745960944551014573980363461062643479498701675523484004212908011762093522542150933643609961284681248171443144810140272388358429603725891581655148879102172967704215962262458867112934996171949908734153526693653283903311560547717377354422197547034483142195737041659851633679579519058937020678790510494194751862403383086688070603772651659520570546806038764972265658478512486373847749493154939587219650865961443132106142552883651548106717713376945943820403707908934728623892980561178586427614850381755579469189776596198537486471317054573000934825407530354926860468348083888204010135621652581885820702886167247687711186173728206315017504710534242362720702912642546457026303422140515644068196118591449796346049488852291862316889002716274057425766698170068550556440593388151490606401871230801053526356166306661997213069153759340898214743307907761824256523530429921103617401505768445575928036084464932099816167197872580901140560444037670962292889105474323272714430425227628831881662852831205548674936143946289291903121131063278880350773550585114720998997950698928618640042187872979060835302083846064758439799098874486745414002984436329720567650104840641642567559109202855416167789799559362731410054457444487438040324884799977650337029445948043309384185058971325534933074675959382968364057662776802335317492345108544750226885421916119521445763137238482011483270477198367964945781535414629785241246765392957317767739174575432436279062969109026398306684605146039770007244839790345243398445464496486558401567266248418643315371498835860223310279619084057933522880479104876204433548336619432478317334126102809459842444633403174088929448679753520811930909331946585297818611708209066587223079727458738961704063456323964836361139359023721504568094577779671857295175809301431643768026082297079342342282803509797524714443426625130010633311946103703982514005626677461834562792403931135986162700382576202437483882519515056656371840)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1154338819578633126379501040828065088190500]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 37 s20 14336 (Replay.Compact.unpack 37 14336 301267189154772191381357542395948139557518096138290973693296116451900885418143590567238311891062322681743209418652081693148914267617293368820131844439255026917864874993027076538386588164545633059608)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112256.Roots f) : Sat f 6582018229284824174328867501717855542056548230570224231723835392 := by
  have h := (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 14372
  rw [show get s21 14372 = 6582018229284824174328867501717855542056548230570224231723835392 by decide +kernel] at h
  exact h
end Public112256
open Q7.Orbit112256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have bit9 : assign z 35 = true := by
    have eq : assign z 35 = true ↔ Seen z 34 0 := cell (x:=34) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (6582018229284824174328867501717855542056548230570224231723835392 : Nat).testBit i → i=13 ∨ i=20 ∨ i=23 ∨ i=50 ∨ i=61 ∨ i=69 ∨ i=71 ∨ i=119 ∨ i=152 ∨ i=212 := by
    intro k hk
    have bound : k < 214 := by
      by_contra! e
      have lt : (6582018229284824174328867501717855542056548230570224231723835392 : Nat) < 2^k := lt_of_lt_of_le (show (6582018229284824174328867501717855542056548230570224231723835392 : Nat)<2^214 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 214, (6582018229284824174328867501717855542056548230570224231723835392 : Nat).testBit i.val → i.val=13 ∨ i.val=20 ∨ i.val=23 ∨ i.val=50 ∨ i.val=61 ∨ i.val=69 ∨ i.val=71 ∨ i.val=119 ∨ i.val=152 ∨ i.val=212 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit4,bit3,bit8,bit2,bit5,bit7,bit9,bit6,bit0,bit1] at ok
