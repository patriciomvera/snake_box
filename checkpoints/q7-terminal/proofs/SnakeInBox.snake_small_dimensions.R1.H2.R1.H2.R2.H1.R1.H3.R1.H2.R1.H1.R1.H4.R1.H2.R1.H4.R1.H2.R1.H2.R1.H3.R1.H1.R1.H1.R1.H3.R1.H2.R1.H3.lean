import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738238467) (leaf 1275109379)) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (leaf 13087432835))))))
def RootsLLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLL
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 37934023614467)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 7305658333200028598407))) (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 8247209713667))))))
def RootsLLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRL
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14844279480323) (.fork (leaf 23640372502531) (leaf 41232558546947))) (.fork (.fork (leaf 14844413698051) (leaf 23640506720259)) (.fork (leaf 41232692764675) (leaf 23641312026627)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 80396297311661228071944203)) (.fork (leaf 78624544874627) (leaf 85221614641283))) (.fork (.fork (leaf 94017707663491) (leaf 111609893707907)) (.fork (leaf 85221748859011) (leaf 94017841881219))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 94018647187587)) (.fork (leaf 111611906973827) (leaf 7453250302387237781643))) (.fork (.fork (leaf 1155085) (leaf 15944059559947)) (.fork (leaf 24740152582155) (leaf 42332338626571)))) (.fork (.fork (.fork (leaf 24740957888523) (leaf 42333143932939)) (.fork (leaf 42334217674763) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (leaf 42333143965709))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (leaf 81000834017453136398098436))) (.fork (.fork (leaf 86321394720907) (leaf 95117487743115)) (.fork (leaf 112709673787531) (leaf 95118293049483))))) (.fork (.fork (.fork (.fork (leaf 112710479093899) (leaf 112711552835723)) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046280383705464964) (leaf 7527046286980976582794))))))
def RootsLLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLL
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 7527046286980976582788) (leaf 1171471))) (.fork (.fork (leaf 17043571204107) (leaf 25839664226315)) (.fork (leaf 43431850270731) (leaf 17043571204103)))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 25840603750411)) (.fork (leaf 43432789794827) (leaf 43433863536651))))) (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))) (.fork (.fork (.fork (leaf 81605370723245044590043142) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365067) (leaf 96216999387275))) (.fork (.fork (leaf 113809185431691) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 96217938911371) (leaf 113810124955787)) (.fork (leaf 113811198697611) (leaf 96217938911367)))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (leaf 6420178585566483398790))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574581174410) (leaf 7600842271574581174406))))) (.fork (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 9346855575561) (leaf 18143082831885))) (.fork (.fork (leaf 26939175854093) (leaf 44531361898509)) (.fork (leaf 18143082831881) (leaf 44531361898505)))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 44532435656719)) (.fork (leaf 44533509398543) (leaf 44531361882121))) (.fork (.fork (leaf 26940249612301) (leaf 44532435656717)) (.fork (leaf 44533509398541) (leaf 44533509529617))))))
def RootsLLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRL
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (leaf 88520417992845)))) (.fork (.fork (.fork (leaf 97316511015053) (leaf 114908697059469)) (.fork (leaf 88520417992841) (leaf 114908697059465))) (.fork (.fork (leaf 97317584773263) (leaf 114909770817679)) (.fork (leaf 114910844559503) (leaf 88520417976457))))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 97317584773261)) (.fork (leaf 114909770817677) (leaf 114910844559501))) (.fork (.fork (leaf 114909770817673) (leaf 114910844690577)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 28038955950083))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 45631141994499) (.fork (leaf 14844950634499) (leaf 28039090167811))) (.fork (.fork (leaf 45631276212227) (leaf 28039358603267)) (.fork (leaf 45633155260419) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 116008611373187) (leaf 98416693764227))))) (.fork (.fork (.fork (.fork (leaf 116010490421379) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 29139004465171) (leaf 46731190509587)))) (.fork (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 29139004465157))))))
def RootsLLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLL
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 83418980840616371656237060)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230218758660702340)) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 30238247673875))) (.fork (.fork (leaf 47830433718291) (leaf 17044108140551)) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 47830836371475) (leaf 47832446984211)) (.fork (leaf 30238650327047) (leaf 47830836371463))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279848181766) (leaf 84023517546408279781031942)))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))))))
def RootsLLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRL
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782145171))) (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)) (.fork (leaf 7896026205551489900690) (leaf 7896026202252887867526))) (.fork (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 31337759301653)) (.fork (leaf 48929945346069) (leaf 31338296188951))) (.fork (.fork (leaf 48930482233367) (leaf 48929945346057)) (.fork (leaf 48932092846103) (leaf 18143619751945)))) (.fork (.fork (.fork (leaf 31338296188949) (leaf 48930482233365)) (.fork (leaf 48932092846101) (leaf 48932092911641))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (leaf 88520954929289)))) (.fork (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 119307280507017) (leaf 119309428007063))) (.fork (.fork (leaf 88520954912905) (leaf 101715631349909)) (.fork (leaf 119307817394325) (leaf 119307280490633))))) (.fork (.fork (.fork (.fork (leaf 119309428007061) (leaf 119307817394313)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 50029859676187) (leaf 50031738724379))) (.fork (.fork (leaf 50029859659787) (leaf 50031738740763)) (.fork (leaf 85231410240267290920763402) (leaf 120407194837147))))))
def RootsLLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLL
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407060603027) (.fork (leaf 120407060603019) (leaf 120409073885339))) (.fork (.fork (leaf 120407194820755) (leaf 120407194820747)) (.fork (leaf 120409073901723) (leaf 120409073868947)))) (.fork (.fork (.fork (leaf 120409073868939) (leaf 6862900449933387776138)) (.fork (leaf 1286173) (leaf 18143888236557))) (.fork (.fork (leaf 33537319477275) (leaf 15944730714125)) (.fork (leaf 33537051025429) (leaf 33537051025421))))) (.fork (.fork (.fork (.fork (leaf 18143888187405) (leaf 33537319477269)) (.fork (leaf 33537319477261) (leaf 51129505521677))) (.fork (.fork (leaf 33537050976269) (leaf 51129237020685)) (.fork (leaf 51131384569877) (leaf 51131384569869)))) (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (leaf 88521223397517))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103914654638235) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (.fork (leaf 103914386186381) (leaf 88521223348365)) (.fork (leaf 103914654638229) (leaf 121506840682645)))) (.fork (.fork (.fork (leaf 103914654638221) (leaf 121506840682637)) (.fork (leaf 121508719763613) (leaf 103914386137229))) (.fork (.fork (leaf 121506572181645) (leaf 121508719730837)) (.fork (leaf 121508719730829) (leaf 6936696433977169445004))))) (.fork (.fork (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 18144022421519) (leaf 34636831121431)))) (.fork (.fork (.fork (leaf 52229017165847) (leaf 34636831121423)) (.fork (leaf 52229017165839) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 34636696838159) (leaf 52228882882575))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52231030431767) (leaf 52231030431759)) (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 88521357582479))) (.fork (.fork (leaf 105014166282391) (leaf 122606352326807)) (.fork (leaf 105014166282383) (leaf 122606352326799))))) (.fork (.fork (.fork (.fork (leaf 122608365609119) (leaf 87421577519247)) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592727) (leaf 122608365592719)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022470673) (.fork (leaf 35736342749213) (leaf 53328528793629))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (leaf 53330676293661))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87045020344130017658339344) (leaf 87046200935750735069642768)) (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304)))) (.fork (.fork (.fork (leaf 87046201075363972919787536) (leaf 87046201075363972785569808)) (.fork (leaf 88521357631641) (leaf 88521357631633))) (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 88521357598865) (leaf 106113677910169))))))
def RootsLLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLL
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201)))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 7084274890716363292816))))) (.fork (.fork (.fork (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 29140078370853) (leaf 24741763391493))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 30239724216359) (leaf 56628003282983))) (.fork (.fork (leaf 56628540153895) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 8486322024707295297670) (leaf 40)) (.fork (leaf 168) (leaf 3288670247)))) (.fork (.fork (.fork (leaf 3825541159) (leaf 2751782921)) (.fork (leaf 7046766631) (leaf 2751766537))) (.fork (.fork (leaf 7046766629) (leaf 3825606697)) (.fork (leaf 3288670217) (leaf 7046832169))))))
def RootsLLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRL
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3825541129) (.fork (leaf 7046897705) (leaf 7046766601))) (.fork (.fork (leaf 732891937394506634678946267144) (leaf 11342766245)) (.fork (leaf 11879653543) (leaf 12416524455)))) (.fork (.fork (.fork (leaf 11342766217) (leaf 15637749927)) (.fork (leaf 11879653541) (leaf 12416524453))) (.fork (.fork (leaf 11342749833) (leaf 15637749925)) (.fork (leaf 12416589993) (leaf 11879653513))))) (.fork (.fork (.fork (.fork (leaf 15637815465) (leaf 12416524425)) (.fork (leaf 15637881001) (leaf 15637749897))) (.fork (.fork (leaf 70124486732194071539122312) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 25841543503883)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270539)) (.fork (leaf 58827831877675) (leaf 32438747488267))) (.fork (.fork (leaf 58827831894059) (leaf 90067113590792198824411146)) (.fork (leaf 90068884532267570048622626) (leaf 90068884478223274941366282))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884532267570048622602) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082665643) (leaf 96218878664843)) (.fork (leaf 129204361732267) (leaf 102815948431499)))) (.fork (.fork (.fork (leaf 129205167038635) (leaf 129204227498123)) (.fork (leaf 102816082649227) (leaf 129205167055019))) (.fork (.fork (leaf 129204361715851) (leaf 129205167022219)) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810658))))) (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 26941055131661)) (.fork (leaf 59926672416811) (leaf 24741897609229)))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124898317)) (.fork (leaf 59927477723179) (leaf 59926403964941))) (.fork (.fork (leaf 59927477755949) (leaf 59926672416781)) (.fork (leaf 33538124849165) (leaf 59927477723173))))))
def RootsLLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLL
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 103915728511147) (leaf 97318390292621)) (.fork (leaf 130304007577771) (leaf 103915460059301))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 103915460059277) (leaf 130304812884139))))) (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 103915728511117)) (.fork (leaf 130304812916909) (leaf 130304007577741))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 34637904994347))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941189349391) (.fork (leaf 61026184060971) (leaf 61026184060943))) (.fork (.fork (leaf 61026049810471) (leaf 34637770743823)) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122137102) (leaf 105015240155307))) (.fork (.fork (leaf 97318524510351) (leaf 131403519221931)) (.fork (leaf 105015240155279) (leaf 131404458762415))))) (.fork (.fork (.fork (.fork (leaf 131403519221903) (leaf 105015105904807)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384971407) (leaf 105015105872015)))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 131404458745999) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))))
def RootsLLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRL
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 35737416622121))) (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 62125695639569) (leaf 91882494649641645491191824))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783081)) (.fork (leaf 97318524493969) (leaf 132503030849705))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (leaf 1466419)))) (.fork (.fork (.fork (leaf 32439284441139) (leaf 30240126951443)) (.fork (leaf 63225610018867) (leaf 32439150206995))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784723)) (.fork (leaf 32439284424723) (leaf 63225878470707))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225610002451) (.fork (leaf 63225878437907) (leaf 92484965266054652776169490))) (.fork (.fork (leaf 92487031319406406334308386) (leaf 92487031301390908245950482)) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 100617462112403)) (.fork (leaf 133602945179827) (leaf 102816485367955))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945683)) (.fork (leaf 102816619585683) (leaf 133603213631667))))) (.fork (.fork (.fork (.fork (leaf 133602945163411) (leaf 133603213598867)) (.fork (leaf 6863008549520194945170) (leaf 8929061901273753084066))) (.fork (.fork (leaf 8929043885775664726162) (leaf 8929061900174174208146)) (.fork (leaf 8929061901273685835922) (leaf 1482805)))) (.fork (.fork (.fork (leaf 31339638579221) (leaf 64325255864371)) (.fork (leaf 33538661834789) (leaf 33538661834773))) (.fork (.fork (leaf 64325524299827) (leaf 29140480991253)) (.fork (leaf 64324987412517) (leaf 64324987412501))))))
def RootsLLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLL
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33538930286613) (.fork (leaf 64325524332597) (leaf 64325255864341))) (.fork (.fork (leaf 33538661720085) (leaf 64325524299813)) (.fork (leaf 64325524299797) (leaf 64324987297813)))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447603) (leaf 101716973740181))) (.fork (.fork (leaf 134702591025331) (leaf 103915996995749)) (.fork (leaf 103915996995733) (leaf 134702859460787))))) (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322573461) (leaf 103916265447573))) (.fork (.fork (leaf 134702859493557) (leaf 134702591025301)) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 34638441930803) (leaf 31339772796951))) (.fork (.fork (leaf 65424767508531) (leaf 65425170178103)) (.fork (leaf 65424767508503) (leaf 34638307680295)))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (.fork (leaf 65424633258007) (leaf 65425170161703)) (.fork (leaf 65425170161687) (leaf 65424633159703))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 105015777091763))) (.fork (.fork (leaf 101717107957911) (leaf 135802102669491)) (.fork (leaf 105015777091735) (leaf 135802505339063)))) (.fork (.fork (.fork (leaf 135802102669463) (leaf 105015642841255)) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418983)) (.fork (leaf 135801968418967) (leaf 105015642742935))))))
def RootsLLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRL
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339772813353) (leaf 35737953558569))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 35737953542185) (leaf 31339638497305))))) (.fork (.fork (.fork (.fork (leaf 66524279119913) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524279021593))) (.fork (.fork (leaf 94300641436780481776877592) (leaf 101717107974313)) (.fork (leaf 106115288719529) (leaf 101717107875993)))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136901614182553) (leaf 9150449853405433594008))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 34638710399027) (leaf 34638710399019))) (.fork (.fork (leaf 33539064487979) (leaf 33539064487963)) (.fork (leaf 67624059232307) (leaf 33539064422427)))) (.fork (.fork (.fork (leaf 67624059232299) (leaf 34638576115755)) (.fork (leaf 34638576115739) (leaf 67624193450035))) (.fork (.fork (leaf 32439015923739) (leaf 67623924949035)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))))) (.fork (.fork (.fork (.fork (leaf 94905178124557991190806554) (leaf 105016045559987)) (.fork (leaf 105016045559979) (leaf 105016045559963))) (.fork (.fork (leaf 138001528627387) (leaf 103916399648939)) (.fork (leaf 103916399648923) (leaf 138001394393267)))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 138001394393259)) (.fork (leaf 105015911276715) (leaf 105015911276699))) (.fork (.fork (leaf 138001528610995) (leaf 105015911211163)) (.fork (leaf 138001528610987) (leaf 102816351084699))))))
def RootsLLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLL
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138001260109995) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (leaf 35738222026781))) (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))))) (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570810909))) (.fork (.fork (leaf 68723570745373) (leaf 95507501207548606221221916)) (.fork (leaf 95509714830349899919687724) (leaf 95509714830349899919687708))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95509714830349899919622172) (.fork (leaf 95509714816837451367415836) (leaf 95509714830349899516968988))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 106115557187741) (leaf 139101174472891)))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 139100906021045) (leaf 103916399599773))) (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (leaf 139100905906333)))) (.fork (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412))) (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244535))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))) (.fork (.fork (leaf 96114251527134608856891438) (leaf 96114251527134608856891422)) (.fork (leaf 96114251527134608856825886) (leaf 96114251527134608588390430)))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691405471))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935)))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590))))) (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646))) (.fork (.fork (leaf 1581121) (leaf 35738356260921)) (.fork (leaf 35738356260913) (leaf 35738356260897)))) (.fork (.fork (.fork (leaf 70922862583869) (leaf 35738356228129)) (.fork (leaf 70922862583865) (leaf 35738356162593))) (.fork (.fork (leaf 70922862583841) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 70922862567473))))))
def RootsLRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLL
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862567457) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 106115691421881) (leaf 106115691421873)) (.fork (leaf 106115691421857) (leaf 141300197744829))) (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 106115691323553) (leaf 141300197744817))))) (.fork (.fork (.fork (.fork (leaf 141300197744801) (leaf 106115557171361)) (.fork (leaf 141300197728441) (leaf 106115557105825))) (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 141300197695649) (leaf 141300197630113)))) (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))) (.fork (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)) (.fork (leaf 54430456635395) (leaf 54430590853123))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 55530505150469))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681115943860034904130)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 97926681115943860034904068) (leaf 117111747322053)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))))))
def RootsLRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRL
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 8412670172895966150788) (leaf 1630279)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768226848834) (leaf 98530627489893313900199942)) (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 127008023044231) (leaf 8486466157489772093634))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896134315035445444742) (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422))) (.fork (.fork (leaf 8486466157489704943750) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 48933166964805)))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 48933703852103) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 48933703852101) (leaf 44535120437257))))) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 48933703852041) (leaf 99135754527527676485877828))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))))))
def RootsLRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLL
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 119311039013061))) (.fork (.fork (leaf 128107132035269) (leaf 114912455598217)) (.fork (leaf 128107668906181) (leaf 119310502109321)))) (.fork (.fork (.fork (leaf 128107668971721) (leaf 119311039013001)) (.fork (leaf 8560262142083443769540) (leaf 7969930299079227113608))) (.fork (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288)) (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 50033081294923)) (.fork (leaf 58829979623499) (leaf 99740291179273090748661770))) (.fork (.fork (leaf 120410416455883) (leaf 129207314784459)) (.fork (leaf 120410282221707) (leaf 129207314800843)))) (.fork (.fork (.fork (leaf 120410416439435) (leaf 129207314768011)) (.fork (leaf 8634004080183119200394) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 59928820162635)) (.fork (leaf 44535388921869) (leaf 59928551710789))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42336231399437) (.fork (leaf 59928551710733) (leaf 59928820162629))) (.fork (.fork (leaf 44535388872717) (leaf 59929625501773)) (.fork (leaf 51132727140365) (leaf 59928820162573)))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59928551661581) (leaf 59929625468941))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (leaf 114912724082885))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130305886871693) (leaf 121510062301381)) (.fork (leaf 130306155323589) (leaf 114912724033677)))) (.fork (.fork (.fork (leaf 130306960662733) (leaf 121510062301325)) (.fork (leaf 130306155323533) (leaf 130306960629957))) (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 130306960629901) (leaf 8707854109071898132676))))))
def RootsLRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRL
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260)) (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212))) (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 61028331806795)))) (.fork (.fork (.fork (leaf 44535523139599) (leaf 52232238784583)) (.fork (leaf 61028331806791) (leaf 44535523106831))) (.fork (.fork (leaf 61029271347279) (leaf 52232238784527)) (.fork (leaf 61028331806735) (leaf 61028197556295))))) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 61028197556239)) (.fork (leaf 61029271330887) (leaf 52232104501263))) (.fork (.fork (leaf 61028197523471) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)) (.fork (leaf 114912858300615) (leaf 131405666967755))) (.fork (.fork (leaf 114912858300559) (leaf 122609573945543)) (.fork (leaf 131405666967751) (leaf 114912858267791))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 131405666967695))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131405532717199) (leaf 131406606491847)))) (.fork (.fork (.fork (leaf 122609439662223) (leaf 131405532684431)) (.fork (leaf 131406606491791) (leaf 8781650092566125297862))) (.fork (.fork (leaf 8191291231262545068174) (leaf 8781587041621250719886)) (.fork (leaf 8781650092566125297806) (leaf 8781650092566125265038))))) (.fork (.fork (.fork (.fork (leaf 8781650092016033906830) (leaf 1712209)) (.fork (leaf 44535523156041) (leaf 53331750412365))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (leaf 62128917192781))))))
def RootsLRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLL
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 101553901350691461298487312) (leaf 101553901350691461298454544))) (.fork (.fork (leaf 101553901350691461164236816) (leaf 114912858317001)) (.fork (leaf 123709085573325) (leaf 132505178595533))))) (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (leaf 8855446076609772716176)))) (.fork (.fork (.fork (leaf 1728595) (leaf 50033618231379)) (.fork (leaf 63228026216531) (leaf 102158438002440724053245970))) (.fork (.fork (leaf 120410953392339) (leaf 133605361361107)) (.fork (leaf 120410819158163) (leaf 133605361377491))))) (.fork (.fork (.fork (.fork (leaf 120410953375891) (leaf 133605361344659)) (.fork (leaf 8929188018558074372242) (leaf 1744981))) (.fork (.fork (leaf 48933972369477) (leaf 64327403610195)) (.fork (leaf 48933972369429) (leaf 64327135158341)))) (.fork (.fork (.fork (leaf 46734814781461) (leaf 64327135158293)) (.fork (leaf 51133264076869) (leaf 64327672078421))) (.fork (.fork (leaf 51133264076821) (leaf 64327403610181)) (.fork (leaf 48933972254741) (leaf 64327403610133))))))
def RootsLRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRL
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 119311307530437) (leaf 134704738771155)))) (.fork (.fork (.fork (leaf 119311307530389) (leaf 134704470319301)) (.fork (leaf 117112149942421) (leaf 134704470319253))) (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (leaf 134704738771141))))) (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 65426915254355) (leaf 48934106587159))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232775721031) (.fork (leaf 65427317923927) (leaf 52232775720983))) (.fork (.fork (leaf 65426915254343) (leaf 48934106488855)) (.fork (leaf 65426915254295) (leaf 65426781003847)))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 65426781003799)) (.fork (leaf 65427317907527) (leaf 65427317907479))) (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103367511432038939215151126) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 119311441748167)) (.fork (leaf 135804250415315) (leaf 119311441748119))) (.fork (.fork (leaf 122610110881991) (leaf 135804653084887)) (.fork (leaf 122610110881943) (leaf 135804250415303)))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 135804250415255)) (.fork (leaf 135804116164807) (leaf 118211661586583))) (.fork (.fork (leaf 135804116164759) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 135804653068439))))))
def RootsLRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLL
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798002144061472918) (leaf 9076798001593970114710)))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 53332287348761))))) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 90) (leaf 218))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6376104027) (leaf 6241869907)) (.fork (leaf 6241869899) (leaf 8255152219))) (.fork (.fork (leaf 6241869851) (leaf 6376087635)) (.fork (leaf 8255168603) (leaf 6376087579)))) (.fork (.fork (.fork (leaf 8255135827) (leaf 8255135819)) (.fork (leaf 6107521051) (leaf 8255135771))) (.fork (.fork (leaf 856691382891383663476418887706) (leaf 14967087323)) (.fork (leaf 14832853203) (leaf 14832853195))))) (.fork (.fork (.fork (.fork (leaf 16846135515) (leaf 14832853147)) (.fork (leaf 14967070931) (leaf 14967070923))) (.fork (.fork (leaf 16846151899) (leaf 14967070875)) (.fork (leaf 14698569931) (leaf 16846119123)))) (.fork (.fork (.fork (leaf 14698569883) (leaf 16846119115)) (.fork (leaf 14698504347) (leaf 16846119067))) (.fork (.fork (leaf 75566055071195379099320474) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 53332555817037))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 51133398294605))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605901) (leaf 51133398229021)))) (.fork (.fork (.fork (leaf 68725718605853) (leaf 105181121531399715324264476)) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 121510733455565) (leaf 139103053766869))))) (.fork (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766861)) (.fork (leaf 121510733389981) (leaf 139103053766813))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 53332690034775) (leaf 53332690034767)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 52232909938767) (leaf 69825364451415))) (.fork (.fork (leaf 52232909938719) (leaf 69825364451407)) (.fork (leaf 52232909873183) (leaf 69825364451359))))))
def RootsLRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLL
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105785658228184424395685918) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 122610245099727) (leaf 140202699612375)))) (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612367)) (.fork (leaf 122610245034143) (leaf 140202699612319))) (.fork (.fork (leaf 9371954918370892693662) (leaf 1843297)) (.fork (leaf 53332690018385) (leaf 70925010329681))))) (.fork (.fork (.fork (.fork (leaf 53332689952801) (leaf 70925010329633)) (.fork (leaf 53332555800657) (leaf 70925010313297))) (.fork (.fork (leaf 53332555735073) (leaf 70925010313249)) (.fork (leaf 70925010280529) (leaf 53332287299617)))) (.fork (.fork (.fork (leaf 70925010280481) (leaf 70925010214945)) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025179345) (.fork (leaf 141302345490649) (leaf 123710025179297))) (.fork (.fork (leaf 141302345490641) (leaf 123710025113761)) (.fork (leaf 141302345490593) (leaf 123709890961617)))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 123709890961569)) (.fork (leaf 141302345474257) (leaf 123709890896033))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 123709622460577) (leaf 141302345441441))))) (.fork (.fork (.fork (.fork (leaf 141302345375905) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 98)))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (leaf 7718363235))))))
def RootsLRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRL
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (leaf 73148646198864834995962018)))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031237))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 134706081079523)))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (.fork (leaf 125909316706469) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037703))))))
def RootsLRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLL
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 9076870068535266164902))) (.fork (.fork (leaf 1908841) (leaf 57731273269289)) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 132506789388457) (leaf 136904835899561))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030211084387) (leaf 67627280851043)))) (.fork (.fork (.fork (leaf 59930565173323) (leaf 59930565173291)) (.fork (leaf 67627415068771) (leaf 61030076801067))) (.fork (.fork (leaf 67627146567723) (leaf 58830516477995)) (.fork (leaf 109412288176133265261412394) (leaf 131407546245347))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 130307900334283) (leaf 130307900334251))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234301610)) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712141) (leaf 62129722712109)) (.fork (leaf 68726792478797) (leaf 68726792478765))))) (.fork (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228)) (.fork (leaf 110016824881924623630434348) (leaf 110016824868412175078228012))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110016824881924623227781164) (leaf 139104396091627)) (.fork (leaf 132507057873101) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639757) (leaf 139104127639725)) (.fork (leaf 130307900154029) (leaf 139104396091621)))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929871)) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (leaf 69826572574767))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 69826438324303) (leaf 69826438324271))) (.fork (.fork (leaf 61030076637231) (leaf 69826438291535)) (.fork (leaf 69826438291503) (leaf 61029808201775)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361578709332567638062) (leaf 110621361578709332299202606)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))))) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 131407411798191) (leaf 140203773452495))) (.fork (.fork (leaf 140203773452463) (leaf 131407143362735)) (.fork (leaf 140203773255855) (leaf 9372026984762366017742))))))
def RootsLRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLL
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372026984762366017710) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 62129856946225) (leaf 70926084202601))) (.fork (.fork (leaf 70926084202577) (leaf 70926084202545)) (.fork (leaf 62129856716849) (leaf 70926084186217))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 70926084186193)) (.fork (leaf 70926084186161) (leaf 62129722499121))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 141303419363561) (leaf 132507192074449))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 132507191877809))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419347153) (leaf 141303419347121)))) (.fork (.fork (.fork (leaf 132507057660081) (leaf 141303419314385)) (.fork (leaf 141303419117745) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))) (.fork (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 1990771)) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 64329148555347) (leaf 64329148555315)) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (.fork (leaf 65428660183091) (leaf 67627683438643)) (.fork (leaf 63228563054643) (leaf 111830139851395719213236274))) (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716307) (leaf 134706483716275))))))
def RootsLRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRL
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 135805995344051) (leaf 138005018599603))) (.fork (.fork (leaf 133605898215603) (leaf 9224480056519836713138)) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148440629) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (.fork (leaf 112434676557187076642734132) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 136905641320629))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 9298276040563618513108) (leaf 9298276040563618513076))))) (.fork (.fork (.fork (.fork (leaf 9298276040563618382004) (leaf 9150688575524852891828)) (.fork (leaf 9298262528114529304756) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975260759) (leaf 69826975260727))))))
def RootsLRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLL
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 65428660084791) (.fork (leaf 69826975162455) (leaf 69826975031351))) (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213253971785714155574)) (.fork (leaf 113039213249465437307715638) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995245751) (leaf 140204310323415)))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (leaf 9372063017957968363734))) (.fork (.fork (leaf 9372063017957968363702) (leaf 9372063017957968232630)) (.fork (leaf 9150697582724241866934) (leaf 9372063017957162926262))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372058511608756486326) (.fork (leaf 2039929) (leaf 70926621139061))) (.fork (.fork (leaf 66528440393833) (leaf 66528440393817)) (.fork (leaf 66528440393785) (leaf 70926621139033)))) (.fork (.fork (.fork (leaf 70926621139001) (leaf 70926621122649)) (.fork (leaf 70926621122617) (leaf 66528306077785))) (.fork (.fork (leaf 66528305946681) (leaf 70926621024345)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956300021) (leaf 136905775554793)) (.fork (leaf 136905775554777) (leaf 136905775554745)))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 141303956299993)) (.fork (leaf 141303956299961) (leaf 136905775456473))) (.fork (.fork (leaf 136905775325369) (leaf 141303956283625)) (.fork (leaf 141303956283609) (leaf 141303956283577))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 141303956185305) (leaf 141303956054201))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979483))) (.fork (.fork (leaf 68727731871803) (leaf 69827243696219)) (.fork (leaf 69827243499579) (leaf 140204713140467))))) (.fork (.fork (.fork (.fork (leaf 140204713140443) (leaf 139105067229403)) (.fork (leaf 139105067163867) (leaf 139105067032763))) (.fork (.fork (leaf 140204578857179) (leaf 140204578791643)) (.fork (leaf 140204578660539) (leaf 138005018534075)))) (.fork (.fork (.fork (leaf 138004481663163) (leaf 9372081034555501134010)) (.fork (leaf 2072701) (leaf 70926889607285))) (.fork (.fork (leaf 70926889607277) (leaf 68727732084845)) (.fork (leaf 68727732084797) (leaf 68727732019261))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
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
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889558125) (.fork (leaf 70926889558109) (leaf 70926889558077))) (.fork (.fork (leaf 70926889492541) (leaf 68727329366109)) (.fork (leaf 68727329366077) (leaf 68727329235005)))) (.fork (.fork (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (leaf 141304224768237) (leaf 141304224768189)) (.fork (leaf 139105067245805) (leaf 139105067245757))) (.fork (.fork (leaf 139105067180221) (leaf 141304224719085)) (.fork (leaf 141304224719069) (leaf 141304224719037)))) (.fork (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 139104664527069))) (.fork (.fork (leaf 139104664527037) (leaf 139104664395965)) (.fork (leaf 139104127525053) (leaf 9445872513900345131228))))))
def RootsRLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLL
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 70927023825007)))) (.fork (.fork (.fork (leaf 70927023792239) (leaf 70927023792223)) (.fork (leaf 70927023792191) (leaf 70927023726687))) (.fork (.fork (leaf 70927023726655) (leaf 69827243729007)) (.fork (leaf 69827243663423) (leaf 69826975227999))))) (.fork (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826438225983)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (.fork (leaf 141304358985975) (leaf 141304358985967)) (.fork (leaf 141304358985919) (leaf 141304358953199))) (.fork (.fork (leaf 141304358953183) (leaf 141304358953151)) (.fork (leaf 141304358887647) (leaf 141304358887615))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358756543) (.fork (leaf 140204578889967) (leaf 140204578889919))) (.fork (.fork (leaf 140204578824383) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140204310257855)))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 2105473))))) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))))))
def RootsRLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRL
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 116061638510497148659695712)) (.fork (leaf 116061638510497148659695680) (leaf 116061638510497148659564608)))) (.fork (.fork (.fork (leaf 116061638510497148122693696) (leaf 116061638510494949099438144)) (.fork (leaf 116061638501487749844697152) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (leaf 141304358904001))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 9482770506747171700960))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3318163))))) (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3375365) (leaf 3391749))) (.fork (.fork (leaf 3416479) (leaf 3424517)) (.fork (leaf 3449251) (leaf 3457285)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3490053)) (.fork (leaf 3514795) (leaf 3383707))) (.fork (.fork (leaf 3424519) (leaf 3457291)) (.fork (leaf 3522827) (leaf 3178765))))))
def RootsRLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLL
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195149) (.fork (leaf 3244301) (leaf 3260685))) (.fork (.fork (leaf 3293453) (leaf 3326221)) (.fork (leaf 3162383) (leaf 3211535)))) (.fork (.fork (.fork (leaf 3244303) (leaf 3260687)) (.fork (leaf 3293455) (leaf 3326223))) (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3440913) (leaf 3457297))))) (.fork (.fork (.fork (.fork (leaf 3490065) (leaf 3522833)) (.fork (leaf 3424531) (leaf 3178773))) (.fork (.fork (leaf 3195157) (leaf 3227925)) (.fork (leaf 3277077) (leaf 3293461)))) (.fork (.fork (.fork (leaf 3326229) (leaf 3162391)) (.fork (leaf 3211543) (leaf 3227927))) (.fork (.fork (leaf 3277079) (leaf 3293463)) (.fork (leaf 3326231) (leaf 3375385))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3162395) (leaf 3195163)))) (.fork (.fork (.fork (leaf 3293467) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))))) (.fork (.fork (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3178785) (leaf 3211553)) (.fork (leaf 3244321) (leaf 3277089)))) (.fork (.fork (.fork (leaf 3293473) (leaf 3326241)) (.fork (leaf 3178789) (leaf 3309861))) (.fork (.fork (leaf 3326245) (leaf 3162407)) (.fork (leaf 3227943) (leaf 3260711))))))
def RootsRLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRL
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3522857) (leaf 3162411)))) (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3260715) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3506477)) (.fork (leaf 3359023) (leaf 3457327))) (.fork (.fork (leaf 3506479) (leaf 3326257)) (.fork (leaf 3162419) (leaf 3195187)))) (.fork (.fork (.fork (leaf 3227955) (leaf 3277107)) (.fork (leaf 3309875) (leaf 3326259))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3522869))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359031) (.fork (leaf 3522871) (leaf 3211577))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3506491) (leaf 3178813)))) (.fork (.fork (.fork (leaf 3195197) (leaf 3244349)) (.fork (leaf 3277117) (leaf 3309885))) (.fork (.fork (leaf 3326269) (leaf 3162431)) (.fork (leaf 3211583) (leaf 3244351))))) (.fork (.fork (.fork (.fork (leaf 3277119) (leaf 3309887)) (.fork (leaf 3326271) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729)))) (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (leaf 3293509))))))
def RootsRLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLL
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3375433) (leaf 3408201)) (.fork (leaf 3424585) (leaf 3457353))) (.fork (.fork (leaf 3490121) (leaf 3539273)) (.fork (leaf 3162443) (leaf 3195211))))) (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3375437)) (.fork (leaf 3391821) (leaf 3457357))) (.fork (.fork (leaf 3490125) (leaf 3359055)) (.fork (leaf 3408207) (leaf 3457359)))) (.fork (.fork (.fork (leaf 3490127) (leaf 3539279)) (.fork (leaf 3178833) (leaf 3211601))) (.fork (.fork (leaf 3244369) (leaf 3260753)) (.fork (leaf 3293521) (leaf 3342673))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162451) (.fork (leaf 3195219) (leaf 3227987))) (.fork (.fork (leaf 3277139) (leaf 3342675)) (.fork (leaf 3375445) (leaf 3391829)))) (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3359063) (leaf 3408215))) (.fork (.fork (leaf 3424599) (leaf 3490135)) (.fork (leaf 3539287) (leaf 3178841))))) (.fork (.fork (.fork (.fork (leaf 3211609) (leaf 3227993)) (.fork (leaf 3277145) (leaf 3293529))) (.fork (.fork (leaf 3342681) (leaf 3359067)) (.fork (leaf 3391835) (leaf 3440987)))) (.fork (.fork (.fork (leaf 3473755) (leaf 3490139)) (.fork (leaf 3539291) (leaf 3178845))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))))))
def RootsRLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRL
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3162467)) (.fork (leaf 3195235) (leaf 3228003)))) (.fork (.fork (.fork (leaf 3260771) (leaf 3309923)) (.fork (leaf 3342691) (leaf 3539301))) (.fork (.fork (leaf 3359079) (leaf 3424615)) (.fork (leaf 3457383) (leaf 3539303))))) (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3457387)) (.fork (leaf 3178861) (leaf 3195245))) (.fork (.fork (leaf 3244397) (leaf 3260781)) (.fork (leaf 3309933) (leaf 3342701)))) (.fork (.fork (.fork (leaf 3162479) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3260783))) (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3342703) (leaf 3375473))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3359091) (leaf 3424627)))) (.fork (.fork (.fork (leaf 3178869) (leaf 3195253)) (.fork (leaf 3228021) (leaf 3277173))) (.fork (.fork (leaf 3309941) (leaf 3342709)) (.fork (leaf 3162487) (leaf 3211639))))) (.fork (.fork (.fork (.fork (leaf 3228023) (leaf 3252619)) (.fork (leaf 3277175) (leaf 3309943))) (.fork (.fork (leaf 3342711) (leaf 3375481)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))))
def RootsRLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLL
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791)))) (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 3178881) (leaf 3211649))) (.fork (.fork (leaf 3244417) (leaf 3277185)) (.fork (leaf 3309953) (leaf 3342721))))) (.fork (.fork (.fork (.fork (leaf 107212047671312) (leaf 89619861889040)) (.fork (leaf 89620398759960) (leaf 89620667195420))) (.fork (.fork (leaf 89620801413150) (leaf 105564055560256)) (.fork (leaf 112161125400643) (leaf 113262784528419)))) (.fork (.fork (.fork (leaf 113260637044803) (leaf 123156241842243)) (.fork (leaf 131952334995523) (leaf 138549404860483))) (.fork (.fork (leaf 139648916504643) (leaf 734170311808974864)) (.fork (leaf 684626312694005776) (leaf 702640709056036880))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 734172510832263184) (.fork (leaf 711647908310794256) (leaf 734173610343907344))) (.fork (.fork (leaf 711647910458277904) (leaf 878288798419763216)) (.fork (leaf 774698303698001936) (leaf 774708755769425936)))) (.fork (.fork (.fork (leaf 774698305241579536) (leaf 878296495001272336)) (.fork (leaf 783715955024183312) (leaf 878297594512916496))) (.fork (.fork (leaf 810737552788455440) (leaf 810727102260609040)) (.fork (leaf 819744752043212816) (leaf 819734301515366416))))) (.fork (.fork (.fork (.fork (leaf 837759150552727568) (leaf 864780748316999696)) (.fork (leaf 878307490117713936) (leaf 900809545336029200))) (.fork (.fork (leaf 900827137522073616) (leaf 918813493921341456)) (.fork (leaf 918823943845543952) (leaf 918813493921603600)))) (.fork (.fork (.fork (leaf 918841536031588368) (leaf 927820693310300176)) (.fork (leaf 927831143100301328) (leaf 927820693310562320))) (.fork (.fork (leaf 927848735286345744) (leaf 954842291477176336)) (.fork (leaf 954852740864573456) (leaf 954842291477438480))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 963849490866135056) (leaf 963859940119330832)) (.fork (leaf 963849490866397200) (leaf 963877532305375248))) (.fork (.fork (leaf 1008895936393117712) (leaf 1008913528579162128)) (.fork (leaf 1080943082922598416) (leaf 1080953530431176720)))) (.fork (.fork (.fork (leaf 1080943082922860560) (leaf 1080971122617221136)) (.fork (leaf 1116971880478433296) (leaf 1116982327450206224))) (.fork (.fork (leaf 1116971880478695440) (leaf 1116999919636250640)) (.fork (leaf 1143993478645309456) (leaf 702645107102547992))))) (.fork (.fork (.fork (.fork (leaf 734172511369134104) (leaf 702645109250031640)) (.fork (leaf 734173610880778264) (leaf 711652308504789016))) (.fork (.fork (leaf 878288798956634136) (leaf 774708756306296856)) (.fork (leaf 783715955561054232) (leaf 810737553325326360)))) (.fork (.fork (.fork (leaf 810731500307120152) (leaf 819744752580083736)) (.fork (leaf 837759151089598488) (leaf 864780748853870616))) (.fork (.fork (leaf 878307490654584856) (leaf 900809545872900120)) (.fork (leaf 900803493190197272) (leaf 900827138058944536))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 918823944382414872) (.fork (leaf 927825091356811288) (leaf 927831143637172248))) (.fork (.fork (leaf 927825091357073432) (leaf 927848735823216664)) (.fork (leaf 954852741401444376) (leaf 954870333587488792)))) (.fork (.fork (.fork (leaf 963853888912646168) (leaf 963859940656201752)) (.fork (leaf 963853888912908312) (leaf 963877532842246168))) (.fork (.fork (leaf 1008889885857439768) (leaf 1008895936929988632)) (.fork (leaf 1008889885857701912) (leaf 1008913529116033048))))) (.fork (.fork (.fork (.fork (leaf 1080953530968047640) (leaf 1080947480969371672)) (.fork (leaf 1116982327987077144) (leaf 1116976278525206552))) (.fork (.fork (leaf 1134990677302861848) (leaf 1134996726496591896)) (.fork (leaf 1143997876691820568) (leaf 1144003925751349272)))) (.fork (.fork (.fork (leaf 711654505380560924) (leaf 774708756574732316)) (.fork (leaf 774704902311346204) (leaf 783712100156727324))) (.fork (.fork (leaf 783712101566103580) (leaf 810733698323603484)) (.fork (leaf 837755296490479644) (leaf 878304192388087836))))))
def RootsRLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLL
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 864780749122306076) (.fork (leaf 878307490923020316) (leaf 900805692213190684))) (.fork (.fork (leaf 900827138327379996) (leaf 918820090991108124)) (.fork (leaf 918823944650850332) (leaf 918841536836894748)))) (.fork (.fork (.fork (leaf 927827290380066844) (leaf 927827290380328988)) (.fork (leaf 927848736091652124) (leaf 954852741669879836))) (.fork (.fork (leaf 954848888547205148) (leaf 954870333855924252)) (.fork (leaf 1008895937198424092) (leaf 1008892084880957468))))) (.fork (.fork (.fork (.fork (leaf 1080949679992365084) (leaf 1080949679992627228)) (.fork (leaf 1080971123422527516) (leaf 1116978477548462108))) (.fork (.fork (leaf 1134992876326117404) (leaf 1135014318951071772)) (.fork (leaf 1144000075715076124) (leaf 783713199668355102)))) (.fork (.fork (.fork (leaf 783715955963707422) (leaf 783713201077731358)) (.fork (leaf 819744752982736926) (leaf 819741998096760862))) (.fork (.fork (leaf 878301993499017246) (leaf 837756396002107422)) (.fork (leaf 864777994168983582) (leaf 864780749256523806))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 864777994370547742) (.fork (leaf 878307491057238046) (leaf 900806791724818462))) (.fork (.fork (leaf 900809546275553310) (leaf 900827138461597726)) (.fork (leaf 918821190502735902) (leaf 918821190502998046)))) (.fork (.fork (.fork (leaf 918841536971112478) (leaf 927828389891694622)) (.fork (leaf 927831144039825438) (leaf 927848736225869854))) (.fork (.fork (leaf 954849988058570782) (leaf 954852741804097566)) (.fork (leaf 954870333990141982) (leaf 963857187447529502))))) (.fork (.fork (.fork (.fork (leaf 963877533244899358) (leaf 1008895937332641822)) (.fork (leaf 1008893184392585246) (leaf 1008913529518686238))) (.fork (.fork (leaf 1080950779503992862) (leaf 1080953531370700830)) (.fork (leaf 1080950779504255006) (leaf 1116982328389730334)))) (.fork (.fork (.fork (leaf 1134993975837745182) (leaf 1135014319085289502)) (.fork (leaf 1144001175226703902) (leaf 1144003926154002462))) (.fork (.fork (leaf 1144001175226966046) (leaf 1144021518340046878)) (.fork (leaf 783720896249823267) (leaf 783720904101576748))))))
def RootsRLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRL
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 783720897659125804) (.fork (leaf 878297596391964716) (leaf 810742501865848876))) (.fork (.fork (leaf 810742495423397932) (leaf 819749701120606252)) (.fork (leaf 837764099630121004) (leaf 878304193461829676)))) (.fork (.fork (.fork (leaf 864785690750451747) (leaf 864785697394393132)) (.fork (leaf 864785690951942188) (leaf 878307491996762156))) (.fork (.fork (leaf 900814494413422636) (leaf 918828887084392492)) (.fork (leaf 954857689941966892) (leaf 1008900885470511148))))) (.fork (.fork (.fork (.fork (leaf 1008900880973979692) (leaf 1080958479508570156)) (.fork (leaf 1116987276527599660) (leaf 1116987273641484332))) (.fork (.fork (leaf 1116999921515298860) (leaf 1135014320024813612)) (.fork (leaf 819750800632234030) (leaf 819750794189783086)))) (.fork (.fork (.fork (leaf 837765199141748782) (leaf 878304193596047406)) (.fork (leaf 864786796906020910) (leaf 864786790463569966))) (.fork (.fork (leaf 878307492130979886) (leaf 900815593925050414)) (.fork (leaf 900827139535339566) (leaf 918829992434565166))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 918829986596020270) (.fork (leaf 927837191689322542) (leaf 927837185984978990))) (.fork (.fork (leaf 927848737299611694) (leaf 954858789453594670)) (.fork (leaf 963877534318641198) (leaf 1008901984982138926)))) (.fork (.fork (.fork (leaf 1008913530592428078) (leaf 1080959579020197934)) (.fork (leaf 1080959575597277230) (leaf 1080971124630487086))) (.fork (.fork (leaf 1116988376039227438) (leaf 1116988373153112110)) (.fork (leaf 1144009971319816227) (leaf 1144009973803499566))))) (.fork (.fork (.fork (.fork (leaf 1144009971319988270) (leaf 819754099167117364)) (.fork (leaf 837768497676632116) (leaf 864790095440904244))) (.fork (.fork (leaf 878307492533633076) (leaf 900818892459933748)) (.fork (leaf 900827139937992756) (leaf 918833290969448500)))) (.fork (.fork (.fork (leaf 918841538447507508) (leaf 927840484519739427)) (.fork (leaf 927840490224205876) (leaf 954862087988478004))) (.fork (.fork (leaf 954870335466537012) (leaf 963869287243235380)) (.fork (leaf 963869282075697204) (leaf 1008905283517022260))))))
def RootsRLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLL
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1080962877555081268) (.fork (leaf 1080971125033140276) (leaf 1116991674574110772))) (.fork (.fork (leaf 1116991671687995444) (leaf 1135006070465912884)) (.fork (leaf 1135014320561684532) (leaf 837769597188259894)))) (.fork (.fork (.fork (leaf 864791194952532022) (leaf 878307492667850806)) (.fork (leaf 900819991971561526) (leaf 900827140072210486))) (.fork (.fork (leaf 918834390481076278) (leaf 918834384642531382)) (.fork (leaf 927848737836482614) (leaf 954863182198259747))))) (.fork (.fork (.fork (.fork (leaf 954863187500105782) (leaf 954863182198366262)) (.fork (leaf 963870381587218467) (leaf 963870386754863158))) (.fork (.fork (leaf 963870381587324982) (leaf 1008906378532012067)) (.fork (leaf 1008906383028650038) (leaf 1008906378532118582)))) (.fork (.fork (.fork (leaf 1080963977066709046) (leaf 1080963973643788342)) (.fork (leaf 1080971125167358006) (leaf 1116992774085738550))) (.fork (.fork (leaf 1116992771199623222) (leaf 1144014369366392867)) (.fork (leaf 1144014371850010678) (leaf 864793387331960867))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 864793393975787578) (.fork (leaf 878307492936286266) (leaf 900822184887795747))) (.fork (.fork (leaf 900822190994817082) (leaf 900827140340645946)) (.fork (leaf 918836589504331834) (leaf 927843783054671907)))) (.fork (.fork (.fork (leaf 954865386523361338) (leaf 963872585778118714)) (.fork (leaf 963877535123947578) (leaf 1008908582051905594))) (.fork (.fork (leaf 1080966172666970147) (leaf 1080966176089964602)) (.fork (leaf 1080971125435793466) (leaf 1116994973108994106))))) (.fork (.fork (.fork (.fork (leaf 1116999922454822970) (leaf 1135009369000722467)) (.fork (leaf 1135009371618508858) (leaf 1135014320964337722))) (.fork (.fork (leaf 1144016568389681187) (leaf 1144016570873266234)) (.fork (leaf 900825483422728227) (leaf 900825489529700416)))) (.fork (.fork (.fork (leaf 900827140743299136) (leaf 918839882200645667)) (.fork (leaf 918839888039215168) (leaf 918841539252813888))) (.fork (.fork (leaf 927847081589604387) (leaf 927847081589628992)) (.fork (leaf 927848738507571264) (leaf 954868679756505152))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 954870336271843392) (leaf 963875879145439267)) (.fork (leaf 963875884313002048) (leaf 963877535526600768))) (.fork (.fork (leaf 1008911880586788928) (leaf 1008911876090257472)) (.fork (leaf 1008913531800387648) (leaf 1080969471201902627)))) (.fork (.fork (.fork (leaf 1080969474624847936) (leaf 1080969471201927232)) (.fork (leaf 1080971125838446656) (leaf 1116998268757762112))) (.fork (.fork (leaf 1116999922857476160) (leaf 1135012667535654947)) (.fork (leaf 1135012670153392192) (leaf 1135012667535679552))))) (.fork (.fork (.fork (.fork (leaf 1135014321366990912) (leaf 1144019866924613667)) (.fork (leaf 1144019869408149568) (leaf 1144021520621748288))) (.fork (.fork (leaf 918844280247222307) (leaf 918844286085726280)) (.fork (leaf 918844280247222339) (leaf 918844288233209928)))) (.fork (.fork (.fork (leaf 927851479636181027) (leaf 927851485340483656)) (.fork (leaf 927851487487967304) (leaf 954873077803057187))) (.fork (.fork (leaf 954873083104755784) (leaf 954873085252239432)) (.fork (leaf 963880277192015907) (leaf 963880282359513160))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 963880284506996808) (.fork (leaf 1008916274136809507) (leaf 1008916278633300040))) (.fork (.fork (leaf 1008916280780783688) (leaf 1080973869248479267)) (.fork (leaf 1080973872671359048) (leaf 1080973869248479299)))) (.fork (.fork (.fork (leaf 1080973874818842696) (leaf 1117002669690388552)) (.fork (leaf 1117002666804314179) (leaf 1117002671837872200))) (.fork (.fork (leaf 1135017070347386952) (leaf 1144024267454660680)) (.fork (leaf 1144024269602144328) (leaf 927853678659469347))))) (.fork (.fork (.fork (.fork (leaf 954875282128011340) (leaf 954875284275494988)) (.fork (leaf 963882481382768716) (leaf 1008918473160097827))) (.fork (.fork (leaf 1008918477656555596) (leaf 1008918473160097859)) (.fork (leaf 1008918479804039244) (leaf 1080976068271767587)))) (.fork (.fork (.fork (leaf 1080976071694614604) (leaf 1080976068271767619)) (.fork (leaf 1080976073842098252) (leaf 1117004865827602467))) (.fork (.fork (leaf 1117004868713644108) (leaf 1117004865827602499)) (.fork (leaf 1117004870861127756) (leaf 1135019267223158860))))))
def RootsRLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLL
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1135019269370642508) (.fork (leaf 1144026466477916236) (leaf 1144026468625399884))) (.fork (.fork (leaf 954876376337989667) (leaf 954876383787122766)) (.fork (leaf 963883575726948387) (leaf 963883580894396494)))) (.fork (.fork (.fork (leaf 963883575726948419) (leaf 963883583041880142)) (.fork (leaf 1008919572671741987) (leaf 1008919577168183374))) (.fork (.fork (leaf 1008919579315667022) (leaf 1080977167783411747)) (.fork (leaf 1080977171206242382) (leaf 1080977167783411779))))) (.fork (.fork (.fork (.fork (leaf 1080977173353726030) (leaf 1117005965339246627)) (.fork (leaf 1117005968225271886) (leaf 1117005970372755534))) (.fork (.fork (leaf 1135020364117164067) (leaf 1135020366734786638)) (.fork (leaf 1135020364117164099) (leaf 1135020368882270286)))) (.fork (.fork (.fork (leaf 1144027563506122787) (leaf 1144027565989544014)) (.fork (leaf 1144027568137027662) (leaf 963886874261880899))) (.fork (.fork (leaf 963886881576763476) (leaf 1008922875703066708)) (.fork (leaf 1008922877850550356) (leaf 1080980466318344227))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1080980469741125716) (.fork (leaf 1080980466318344259) (leaf 1080980471888609364))) (.fork (.fork (leaf 1117009263874179107) (leaf 1117009266760155220)) (.fork (leaf 1117009263874179139) (leaf 1117009268907638868)))) (.fork (.fork (.fork (leaf 1135023662652096547) (leaf 1135023667417153620)) (.fork (leaf 1144030862041055267) (leaf 1144030864524427348))) (.fork (.fork (leaf 1144030866671910996) (leaf 1008923970718318627)) (.fork (leaf 1008923975214694486) (leaf 1008923970718318659))))) (.fork (.fork (.fork (.fork (leaf 1008923977362178134) (leaf 1080981565829988387)) (.fork (leaf 1080981569252753494) (leaf 1080981565829988419))) (.fork (.fork (leaf 1117010363385823267) (leaf 1117010366271782998)) (.fork (leaf 1117010363385823299) (leaf 1117010368419266646)))) (.fork (.fork (.fork (leaf 1135024766928781398) (leaf 1144031961552699427)) (.fork (leaf 1080987063388209187) (leaf 1080987066810892384))) (.fork (.fork (leaf 1080987063388209219) (leaf 1080987068958376032)) (.fork (leaf 1117015860944044067) (leaf 1117015863829921888))))))
def RootsRLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRL
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1117015860944044099) (leaf 1117015865977405536)) (.fork (leaf 1135030259721961507) (leaf 1135030262339436640))) (.fork (.fork (leaf 1144037459110920227) (leaf 1144037461594194016)) (.fork (leaf 1144037459110920259) (leaf 1144037463741677664)))) (.fork (.fork (.fork (leaf 1117024657037197347) (leaf 1117024659922944112)) (.fork (leaf 1117024657037197379) (leaf 1117024662070427760))) (.fork (.fork (leaf 1135039055815114787) (leaf 1135039055815114819)) (.fork (leaf 1144046255204073507) (leaf 1144046257687216240))))) (.fork (.fork (.fork (.fork (leaf 1144046255204073539) (leaf 1144046259834699888)) (.fork (leaf 1135043453861691427) (leaf 1135043456478969976))) (.fork (.fork (leaf 1135043453861691459) (leaf 1135043458626453624)) (.fork (leaf 1144050653250650147) (leaf 1144050655733727352)))) (.fork (.fork (.fork (leaf 1144050653250650179) (leaf 1144050657881211000)) (.fork (leaf 1144052852273938467) (leaf 5756068777307456864272))) (.fork (.fork (leaf 5829855753602429288464) (leaf 6346364587667236257808)) (.fork (leaf 6420151563962208682000) (leaf 6641512492847125954576))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6715299469142098378768) (.fork (leaf 6862873421732043227152) (leaf 7084234350616960499728))) (.fork (.fork (leaf 7379382255796850196496) (leaf 7526956208386795044880)) (.fork (leaf 7600743184681767469072) (leaf 7822104113566684741648)))) (.fork (.fork (.fork (leaf 7895891089861657165840) (leaf 8264825971336519286800)) (.fork (leaf 8855121781696298680336) (leaf 9150269686876188377104))) (.fork (.fork (leaf 9297843639466133225488) (leaf 9371630615761105649680)) (.fork (leaf 5829873768000938803216) (leaf 6346382602065745772560))))) (.fork (.fork (.fork (.fork (leaf 6420169578360718196752) (leaf 6641530507245635469328)) (.fork (leaf 6715317483540607893520) (leaf 6862891436130552741904))) (.fork (.fork (leaf 7084252365015470014480) (leaf 7379400270195359711248)) (.fork (leaf 7526974222785304559632) (leaf 7600761199080276983824)))) (.fork (.fork (.fork (leaf 7822122127965194256400) (leaf 7895909104260166680592)) (.fork (leaf 8264843985735028801552) (leaf 8855139796094808195088))) (.fork (.fork (leaf 9150287701274697891856) (leaf 9297861653864642740240)) (.fork (leaf 9371648630159615164432) (leaf 6346391609265000529936))))))
def RootsRLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLL
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6420178585559972954128) (.fork (leaf 6641539514444890226704) (leaf 6715326490739862650896))) (.fork (.fork (leaf 6862900443329807499280) (leaf 7084261372214724771856)) (.fork (leaf 7379409277394614468624) (leaf 7526983229984559317008)))) (.fork (.fork (.fork (leaf 7600770206279531741200) (leaf 7822131135164449013776)) (.fork (leaf 7895918111459421437968) (leaf 8264852992934283558928))) (.fork (.fork (leaf 8855148803294062952464) (leaf 9150296708473952649232)) (.fork (leaf 9297870661063897497616) (leaf 9371657637358869921808))))) (.fork (.fork (.fork (.fork (leaf 6420241635954756255760) (leaf 6641602564839673528336)) (.fork (leaf 6715389541134645952528) (leaf 6862963493724590800912))) (.fork (.fork (leaf 7084324422609508073488) (leaf 7379472327789397770256)) (.fork (leaf 7527046280379342618640) (leaf 7600833256674315042832)))) (.fork (.fork (.fork (leaf 7822194185559232315408) (leaf 7895981161854204739600)) (.fork (leaf 8264916043329066860560) (leaf 8855211853688846254096))) (.fork (.fork (leaf 9150359758868735950864) (leaf 9297933711458680799248)) (.fork (leaf 9371720687753653223440) (leaf 6641611572038928285712))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6715398548333900709904) (.fork (leaf 6862972500923845558288) (leaf 7084333429808762830864))) (.fork (.fork (leaf 7379481334988652527632) (leaf 7527055287578597376016)) (.fork (leaf 7600842263873569800208) (leaf 7822203192758487072784)))) (.fork (.fork (.fork (leaf 7895990169053459496976) (leaf 8264925050528321617936)) (.fork (leaf 8855220860888101011472) (leaf 9150368766067990708240))) (.fork (.fork (leaf 9297942718657935556624) (leaf 9371729694952907980816)) (.fork (leaf 6715425569931664982032) (leaf 6862999522521609830416))))) (.fork (.fork (.fork (.fork (leaf 7084360451406527102992) (leaf 7379508356586416799760)) (.fork (leaf 7527082309176361648144) (leaf 7600869285471334072336))) (.fork (.fork (leaf 7822230214356251344912) (leaf 7896017190651223769104)) (.fork (leaf 8264952072126085890064) (leaf 8855247882485865283600)))) (.fork (.fork (.fork (leaf 9150395787665754980368) (leaf 9297969740255699828752)) (.fork (leaf 9371756716550672252944) (leaf 6863008529720864587792))) (.fork (.fork (leaf 7084369458605781860368) (leaf 7379517363785671557136)) (.fork (leaf 7527091316375616405520) (leaf 7600878292670588829712))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822239221555506102288) (leaf 7896026197850478526480)) (.fork (leaf 8264961079325340647440) (leaf 8855256889685120040976))) (.fork (.fork (leaf 9150404794865009737744) (leaf 9297978747454954586128)) (.fork (leaf 9371765723749927010320) (leaf 7084387473004291375120)))) (.fork (.fork (.fork (leaf 7379535378184181071888) (leaf 7527109330774125920272)) (.fork (leaf 7600896307069098344464) (leaf 7822257235954015617040))) (.fork (.fork (leaf 7896044212248988041232) (leaf 8264979093723850162192)) (.fork (leaf 8855274904083629555728) (leaf 9150422809263519252496))))) (.fork (.fork (.fork (.fork (leaf 9297996761853464100880) (leaf 9371783738148436525072)) (.fork (leaf 7379562399781945344016) (leaf 7527136352371890192400))) (.fork (.fork (leaf 7600923328666862616592) (leaf 7822284257551779889168)) (.fork (leaf 7896071233846752313360) (leaf 8265006115321614434320)))) (.fork (.fork (.fork (leaf 8855301925681393827856) (leaf 9150449830861283524624)) (.fork (leaf 9298023783451228373008) (leaf 9371810759746200797200))) (.fork (.fork (leaf 7527172381168909221904) (leaf 7600959357463881646096)) (.fork (leaf 7822320286348798918672) (leaf 7896107262643771342864))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265042144118633463824) (.fork (leaf 8855337954478412857360) (leaf 9150485859658302554128))) (.fork (.fork (leaf 9298059812248247402512) (leaf 9371846788543219826704)) (.fork (leaf 7600977371862391160848) (leaf 7822338300747308433424)))) (.fork (.fork (.fork (leaf 7896125277042280857616) (leaf 8265060158517142978576)) (.fork (leaf 8855355968876922372112) (leaf 9150503874056812068880))) (.fork (.fork (leaf 9298077826646756917264) (leaf 9371864802941729341456)) (.fork (leaf 7822347307946563190800) (leaf 7896134284241535614992))))) (.fork (.fork (.fork (.fork (leaf 8265069165716397735952) (leaf 8855364976076177129488)) (.fork (leaf 9150512881256066826256) (leaf 9298086833846011674640))) (.fork (.fork (leaf 9371873810140984098832) (leaf 7896161305839299887120)) (.fork (leaf 8265096187314162008080) (leaf 8855391997673941401616)))) (.fork (.fork (.fork (leaf 9150539902853831098384) (leaf 9298113855443775946768)) (.fork (leaf 9371900831738748370960) (leaf 8265105194513416765456))) (.fork (.fork (leaf 8855401004873196158992) (leaf 9150548910053085855760)) (.fork (leaf 9298122862643030704144) (leaf 9371909838938003128336))))))
def RootsRRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLL
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855446040869469945872) (.fork (leaf 9150593946049359642640) (leaf 9298167898639304491024))) (.fork (.fork (leaf 9371954874934276915216) (leaf 9150666003643397701648)) (.fork (leaf 9298239956233342550032) (leaf 9372026932528314974224)))) (.fork (.fork (.fork (leaf 9298275985030361579536) (leaf 9372062961325334003728)) (.fork (leaf 9372080975723843518480) (leaf 5829873772398985314328))) (.fork (.fork (leaf 6346382606463792283672) (leaf 6420169582758764707864)) (.fork (leaf 6641530511643681980440) (leaf 6715317487938654404632))))) (.fork (.fork (.fork (.fork (leaf 6862891440528599253016) (leaf 7084252369413516525592)) (.fork (leaf 7379400274593406222360) (leaf 7526974227183351070744))) (.fork (.fork (leaf 7600761203478323494936) (leaf 7822122132363240767512)) (.fork (leaf 7895909108658213191704) (leaf 8264843990133075312664)))) (.fork (.fork (.fork (leaf 8855139800492854706200) (leaf 9150287705672744402968)) (.fork (leaf 9297861658262689251352) (leaf 9371648634557661675544))) (.fork (.fork (leaf 6346391613663047041048) (leaf 6420178589958019465240)) (.fork (leaf 6641539518842936737816) (leaf 6715326495137909162008))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6862900447727854010392) (.fork (leaf 7084261376612771282968) (leaf 7379409281792660979736))) (.fork (.fork (leaf 7526983234382605828120) (leaf 7600770210677578252312)) (.fork (leaf 7822131139562495524888) (leaf 7895918115857467949080)))) (.fork (.fork (.fork (leaf 8264852997332330070040) (leaf 8855148807692109463576)) (.fork (leaf 9150296712871999160344) (leaf 9297870665461944008728))) (.fork (.fork (leaf 9371657641756916432920) (leaf 6420241640352802766872)) (.fork (leaf 6641602569237720039448) (leaf 6715389545532692463640))))) (.fork (.fork (.fork (.fork (leaf 6862963498122637312024) (leaf 7084324427007554584600)) (.fork (leaf 7379472332187444281368) (leaf 7527046284777389129752))) (.fork (.fork (leaf 7600833261072361553944) (leaf 7822194189957278826520)) (.fork (leaf 7895981166252251250712) (leaf 8264916047727113371672)))) (.fork (.fork (.fork (leaf 8855211858086892765208) (leaf 9150359763266782461976)) (.fork (leaf 9297933715856727310360) (leaf 9371720692151699734552))) (.fork (.fork (leaf 6641611576436974796824) (leaf 6715398552731947221016)) (.fork (leaf 6862972505321892069400) (leaf 7084333434206809341976))))))
def RootsRRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRL
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7379481339386699038744) (.fork (leaf 7527055291976643887128) (leaf 7600842268271616311320))) (.fork (.fork (leaf 7822203197156533583896) (leaf 8264925054926368129048)) (.fork (leaf 8855220865286147522584) (leaf 9150368770466037219352)))) (.fork (.fork (.fork (leaf 9297942723055982067736) (leaf 9371729699350954491928)) (.fork (leaf 6715425574329711493144) (leaf 6862999526919656341528))) (.fork (.fork (leaf 7527082313574408159256) (leaf 7600869289869380583448)) (.fork (leaf 7822230218754297856024) (leaf 7896017195049270280216))))) (.fork (.fork (.fork (.fork (leaf 8264952076524132401176) (leaf 8855247886883911794712)) (.fork (leaf 9150395792063801491480) (leaf 9297969744653746339864))) (.fork (.fork (leaf 9371756720948718764056) (leaf 6863008534118911098904)) (.fork (leaf 7084369463003828371480) (leaf 7379517368183718068248)))) (.fork (.fork (.fork (leaf 7527091320773662916632) (leaf 7600878297068635340824)) (.fork (leaf 7822239225953552613400) (leaf 7896026202248525037592))) (.fork (.fork (leaf 8264961083723387158552) (leaf 8855256894083166552088)) (.fork (leaf 9150404799263056248856) (leaf 9297978751853001097240))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371765728147973521432) (.fork (leaf 7084387477402337886232) (leaf 7379535382582227583000))) (.fork (.fork (leaf 7527109335172172431384) (leaf 7600896311467144855576)) (.fork (leaf 7822257240352062128152) (leaf 7896044216647034552344)))) (.fork (.fork (.fork (leaf 8264979098121896673304) (leaf 8855274908481676066840)) (.fork (leaf 9150422813661565763608) (leaf 9297996766251510611992))) (.fork (.fork (leaf 7379562404179991855128) (leaf 7527136356769936703512)) (.fork (leaf 7600923333064909127704) (leaf 7822284261949826400280))))) (.fork (.fork (.fork (.fork (leaf 7896071238244798824472) (leaf 8265006119719660945432)) (.fork (leaf 8855301930079440338968) (leaf 9150449835259330035736))) (.fork (.fork (leaf 9298023787849274884120) (leaf 9371810764144247308312)) (.fork (leaf 7527172385566955733016) (leaf 7600959361861928157208)))) (.fork (.fork (.fork (leaf 7822320290746845429784) (leaf 7896107267041817853976)) (.fork (leaf 8265042148516679974936) (leaf 8855337958876459368472))) (.fork (.fork (leaf 9150485864056349065240) (leaf 9298059816646293913624)) (.fork (leaf 9371846792941266337816) (leaf 7600977376260437671960))))))
def RootsRRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLL
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822338305145354944536) (.fork (leaf 7896125281440327368728) (leaf 8265060162915189489688))) (.fork (.fork (leaf 8855355973274968883224) (leaf 9150503878454858579992)) (.fork (leaf 9298077831044803428376) (leaf 9371864807339775852568)))) (.fork (.fork (.fork (leaf 7822347312344609701912) (leaf 7896134288639582126104)) (.fork (leaf 8265069170114444247064) (leaf 8855364980474223640600))) (.fork (.fork (leaf 9150512885654113337368) (leaf 9298086838244058185752)) (.fork (leaf 9371873814539030609944) (leaf 7896161310237346398232))))) (.fork (.fork (.fork (.fork (leaf 8265096191712208519192) (leaf 8855392002071987912728)) (.fork (leaf 9150539907251877609496) (leaf 9298113859841822457880))) (.fork (.fork (leaf 9371900836136794882072) (leaf 8265105198911463276568)) (.fork (leaf 8855401009271242670104) (leaf 9150548914451132366872)))) (.fork (.fork (.fork (leaf 9298122867041077215256) (leaf 9371909843336049639448)) (.fork (leaf 8855446045267516456984) (leaf 9150593950447406153752))) (.fork (.fork (leaf 9298167903037351002136) (leaf 9371954879332323426328)) (.fork (leaf 9150666008041444212760) (leaf 9298239960631389061144))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372026936926361485336) (.fork (leaf 9298275989428408090648) (leaf 9372062965723380514840))) (.fork (.fork (leaf 9372080980121890029592) (leaf 6346391615862070296604)) (.fork (leaf 6420178592157042720796) (leaf 6641539521041959993372)))) (.fork (.fork (.fork (leaf 6715326497336932417564) (leaf 6862900449926877265948)) (.fork (leaf 7084261378811794538524) (leaf 7379409283991684235292))) (.fork (.fork (leaf 7526983236581629083676) (leaf 7600770212876601507868)) (.fork (leaf 7822131141761518780444) (leaf 7895918118056491204636))))) (.fork (.fork (.fork (.fork (leaf 8264852999531353325596) (leaf 8855148809891132719132)) (.fork (leaf 9150296715071022415900) (leaf 9297870667660967264284))) (.fork (.fork (leaf 9371657643955939688476) (leaf 6420241642551826022428)) (.fork (leaf 6641602571436743295004) (leaf 6715389547731715719196)))) (.fork (.fork (.fork (leaf 6862963500321660567580) (leaf 7084324429206577840156)) (.fork (leaf 7379472334386467536924) (leaf 7527046286976412385308))) (.fork (.fork (leaf 7600833263271384809500) (leaf 7822194192156302082076)) (.fork (leaf 7895981168451274506268) (leaf 8264916049926136627228))))))
def RootsRRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRL
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855211860285916020764) (leaf 9150359765465805717532)) (.fork (leaf 9297933718055750565916) (leaf 9371720694350722990108))) (.fork (.fork (leaf 6862972507520915324956) (leaf 7084333436405832597532)) (.fork (leaf 7379481341585722294300) (leaf 7527055294175667142684)))) (.fork (.fork (.fork (leaf 7600842270470639566876) (leaf 7822203199355556839452)) (.fork (leaf 7895990175650529263644) (leaf 8264925057125391384604))) (.fork (.fork (leaf 8855220867485170778140) (leaf 9150368772665060474908)) (.fork (leaf 9297942725255005323292) (leaf 9371729701549977747484))))) (.fork (.fork (.fork (.fork (leaf 6715425576528734748700) (leaf 6862999529118679597084)) (.fork (leaf 7084360458003596869660) (leaf 7379508363183486566428))) (.fork (.fork (leaf 7527082315773431414812) (leaf 7600869292068403839004)) (.fork (leaf 7822230220953321111580) (leaf 7896017197248293535772)))) (.fork (.fork (.fork (leaf 8264952078723155656732) (leaf 8855247889082935050268)) (.fork (leaf 9150395794262824747036) (leaf 9297969746852769595420))) (.fork (.fork (leaf 9371756723147742019612) (leaf 6863008536317934354460)) (.fork (leaf 7084369465202851627036) (leaf 7379517370382741323804))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600878299267658596380) (.fork (leaf 7822239228152575868956) (leaf 7896026204447548293148))) (.fork (.fork (leaf 8264961085922410414108) (leaf 8855256896282189807644)) (.fork (leaf 9150404801462079504412) (leaf 9297978754052024352796)))) (.fork (.fork (.fork (leaf 9371765730346996776988) (leaf 7084387479601361141788)) (.fork (leaf 7379535384781250838556) (leaf 7527109337371195686940))) (.fork (.fork (leaf 7822257242551085383708) (leaf 7896044218846057807900)) (.fork (leaf 8264979100320919928860) (leaf 8855274910680699322396))))) (.fork (.fork (.fork (.fork (leaf 9150422815860589019164) (leaf 9297996768450533867548)) (.fork (leaf 9371783744745506291740) (leaf 7379562406379015110684))) (.fork (.fork (leaf 7527136358968959959068) (leaf 7600923335263932383260)) (.fork (leaf 7822284264148849655836) (leaf 7896071240443822080028)))) (.fork (.fork (.fork (leaf 8265006121918684200988) (leaf 8855301932278463594524)) (.fork (leaf 9150449837458353291292) (leaf 9298023790048298139676))) (.fork (.fork (leaf 9371810766343270563868) (leaf 7527172387765978988572)) (.fork (leaf 7600959364060951412764) (leaf 7822320292945868685340))))))
def RootsRRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLL
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896107269240841109532) (.fork (leaf 8265042150715703230492) (leaf 8855337961075482624028))) (.fork (.fork (leaf 9150485866255372320796) (leaf 9298059818845317169180)) (.fork (leaf 9371846795140289593372) (leaf 7600977378459460927516)))) (.fork (.fork (.fork (leaf 7822338307344378200092) (leaf 7896125283639350624284)) (.fork (leaf 8265060165114212745244) (leaf 8855355975473992138780))) (.fork (.fork (leaf 9150503880653881835548) (leaf 9298077833243826683932)) (.fork (leaf 9371864809538799108124) (leaf 7822347314543632957468))))) (.fork (.fork (.fork (.fork (leaf 7896134290838605381660) (leaf 8265069172313467502620)) (.fork (leaf 8855364982673246896156) (leaf 9150512887853136592924))) (.fork (.fork (leaf 9298086840443081441308) (leaf 9371873816738053865500)) (.fork (leaf 7896161312436369653788) (leaf 8265096193911231774748)))) (.fork (.fork (.fork (leaf 8855392004271011168284) (leaf 9150539909450900865052)) (.fork (leaf 9371900838335818137628) (leaf 8265105201110486532124))) (.fork (.fork (leaf 8855401011470265925660) (leaf 9150548916650155622428)) (.fork (leaf 9298122869240100470812) (leaf 9371909845535072895004))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855446047466539712540) (.fork (leaf 9150593952646429409308) (leaf 9298167905236374257692))) (.fork (.fork (leaf 9371954881531346681884) (leaf 9150666010240467468316)) (.fork (leaf 9298239962830412316700) (leaf 9372026939125384740892)))) (.fork (.fork (.fork (leaf 9298275991627431346204) (leaf 9372062967922403770396)) (.fork (leaf 9372080982320913285148) (leaf 6420241643651337650206))) (.fork (.fork (leaf 6715389548831227346974) (leaf 6862963501421172195358)) (.fork (leaf 7084324430306089467934) (leaf 7379472335485979164702))))) (.fork (.fork (.fork (.fork (leaf 7527046288075924013086) (leaf 7822194193255813709854)) (.fork (leaf 8264916051025648255006) (leaf 8855211861385427648542))) (.fork (.fork (leaf 9150359766565317345310) (leaf 9297933719155262193694)) (.fork (leaf 9371720695450234617886) (leaf 6641611579735509680158)))) (.fork (.fork (.fork (leaf 6715398556030482104350) (leaf 6862972508620426952734)) (.fork (leaf 7084333437505344225310) (leaf 7379481342685233922078))) (.fork (.fork (leaf 7527055295275178770462) (leaf 7600842271570151194654)) (.fork (leaf 7822203200455068467230) (leaf 7895990176750040891422))))))
def RootsRRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRL
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8264925058224903012382) (leaf 8855220868584682405918)) (.fork (leaf 9150368773764572102686) (leaf 9297942726354516951070))) (.fork (.fork (leaf 9371729702649489375262) (leaf 6715425577628246376478)) (.fork (leaf 6862999530218191224862) (leaf 7084360459103108497438)))) (.fork (.fork (.fork (leaf 7379508364282998194206) (leaf 7527082316872943042590)) (.fork (leaf 7600869293167915466782) (leaf 7822230222052832739358))) (.fork (.fork (leaf 7896017198347805163550) (leaf 8264952079822667284510)) (.fork (leaf 8855247890182446678046) (leaf 9150395795362336374814))))) (.fork (.fork (.fork (.fork (leaf 9297969747952281223198) (leaf 9371756724247253647390)) (.fork (leaf 6863008537417445982238) (leaf 7084369466302363254814))) (.fork (.fork (leaf 7379517371482252951582) (leaf 7527091324072197799966)) (.fork (leaf 7600878300367170224158) (leaf 7822239229252087496734)))) (.fork (.fork (.fork (leaf 7896026205547059920926) (leaf 8264961087021922041886)) (.fork (leaf 8855256897381701435422) (leaf 9150404802561591132190))) (.fork (.fork (leaf 9297978755151535980574) (leaf 9371765731446508404766)) (.fork (leaf 7084387480700872769566) (leaf 7379535385880762466334))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527109338470707314718) (.fork (leaf 7600896314765679738910) (leaf 7822257243650597011486))) (.fork (.fork (leaf 8264979101420431556638) (leaf 8855274911780210950174)) (.fork (leaf 9150422816960100646942) (leaf 9297996769550045495326)))) (.fork (.fork (.fork (leaf 7379562407478526738462) (leaf 7527136360068471586846)) (.fork (leaf 7600923336363444011038) (leaf 7822284265248361283614))) (.fork (.fork (leaf 7896071241543333707806) (leaf 8265006123018195828766)) (.fork (leaf 8855301933377975222302) (leaf 9150449838557864919070))))) (.fork (.fork (.fork (.fork (leaf 9298023791147809767454) (leaf 9371810767442782191646)) (.fork (leaf 7527172388865490616350) (leaf 7600959365160463040542))) (.fork (.fork (leaf 7822320294045380313118) (leaf 7896107270340352737310)) (.fork (leaf 8265042151815214858270) (leaf 8855337962174994251806)))) (.fork (.fork (.fork (leaf 9150485867354883948574) (leaf 9298059819944828796958)) (.fork (leaf 9371846796239801221150) (leaf 7600977379558972555294))) (.fork (.fork (leaf 7822338308443889827870) (leaf 7896125284738862252062)) (.fork (leaf 8265060166213724373022) (leaf 8855355976573503766558))))))
def RootsRRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLL
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150503881753393463326) (.fork (leaf 9298077834343338311710) (leaf 9371864810638310735902))) (.fork (.fork (leaf 7822347315643144585246) (leaf 7896134291938117009438)) (.fork (leaf 8265069173412979130398) (leaf 8855364983772758523934)))) (.fork (.fork (.fork (leaf 9150512888952648220702) (leaf 9298086841542593069086)) (.fork (leaf 9371873817837565493278) (leaf 7896161313535881281566))) (.fork (.fork (leaf 8265096195010743402526) (leaf 8855392005370522796062)) (.fork (leaf 9150539910550412492830) (leaf 9298113863140357341214))))) (.fork (.fork (.fork (.fork (leaf 9371900839435329765406) (leaf 8265105202209998159902)) (.fork (leaf 8855401012569777553438) (leaf 9150548917749667250206))) (.fork (.fork (leaf 9298122870339612098590) (leaf 9371909846634584522782)) (.fork (leaf 8855446048566051340318) (leaf 9150593953745941037086)))) (.fork (.fork (.fork (leaf 9298167906335885885470) (leaf 9371954882630858309662)) (.fork (leaf 9150666011339979096094) (leaf 9298239963929923944478))) (.fork (.fork (leaf 9372026940224896368670) (leaf 9298275992726942973982)) (.fork (leaf 9372062969021915398174) (leaf 9372080983420424912926))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6641611587432091074604) (.fork (leaf 6715398563727063498796) (leaf 6862972516317008347180))) (.fork (.fork (leaf 7084333445201925619756) (leaf 7379481350381815316524)) (.fork (leaf 7527055302971760164908) (leaf 7600842279266732589100)))) (.fork (.fork (.fork (leaf 7895990184446622285868) (leaf 8264925065921484406828)) (.fork (leaf 8855220876281263800364) (leaf 9150368781461153497132))) (.fork (.fork (leaf 9297942734051098345516) (leaf 9371729710346070769708)) (.fork (leaf 6715425585324827770924) (leaf 6862999537914772619308))))) (.fork (.fork (.fork (.fork (leaf 7084360466799689891884) (leaf 7379508371979579588652)) (.fork (leaf 7527082324569524437036) (leaf 7896017206044386557996))) (.fork (.fork (leaf 8264952087519248678956) (leaf 8855247897879028072492)) (.fork (leaf 9150395803058917769260) (leaf 9297969755648862617644)))) (.fork (.fork (.fork (leaf 9371756731943835041836) (leaf 7084369473998944649260)) (.fork (leaf 7379517379178834346028) (leaf 7527091331768779194412))) (.fork (.fork (leaf 7600878308063751618604) (leaf 7822239236948668891180)) (.fork (leaf 7896026213243641315372) (leaf 8264961094718503436332))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855256905078282829868) (leaf 9150404810258172526636)) (.fork (leaf 9297978762848117375020) (leaf 9371765739143089799212))) (.fork (.fork (leaf 7084387488397454164012) (leaf 7527109346167288709164)) (.fork (leaf 7600896322462261133356) (leaf 7822257251347178405932)))) (.fork (.fork (.fork (leaf 7896044227642150830124) (leaf 8264979109117012951084)) (.fork (leaf 8855274919476792344620) (leaf 9150422824656682041388))) (.fork (.fork (leaf 9297996777246626889772) (leaf 9371783753541599313964)) (.fork (leaf 7379562415175108132908) (leaf 7527136367765052981292))))) (.fork (.fork (.fork (.fork (leaf 7600923344060025405484) (leaf 7822284272944942678060)) (.fork (leaf 7896071249239915102252) (leaf 8265006130714777223212))) (.fork (.fork (leaf 8855301941074556616748) (leaf 9150449846254446313516)) (.fork (leaf 9298023798844391161900) (leaf 9371810775139363586092)))) (.fork (.fork (.fork (leaf 7527172396562072010796) (leaf 7600959372857044434988)) (.fork (leaf 7822320301741961707564) (leaf 7896107278036934131756))) (.fork (.fork (leaf 8265042159511796252716) (leaf 8855337969871575646252)) (.fork (leaf 9150485875051465343020) (leaf 9298059827641410191404))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371846803936382615596) (.fork (leaf 7600977387255553949740) (leaf 7822338316140471222316))) (.fork (.fork (leaf 7896125292435443646508) (leaf 8265060173910305767468)) (.fork (leaf 8855355984270085161004) (leaf 9150503889449974857772)))) (.fork (.fork (.fork (leaf 9298077842039919706156) (leaf 9371864818334892130348)) (.fork (leaf 7822347323339725979692) (leaf 7896134299634698403884))) (.fork (.fork (leaf 8265069181109560524844) (leaf 8855364991469339918380)) (.fork (leaf 9150512896649229615148) (leaf 9298086849239174463532))))) (.fork (.fork (.fork (.fork (leaf 9371873825534146887724) (leaf 7896161321232462676012)) (.fork (leaf 8855392013067104190508) (leaf 9150539918246993887276))) (.fork (.fork (leaf 9298113870836938735660) (leaf 9371900847131911159852)) (.fork (leaf 8265105209906579554348) (leaf 8855401020266358947884)))) (.fork (.fork (.fork (leaf 9150548925446248644652) (leaf 9298122878036193493036)) (.fork (leaf 9371909854331165917228) (leaf 8855446056262632734764))) (.fork (.fork (leaf 9150593961442522431532) (leaf 9298167914032467279916)) (.fork (leaf 9371954890327439704108) (leaf 9150666019036560490540))))))
def RootsRRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLL
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298239971626505338924) (.fork (leaf 9372026947921477763116) (leaf 9298276000423524368428))) (.fork (.fork (leaf 9372062976718496792620) (leaf 9372080991117006307372)) (.fork (leaf 6715425586424339398702) (leaf 6862999539014284247086)))) (.fork (.fork (.fork (leaf 7084360467899201519662) (leaf 7379508373079091216430)) (.fork (leaf 7527082325669036064814) (leaf 7600869301964008489006))) (.fork (.fork (leaf 7822230230848925761582) (leaf 7896017207143898185774)) (.fork (leaf 8264952088618760306734) (leaf 8855247898978539700270))))) (.fork (.fork (.fork (.fork (leaf 9150395804158429397038) (leaf 9297969756748374245422)) (.fork (leaf 9371756733043346669614) (leaf 6863008546213539004462))) (.fork (.fork (leaf 7084369475098456277038) (leaf 7527091332868290822190)) (.fork (leaf 7600878309163263246382) (leaf 7822239238048180518958)))) (.fork (.fork (.fork (leaf 7896026214343152943150) (leaf 8264961095818015064110)) (.fork (leaf 8855256906177794457646) (leaf 9150404811357684154414))) (.fork (.fork (leaf 9297978763947629002798) (leaf 9371765740242601426990)) (.fork (leaf 7084387489496965791790) (leaf 7379535394676855488558))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527109347266800336942) (.fork (leaf 7600896323561772761134) (leaf 7822257252446690033710))) (.fork (.fork (leaf 7896044228741662457902) (leaf 8264979110216524578862)) (.fork (leaf 8855274920576303972398) (leaf 9150422825756193669166)))) (.fork (.fork (.fork (leaf 9297996778346138517550) (leaf 9371783754641110941742)) (.fork (leaf 7379562416274619760686) (leaf 7527136368864564609070))) (.fork (.fork (leaf 7600923345159537033262) (leaf 7822284274044454305838)) (.fork (leaf 7896071250339426730030) (leaf 8265006131814288850990))))) (.fork (.fork (.fork (.fork (leaf 8855301942174068244526) (leaf 9150449847353957941294)) (.fork (leaf 9298023799943902789678) (leaf 9371810776238875213870))) (.fork (.fork (leaf 7527172397661583638574) (leaf 7600959373956556062766)) (.fork (leaf 7822320302841473335342) (leaf 7896107279136445759534)))) (.fork (.fork (.fork (leaf 8265042160611307880494) (leaf 8855337970971087274030)) (.fork (leaf 9150485876150976970798) (leaf 9298059828740921819182))) (.fork (.fork (leaf 9371846805035894243374) (leaf 7600977388355065577518)) (.fork (leaf 7896125293534955274286) (leaf 8265060175009817395246))))))
def RootsRRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRL
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855355985369596788782) (.fork (leaf 9150503890549486485550) (leaf 9298077843139431333934))) (.fork (.fork (leaf 9371864819434403758126) (leaf 7822347324439237607470)) (.fork (leaf 7896134300734210031662) (leaf 8265069182209072152622)))) (.fork (.fork (.fork (leaf 8855364992568851546158) (leaf 9150512897748741242926)) (.fork (leaf 9298086850338686091310) (leaf 9371873826633658515502))) (.fork (.fork (leaf 7896161322331974303790) (leaf 8265096203806836424750)) (.fork (leaf 8855392014166615818286) (leaf 9150539919346505515054))))) (.fork (.fork (.fork (.fork (leaf 9298113871936450363438) (leaf 9371900848231422787630)) (.fork (leaf 8265105211006091182126) (leaf 8855401021365870575662))) (.fork (.fork (leaf 9150548926545760272430) (leaf 9298122879135705120814)) (.fork (leaf 9371909855430677545006) (leaf 8855446057362144362542)))) (.fork (.fork (.fork (leaf 9150593962542034059310) (leaf 9298167915131978907694)) (.fork (leaf 9371954891426951331886) (leaf 9150666020136072118318))) (.fork (.fork (leaf 9298239972726016966702) (leaf 9372026949020989390894)) (.fork (leaf 9298276001523035996206) (leaf 9372062977818008420398))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372080992216517935150) (.fork (leaf 6863008549512073887796) (leaf 7084369478396991160372))) (.fork (.fork (leaf 7379517383576880857140) (leaf 7527091336166825705524)) (.fork (leaf 7600878312461798129716) (leaf 7822239241346715402292)))) (.fork (.fork (.fork (leaf 7896026217641687826484) (leaf 8264961099116549947444)) (.fork (leaf 8855256909476329340980) (leaf 9150404814656219037748))) (.fork (.fork (leaf 9297978767246163886132) (leaf 9371765743541136310324)) (.fork (leaf 7084387492795500675124) (leaf 7379535397975390371892))))) (.fork (.fork (.fork (.fork (leaf 7527109350565335220276) (leaf 7600896326860307644468)) (.fork (leaf 7822257255745224917044) (leaf 7896044232040197341236))) (.fork (.fork (leaf 8264979113515059462196) (leaf 8855274923874838855732)) (.fork (leaf 9150422829054728552500) (leaf 9297996781644673400884)))) (.fork (.fork (.fork (leaf 7379562419573154644020) (leaf 7600923348458071916596)) (.fork (leaf 7822284277342989189172) (leaf 7896071253637961613364))) (.fork (.fork (leaf 8265006135112823734324) (leaf 8855301945472603127860)) (.fork (leaf 9150449850652492824628) (leaf 9298023803242437673012))))))
def RootsRRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLL
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810779537410097204) (.fork (leaf 7527172400960118521908) (leaf 7600959377255090946100))) (.fork (.fork (leaf 7822320306140008218676) (leaf 7896107282434980642868)) (.fork (leaf 8265042163909842763828) (leaf 8855337974269622157364)))) (.fork (.fork (.fork (leaf 9150485879449511854132) (leaf 9298059832039456702516)) (.fork (leaf 9371846808334429126708) (leaf 7600977391653600460852))) (.fork (.fork (leaf 7822338320538517733428) (leaf 7896125296833490157620)) (.fork (leaf 8265060178308352278580) (leaf 8855355988668131672116))))) (.fork (.fork (.fork (.fork (leaf 9150503893848021368884) (leaf 9298077846437966217268)) (.fork (leaf 9371864822732938641460) (leaf 7822347327737772490804))) (.fork (.fork (leaf 7896134304032744914996) (leaf 8265069185507607035956)) (.fork (leaf 8855364995867386429492) (leaf 9150512901047276126260)))) (.fork (.fork (.fork (leaf 9298086853637220974644) (leaf 9371873829932193398836)) (.fork (leaf 7896161325630509187124) (leaf 8265096207105371308084))) (.fork (.fork (leaf 8855392017465150701620) (leaf 9150539922645040398388)) (.fork (leaf 9371900851529957670964) (leaf 8265105214304626065460))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855401024664405458996) (.fork (leaf 9150548929844295155764) (leaf 9298122882434240004148))) (.fork (.fork (leaf 9371909858729212428340) (leaf 8855446060660679245876)) (.fork (leaf 9150593965840568942644) (leaf 9298167918430513791028)))) (.fork (.fork (.fork (leaf 9371954894725486215220) (leaf 9150666023434607001652)) (.fork (leaf 9298239976024551850036) (leaf 9372026952319524274228))) (.fork (.fork (leaf 9298276004821570879540) (leaf 9372062981116543303732)) (.fork (leaf 9372080995515052818484) (leaf 7084387493895012302902))))) (.fork (.fork (.fork (.fork (leaf 7379535399074901999670) (leaf 7527109351664846848054)) (.fork (leaf 7822257256844736544822) (leaf 7896044233139708969014))) (.fork (.fork (leaf 8264979114614571089974) (leaf 8855274924974350483510)) (.fork (leaf 9150422830154240180278) (leaf 9297996782744185028662)))) (.fork (.fork (.fork (leaf 9371783759039157452854) (leaf 7379562420672666271798)) (.fork (leaf 7527136373262611120182) (leaf 7600923349557583544374))) (.fork (.fork (leaf 7822284278442500816950) (leaf 7896071254737473241142)) (.fork (leaf 8265006136212335362102) (leaf 8855301946572114755638))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150449851752004452406) (leaf 9298023804341949300790)) (.fork (leaf 9371810780636921724982) (leaf 7527172402059630149686))) (.fork (.fork (leaf 7600959378354602573878) (leaf 7822320307239519846454)) (.fork (leaf 7896107283534492270646) (leaf 8265042165009354391606)))) (.fork (.fork (.fork (leaf 8855337975369133785142) (leaf 9150485880549023481910)) (.fork (leaf 9298059833138968330294) (leaf 9371846809433940754486))) (.fork (.fork (leaf 7600977392753112088630) (leaf 7822338321638029361206)) (.fork (leaf 7896125297933001785398) (leaf 8265060179407863906358))))) (.fork (.fork (.fork (.fork (leaf 8855355989767643299894) (leaf 9150503894947532996662)) (.fork (leaf 9298077847537477845046) (leaf 9371864823832450269238))) (.fork (.fork (leaf 7822347328837284118582) (leaf 7896134305132256542774)) (.fork (leaf 8265069186607118663734) (leaf 8855364996966898057270)))) (.fork (.fork (.fork (leaf 9150512902146787754038) (leaf 9298086854736732602422)) (.fork (leaf 9371873831031705026614) (leaf 7896161326730020814902))) (.fork (.fork (leaf 8265096208204882935862) (leaf 8855392018564662329398)) (.fork (leaf 9150539923744552026166) (leaf 9298113876334496874550))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371900852629469298742) (.fork (leaf 8265105215404137693238) (leaf 8855401025763917086774))) (.fork (.fork (leaf 9150548930943806783542) (leaf 9298122883533751631926)) (.fork (leaf 9371909859828724056118) (leaf 8855446061760190873654)))) (.fork (.fork (.fork (leaf 9150593966940080570422) (leaf 9298167919530025418806)) (.fork (leaf 9371954895824997842998) (leaf 9150666024534118629430))) (.fork (.fork (leaf 9298239977124063477814) (leaf 9372026953419035902006)) (.fork (leaf 9298276005921082507318) (leaf 9372062982216054931510))))) (.fork (.fork (.fork (.fork (leaf 9372080996614564446262) (leaf 7379562422871689527354)) (.fork (leaf 7527136375461634375738) (leaf 7600923351756606799930))) (.fork (.fork (leaf 7822284280641524072506) (leaf 7896071256936496496698)) (.fork (leaf 8265006138411358617658) (leaf 8855301948771138011194)))) (.fork (.fork (.fork (leaf 9150449853951027707962) (leaf 9298023806540972556346)) (.fork (leaf 9371810782835944980538) (leaf 7527172404258653405242))) (.fork (.fork (leaf 7600959380553625829434) (leaf 7822320309438543102010)) (.fork (leaf 7896107285733515526202) (leaf 8265042167208377647162))))))
def RootsRRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLL
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855337977568157040698) (.fork (leaf 9150485882748046737466) (leaf 9298059835337991585850))) (.fork (.fork (leaf 9371846811632964010042) (leaf 7600977394952135344186)) (.fork (leaf 7822338323837052616762) (leaf 7896125300132025040954)))) (.fork (.fork (.fork (leaf 8265060181606887161914) (leaf 8855355991966666555450)) (.fork (leaf 9150503897146556252218) (leaf 9298077849736501100602))) (.fork (.fork (leaf 9371864826031473524794) (leaf 7896134307331279798330)) (.fork (leaf 8265069188806141919290) (leaf 8855364999165921312826))))) (.fork (.fork (.fork (.fork (leaf 9150512904345811009594) (leaf 9371873833230728282170)) (.fork (leaf 8265096210403906191418) (leaf 8855392020763685584954))) (.fork (.fork (leaf 9150539925943575281722) (leaf 9298113878533520130106)) (.fork (leaf 9371900854828492554298) (leaf 8265105217603160948794)))) (.fork (.fork (.fork (leaf 8855401027962940342330) (leaf 9150548933142830039098)) (.fork (leaf 9371909862027747311674) (leaf 8855446063959214129210))) (.fork (.fork (leaf 9150593969139103825978) (leaf 9298167921729048674362)) (.fork (leaf 9371954898024021098554) (leaf 9150666026733141884986))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298239979323086733370) (.fork (leaf 9372026955618059157562) (leaf 9298276008120105762874))) (.fork (.fork (leaf 9372062984415078187066) (leaf 9372080998813587701818)) (.fork (leaf 7527172407557188288576) (leaf 7600959383852160712768)))) (.fork (.fork (.fork (leaf 7822320312737077985344) (leaf 7896107289032050409536)) (.fork (leaf 8265042170506912530496) (leaf 8855337980866691924032))) (.fork (.fork (leaf 9150485886046581620800) (leaf 9298059838636526469184)) (.fork (leaf 9371846814931498893376) (leaf 7600977398250670227520))))) (.fork (.fork (.fork (.fork (leaf 7822338327135587500096) (leaf 7896125303430559924288)) (.fork (leaf 8265060184905422045248) (leaf 8855355995265201438784))) (.fork (.fork (leaf 9150503900445091135552) (leaf 9298077853035035983936)) (.fork (leaf 9371864829330008408128) (leaf 7822347334334842257472)))) (.fork (.fork (.fork (leaf 7896134310629814681664) (leaf 8265069192104676802624)) (.fork (leaf 8855365002464456196160) (leaf 9150512907644345892928))) (.fork (.fork (leaf 9298086860234290741312) (leaf 9371873836529263165504)) (.fork (leaf 7896161332227578953792) (leaf 8265096213702441074752))))))
def RootsRRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRL
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855392024062220468288) (leaf 9150539929242110165056)) (.fork (leaf 9298113881832055013440) (leaf 9371900858127027437632))) (.fork (.fork (leaf 8265105220901695832128) (leaf 8855401031261475225664)) (.fork (leaf 9150548936441364922432) (leaf 9298122889031309770816)))) (.fork (.fork (.fork (leaf 9371909865326282195008) (leaf 8855446067257749012544)) (.fork (leaf 9150593972437638709312) (leaf 9298167925027583557696))) (.fork (.fork (leaf 9371954901322555981888) (leaf 9150666030031676768320)) (.fork (leaf 9298239982621621616704) (leaf 9372026958916594040896))))) (.fork (.fork (.fork (.fork (leaf 9298276011418640646208) (leaf 9372062987713613070400)) (.fork (leaf 9372081002112122585152) (leaf 7600977402648716738632))) (.fork (.fork (leaf 7822338331533634011208) (leaf 7896125307828606435400)) (.fork (leaf 8265060189303468556360) (leaf 8855355999663247949896)))) (.fork (.fork (.fork (leaf 9150503904843137646664) (leaf 9298077857433082495048)) (.fork (leaf 9371864833728054919240) (leaf 7822347338732888768584))) (.fork (.fork (leaf 7896134315027861192776) (leaf 8265069196502723313736)) (.fork (leaf 8855365006862502707272) (leaf 9150512912042392404040))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298086864632337252424) (.fork (leaf 9371873840927309676616) (leaf 7896161336625625464904))) (.fork (.fork (leaf 8265096218100487585864) (leaf 8855392028460266979400)) (.fork (leaf 9150539933640156676168) (leaf 9298113886230101524552)))) (.fork (.fork (.fork (leaf 9371900862525073948744) (leaf 8265105225299742343240)) (.fork (leaf 8855401035659521736776) (leaf 9150548940839411433544))) (.fork (.fork (leaf 9298122893429356281928) (leaf 9371909869724328706120)) (.fork (leaf 8855446071655795523656) (leaf 9150593976835685220424))))) (.fork (.fork (.fork (.fork (leaf 9298167929425630068808) (leaf 9371954905720602493000)) (.fork (leaf 9150666034429723279432) (leaf 9298239987019668127816))) (.fork (.fork (leaf 9372026963314640552008) (leaf 9298276015816687157320)) (.fork (leaf 9372062992111659581512) (leaf 9372081006510169096264)))) (.fork (.fork (.fork (leaf 7822347340931912024140) (leaf 7896134317226884448332)) (.fork (leaf 8265069198701746569292) (leaf 8855365009061525962828))) (.fork (.fork (leaf 9150512914241415659596) (leaf 9298086866831360507980)) (.fork (leaf 9371873843126332932172) (leaf 7896161338824648720460))))))
def RootsRRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLL
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265096220299510841420) (.fork (leaf 8855392030659290234956) (leaf 9150539935839179931724))) (.fork (.fork (leaf 9298113888429124780108) (leaf 9371900864724097204300)) (.fork (leaf 8265105227498765598796) (leaf 8855401037858544992332)))) (.fork (.fork (.fork (leaf 9150548943038434689100) (leaf 9298122895628379537484)) (.fork (leaf 9371909871923351961676) (leaf 8855446073854818779212))) (.fork (.fork (leaf 9150593979034708475980) (leaf 9298167931624653324364)) (.fork (leaf 9371954907919625748556) (leaf 9150666036628746534988))))) (.fork (.fork (.fork (.fork (leaf 9298239989218691383372) (leaf 9372026965513663807564)) (.fork (leaf 9298276018015710412876) (leaf 9372062994310682837068))) (.fork (.fork (leaf 9372081008709192351820) (leaf 7896161339924160348238)) (.fork (leaf 8265096221399022469198) (leaf 8855392031758801862734)))) (.fork (.fork (.fork (leaf 9150539936938691559502) (leaf 9298113889528636407886)) (.fork (leaf 9371900865823608832078) (leaf 8265105228598277226574))) (.fork (.fork (leaf 8855401038958056620110) (leaf 9150548944137946316878)) (.fork (leaf 9298122896727891165262) (leaf 9371909873022863589454))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855446074954330406990) (.fork (leaf 9150593980134220103758) (leaf 9298167932724164952142))) (.fork (.fork (leaf 9371954909019137376334) (leaf 9150666037728258162766)) (.fork (leaf 9298239990318203011150) (leaf 9372026966613175435342)))) (.fork (.fork (.fork (leaf 9298276019115222040654) (leaf 9372062995410194464846)) (.fork (leaf 9372081009808703979598) (leaf 8265105231896812109908))) (.fork (.fork (leaf 8855401042256591503444) (leaf 9150548947436481200212)) (.fork (leaf 9298122900026426048596) (leaf 9371909876321398472788))))) (.fork (.fork (.fork (.fork (leaf 8855446078252865290324) (leaf 9150593983432754987092)) (.fork (leaf 9298167936022699835476) (leaf 9371954912317672259668))) (.fork (.fork (leaf 9150666041026793046100) (leaf 9298239993616737894484)) (.fork (leaf 9372026969911710318676) (leaf 9298276022413756923988)))) (.fork (.fork (.fork (leaf 9372062998708729348180) (leaf 9372081013107238862932)) (.fork (leaf 8855446079352376918102) (leaf 9150593984532266614870))) (.fork (.fork (leaf 9298167937122211463254) (leaf 9371954913417183887446)) (.fork (leaf 9150666042126304673878) (leaf 9298239994716249522262))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026971011221946454) (leaf 9298276023513268551766)) (.fork (leaf 9372062999808240975958) (leaf 9372081014206750490710))) (.fork (.fork (leaf 9150666047623862812768) (leaf 9298240000213807661152)) (.fork (leaf 9372026976508780085344) (leaf 9298276029010826690656)))) (.fork (.fork (.fork (leaf 9372063005305799114848) (leaf 9372081019704308629600)) (.fork (leaf 9298276037806919712880) (leaf 9372063014101892137072))) (.fork (.fork (leaf 9372081028500401651824) (leaf 9372081032898448162936)) (.fork (leaf 1146892) (leaf 1163278))))) (.fork (.fork (.fork (.fork (leaf 1212436) (leaf 1228822)) (.fork (leaf 1310752) (leaf 1392682))) (.fork (.fork (leaf 1458226) (leaf 1540156)) (.fork (leaf 1556542) (leaf 1605700)))) (.fork (.fork (.fork (leaf 1622086) (leaf 1704016)) (.fork (leaf 1769560) (leaf 1933420))) (.fork (.fork (leaf 1949806) (leaf 1998964)) (.fork (leaf 2015350) (leaf 2097280))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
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
end Cert112256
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
namespace Cert112256
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩, ⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨linkRootsLLLLLLL m, linkRootsLLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRL {f : Assignment} (m : Model f) : RootsLLLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [7, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 6, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRR {f : Assignment} (m : Model f) : RootsLLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [5, 0, 36] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 20] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 36] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)), (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))⟩, ⟨(m.upC 4 1 [5, 6, 0] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [5, 0, 20] (by decide)), (m.upC 4 1 [5, 0, 36] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 1 [0, 20, 36] (by decide)), (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))⟩⟩, ⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [4, 7, 13] (by decide))⟩, ⟨(m.upC 5 0 [4, 7, 21] (by decide)), (m.upC 5 0 [4, 7, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [4, 13, 21] (by decide)), (m.upC 5 0 [4, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [4, 21, 37] (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨linkRootsLLLLLRL m, linkRootsLLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRLL {f : Assignment} (m : Model f) : RootsLLLLRLL f :=
  ⟨⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)), ⟨(m.upC 5 0 [1, 13, 21] (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [4, 7, 13] (by decide)), (m.upC 5 1 [4, 7, 21] (by decide))⟩, ⟨(m.upC 5 1 [4, 7, 37] (by decide)), (m.upC 5 1 [4, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 1 [4, 13, 37] (by decide)), (m.upC 5 1 [4, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 37] (by decide)), (m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 37] (by decide))⟩, ⟨(m.upC 5 1 [1, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRLR {f : Assignment} (m : Model f) : RootsLLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 4, 14] (by decide)), (m.upC 6 0 [7, 4, 22] (by decide))⟩, ⟨(m.upC 6 0 [7, 4, 38] (by decide)), (m.upC 6 0 [7, 2, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [7, 2, 22] (by decide)), (m.upC 6 0 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 14, 22] (by decide)), (m.upC 6 0 [7, 14, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 22, 38] (by decide)), (m.upC 6 0 [4, 14, 22] (by decide))⟩, ⟨(m.upC 6 0 [4, 14, 38] (by decide)), (m.upC 6 0 [4, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 2, 14, 22, 38] (by decide)), (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 4, 14] (by decide)), (m.upC 6 1 [7, 4, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 4, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨linkRootsLLLLRLL m, linkRootsLLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRL {f : Assignment} (m : Model f) : RootsLLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [4, 14, 22] (by decide)), (m.upC 6 1 [4, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [4, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [2, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 3] (by decide)), (m.upC 7 0 [6, 5, 15] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 15] (by decide)), (m.upC 7 0 [6, 3, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 15, 23] (by decide)), (m.upC 7 0 [6, 15, 39] (by decide))⟩, ⟨(m.upC 7 0 [6, 23, 39] (by decide)), (m.upC 7 0 [5, 3, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [5, 15, 23] (by decide)), (m.upC 7 0 [5, 15, 39] (by decide))⟩, ⟨(m.upC 7 0 [5, 23, 39] (by decide)), (m.upC 7 0 [15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRR {f : Assignment} (m : Model f) : RootsLLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 3, 15] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 15, 23] (by decide)), (m.upC 7 1 [6, 15, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [5, 15, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.upC 7 1 [15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 10, 0] (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [9, 0, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨linkRootsLLLLRRL m, linkRootsLLLLRRR m⟩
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
theorem linkRootsLLLRLLL {f : Assignment} (m : Model f) : RootsLLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 8 0 [9, 0, 40] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [10, 0, 24] (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [10, 0, 40] (by decide)), (m.upC 8 0 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 0 [0, 24, 40] (by decide)), (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [10, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [0, 24, 40] (by decide)), (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩, ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [8, 11, 13] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)), (m.upC 9 0 [8, 11, 41] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 25] (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLLR {f : Assignment} (m : Model f) : RootsLLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)), ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), (m.upC 9 1 [8, 11, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [8, 13, 41] (by decide)), (m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨linkRootsLLLRLLL m, linkRootsLLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRL {f : Assignment} (m : Model f) : RootsLLLRLRL f :=
  ⟨⟨⟨⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 8, 14] (by decide)), (m.upC 10 0 [11, 8, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [8, 14, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [8, 14, 42] (by decide)), (m.upC 10 0 [8, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.upC 10 0 [14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)), (m.upC 10 1 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRR {f : Assignment} (m : Model f) : RootsLLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 27, 43] (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨linkRootsLLLRLRL m, linkRootsLLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRLL {f : Assignment} (m : Model f) : RootsLLLRRLL f :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)), (m.upC 11 1 [9, 15, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [15, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 28, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 4, 44] (by decide)), (m.upC 12 0 [14, 28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)), (m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRLR {f : Assignment} (m : Model f) : RootsLLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)), ⟨(m.upC 12 1 [13, 4, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)), (m.upC 12 1 [14, 4, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [4, 28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩, ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 15, 29] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 5, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)), (m.upC 13 0 [15, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [15, 5, 29] (by decide)), (m.upC 13 0 [15, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [9, 5, 29] (by decide)), (m.upC 13 0 [9, 5, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 29, 45] (by decide)), (m.upC 13 0 [5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 9] (by decide)), (m.upC 13 1 [12, 15, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨linkRootsLLLRRLL m, linkRootsLLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRL {f : Assignment} (m : Model f) : RootsLLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 29] (by decide)), (m.upC 13 1 [15, 9, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [15, 29, 45] (by decide)), (m.upC 13 1 [9, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)), (m.upC 14 0 [15, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [15, 6, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 30] (by decide)), (m.upC 14 0 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRR {f : Assignment} (m : Model f) : RootsLLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)), (m.upC 14 0 [6, 30, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)), (m.upC 14 1 [15, 12, 6] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 10, 6] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 6, 30] (by decide)), (m.upC 14 1 [15, 6, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)), (m.upC 14 1 [10, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [10, 30, 46] (by decide)), (m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩, ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨linkRootsLLLRRRL m, linkRootsLLLRRRR m⟩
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
theorem linkRootsLLRLLLL {f : Assignment} (m : Model f) : RootsLLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)), ⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide)), (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 11] (by decide)), (m.upC 15 1 [14, 13, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)), (m.upC 15 1 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 11, 7] (by decide)), (m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLLR {f : Assignment} (m : Model f) : RootsLLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨linkRootsLLRLLLL m, linkRootsLLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRL {f : Assignment} (m : Model f) : RootsLLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.pinC 19 0 (by decide))⟩, ⟨(m.pinC 19 1 (by decide)), (m.upC 19 0 [18, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 27] (by decide)), (m.upC 19 0 [18, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 51] (by decide)), (m.upC 19 0 [17, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [17, 51] (by decide)), (m.upC 19 0 [23, 27] (by decide))⟩, ⟨(m.upC 19 0 [23, 3] (by decide)), (m.upC 19 0 [23, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRR {f : Assignment} (m : Model f) : RootsLLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 19 0 [27, 3] (by decide)), ⟨(m.upC 19 0 [27, 51] (by decide)), (m.upC 19 0 [3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17] (by decide))⟩, ⟨(m.upC 19 1 [18, 23] (by decide)), (m.upC 19 1 [18, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 3] (by decide)), (m.upC 19 1 [18, 51] (by decide))⟩, ⟨(m.upC 19 1 [17, 23] (by decide)), (m.upC 19 1 [17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 3] (by decide)), (m.upC 19 1 [17, 51] (by decide))⟩, ⟨(m.upC 19 1 [23, 27] (by decide)), (m.upC 19 1 [23, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 1 [23, 51] (by decide)), (m.upC 19 1 [27, 3] (by decide))⟩, ⟨(m.upC 19 1 [27, 51] (by decide)), (m.upC 19 1 [3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 28] (by decide)), (m.upC 20 0 [21, 22, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 28, 4] (by decide))⟩, ⟨(m.upC 20 0 [21, 28, 52] (by decide)), (m.upC 20 0 [22, 28, 4] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨linkRootsLLRLLRL m, linkRootsLLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRLL {f : Assignment} (m : Model f) : RootsLLRLRLL f :=
  ⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 4] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 52] (by decide)), (m.upC 20 1 [21, 28, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [21, 4, 52] (by decide))⟩, ⟨(m.upC 20 1 [22, 28, 4] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [22, 4, 52] (by decide)), (m.upC 20 1 [28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 29, 53] (by decide)), (m.upC 21 0 [23, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRLR {f : Assignment} (m : Model f) : RootsLLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)), ⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 53] (by decide)), (m.upC 21 1 [20, 17, 29] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [23, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 29, 53] (by decide)), (m.upC 21 1 [23, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨linkRootsLLRLRLL m, linkRootsLLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRL {f : Assignment} (m : Model f) : RootsLLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 22 0 [23, 20, 6] (by decide)), ⟨(m.upC 22 0 [23, 20, 54] (by decide)), (m.upC 22 0 [23, 6, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)), (m.upC 22 0 [20, 30, 6] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [30, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 30] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 20, 54] (by decide))⟩, ⟨(m.upC 22 1 [23, 30, 6] (by decide)), (m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRR {f : Assignment} (m : Model f) : RootsLLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 19] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)), (m.upC 23 0 [22, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [19, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)), (m.upC 23 1 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 7] (by decide)), (m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)), (m.upC 23 1 [21, 19, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [25, 26, 28] (by decide)), (m.upC 24 0 [25, 26, 8] (by decide))⟩, ⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)), (m.upC 24 0 [25, 8, 56] (by decide))⟩, ⟨(m.upC 24 0 [26, 28, 8] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨linkRootsLLRLRRL m, linkRootsLLRLRRR m⟩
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
theorem linkRootsLLRRLLL {f : Assignment} (m : Model f) : RootsLLRRLLL f :=
  ⟨⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)), ⟨(m.upC 24 0 [28, 8, 56] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))⟩⟩, ⟨⟨(m.lowC 24 0 [25, 26, 28, 16, 56] (by decide)), (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 1 [25, 26, 28] (by decide)), (m.upC 24 1 [25, 26, 8] (by decide))⟩, ⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)), (m.upC 24 1 [25, 8, 56] (by decide))⟩, ⟨(m.upC 24 1 [26, 28, 8] (by decide)), (m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)), (m.upC 24 1 [28, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)), (m.upC 25 0 [24, 27, 57] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 29, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 29, 57] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 25 0 [24, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLLR {f : Assignment} (m : Model f) : RootsLLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 25 0 [27, 29, 9] (by decide)), ⟨(m.upC 25 0 [27, 29, 57] (by decide)), (m.upC 25 0 [27, 9, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [29, 9, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 29] (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 57] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 29, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.upC 25 1 [27, 29, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 29, 57] (by decide)), (m.upC 25 1 [27, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨linkRootsLLRRLLL m, linkRootsLLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRL {f : Assignment} (m : Model f) : RootsLLRRLRL f :=
  ⟨⟨⟨⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [27, 24, 30] (by decide)), (m.upC 26 0 [27, 24, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 24, 58] (by decide)), (m.upC 26 0 [27, 30, 58] (by decide))⟩, ⟨(m.upC 26 0 [27, 10, 58] (by decide)), (m.upC 26 0 [24, 30, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 30, 10] (by decide)), (m.upC 26 0 [24, 30, 58] (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [30, 18, 58] (by decide))⟩, ⟨(m.upC 26 0 [30, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [27, 24, 30] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 24, 10] (by decide)), (m.upC 26 1 [27, 24, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 30, 10] (by decide)), (m.upC 26 1 [27, 30, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 10, 58] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRR {f : Assignment} (m : Model f) : RootsLLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.upC 26 1 [30, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 19] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)), (m.upC 27 0 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨linkRootsLLRRLRL m, linkRootsLLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRLL {f : Assignment} (m : Model f) : RootsLLRRRLL f :=
  ⟨⟨⟨⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 30, 24] (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 24, 20] (by decide)), (m.upC 28 0 [29, 24, 12] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 60] (by decide)), (m.upC 28 0 [29, 20, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [29, 20, 60] (by decide)), (m.upC 28 0 [30, 24, 20] (by decide))⟩, ⟨(m.upC 28 0 [30, 24, 12] (by decide)), (m.upC 28 0 [30, 24, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [24, 20, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)), (m.upC 28 1 [29, 30, 24] (by decide))⟩, ⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [29, 30, 60] (by decide)), (m.upC 28 1 [29, 24, 20] (by decide))⟩, ⟨(m.upC 28 1 [29, 24, 12] (by decide)), (m.upC 28 1 [29, 24, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [29, 20, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 24, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 24, 60] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [30, 20, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRLR {f : Assignment} (m : Model f) : RootsLLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 28 1 [24, 20, 60] (by decide)), ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)), (m.upC 29 0 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 13] (by decide)), (m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)), (m.upC 29 0 [28, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [28, 13, 61] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.upC 29 0 [25, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 25, 21, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨linkRootsLLRRRLL m, linkRootsLLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRL {f : Assignment} (m : Model f) : RootsLLRRRRL f :=
  ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 13] (by decide)), (m.upC 29 1 [28, 31, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)), (m.upC 29 1 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 61] (by decide)), (m.upC 29 1 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)), (m.upC 29 1 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRR {f : Assignment} (m : Model f) : RootsLLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 0 [28, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 22] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨linkRootsLLRRRRL m, linkRootsLLRRRRR m⟩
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
theorem linkRootsLRLLLLL {f : Assignment} (m : Model f) : RootsLRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 22, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 23] (by decide)), (m.upC 31 0 [30, 29, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 29, 63] (by decide)), (m.upC 31 0 [30, 27, 15] (by decide))⟩, ⟨(m.upC 31 0 [30, 27, 63] (by decide)), (m.upC 31 0 [30, 23, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 27, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 27, 63] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLLR {f : Assignment} (m : Model f) : RootsLRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 31 0 [29, 15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29, 27] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 15] (by decide)), (m.upC 31 1 [30, 29, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 63] (by decide)), (m.upC 31 1 [29, 23, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [29, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [27, 15, 63] (by decide)), (m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨linkRootsLRLLLLL m, linkRootsLRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRL {f : Assignment} (m : Model f) : RootsLRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [35, 41, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 41, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [35, 37, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRR {f : Assignment} (m : Model f) : RootsLRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 50, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨linkRootsLRLLLRL m, linkRootsLRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRLL {f : Assignment} (m : Model f) : RootsLRLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 43] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 43] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 39] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRLR {f : Assignment} (m : Model f) : RootsLRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [33, 39, 43] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 51] (by decide)), (m.upC 35 1 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 51] (by decide)), (m.upC 35 1 [33, 43, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 36 (by decide)), (m.upC 36 0 [37, 38, 44] (by decide))⟩, ⟨(m.upC 36 0 [37, 44, 52] (by decide)), (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 38, 44] (by decide)), (m.upC 36 1 [37, 44, 52] (by decide))⟩, ⟨(m.upC 36 1 [37, 44, 4] (by decide)), (m.upC 36 1 [38, 44, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 1 [38, 44, 4] (by decide)), (m.upC 36 1 [44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨linkRootsLRLLRLL m, linkRootsLRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRL {f : Assignment} (m : Model f) : RootsLRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [36, 53, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [33, 45, 53] (by decide)), (m.upC 37 0 [33, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.upC 37 0 [45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)), (m.upC 37 1 [36, 39, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.upC 37 1 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 1 [39, 33, 53] (by decide)), (m.upC 37 1 [39, 33, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [39, 45, 53] (by decide)), (m.upC 37 1 [39, 45, 5] (by decide))⟩, ⟨(m.upC 37 1 [39, 53, 5] (by decide)), (m.upC 37 1 [33, 45, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [33, 45, 5] (by decide)), (m.upC 37 1 [33, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [45, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRR {f : Assignment} (m : Model f) : RootsLRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [39, 34, 46] (by decide))⟩, ⟨(m.upC 38 0 [39, 34, 54] (by decide)), (m.upC 38 0 [39, 34, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [39, 46, 54] (by decide)), (m.upC 38 0 [39, 46, 6] (by decide))⟩, ⟨(m.upC 38 0 [39, 54, 6] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 0 [36, 54, 6] (by decide))⟩, ⟨(m.upC 38 0 [34, 46, 54] (by decide)), (m.upC 38 0 [34, 46, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.upC 38 0 [46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 34] (by decide)), (m.upC 38 1 [39, 36, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [39, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [39, 34, 54] (by decide)), (m.upC 38 1 [39, 34, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨linkRootsLRLLRRL m, linkRootsLRLLRRR m⟩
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
theorem linkRootsLRLRLLL {f : Assignment} (m : Model f) : RootsLRLRLLL f :=
  ⟨⟨⟨⟨(m.upC 38 1 [39, 46, 54] (by decide)), ⟨(m.upC 38 1 [39, 46, 6] (by decide)), (m.upC 38 1 [39, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 0 [38, 37, 47] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 55] (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 47] (by decide)), (m.upC 39 0 [38, 35, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 0 [38, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLLR {f : Assignment} (m : Model f) : RootsLRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)), ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [47, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 47] (by decide)), (m.upC 39 1 [38, 37, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [38, 37, 7] (by decide)), (m.upC 39 1 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 55] (by decide)), (m.upC 39 1 [38, 35, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 55] (by decide)), (m.upC 39 1 [37, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨linkRootsLRLRLLL m, linkRootsLRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRL {f : Assignment} (m : Model f) : RootsLRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 44] (by decide))⟩, ⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 42, 44] (by decide)), (m.upC 40 1 [41, 44, 56] (by decide))⟩, ⟨(m.upC 40 1 [41, 44, 8] (by decide)), (m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 40 1 [42, 44, 8] (by decide)), (m.upC 40 1 [44, 56, 8] (by decide))⟩, ⟨(m.lowC 40 1 [41, 42, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)), (m.upC 41 0 [40, 43, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 43, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩, ⟨(m.upC 41 0 [43, 45, 33] (by decide)), (m.upC 41 0 [43, 45, 57] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [43, 33, 9] (by decide)), (m.upC 41 0 [43, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRR {f : Assignment} (m : Model f) : RootsLRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [45, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [33, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 43, 33] (by decide)), (m.upC 41 1 [40, 43, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 33, 57] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [40, 57, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.sepC 42 (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩, ⟨(m.upC 42 0 [43, 40, 58] (by decide)), (m.upC 42 0 [43, 40, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨linkRootsLRLRLRL m, linkRootsLRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRLL {f : Assignment} (m : Model f) : RootsLRLRRLL f :=
  ⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)), ⟨(m.upC 42 0 [43, 46, 58] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 34, 58] (by decide)), (m.upC 42 0 [43, 34, 10] (by decide))⟩, ⟨(m.upC 42 0 [43, 58, 10] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [40, 34, 10] (by decide)), (m.upC 42 0 [40, 58, 10] (by decide))⟩, ⟨(m.upC 42 0 [46, 34, 58] (by decide)), (m.upC 42 0 [46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 58] (by decide)), (m.upC 42 1 [43, 40, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 34, 58] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 42 1 [46, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRLR {f : Assignment} (m : Model f) : RootsLRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 59] (by decide)), (m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 47, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [47, 35, 11] (by decide)), (m.upC 43 0 [47, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨linkRootsLRLRRLL m, linkRootsLRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRL {f : Assignment} (m : Model f) : RootsLRLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)), ⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩, ⟨(m.pinC 44 0 (by decide)), (m.pinC 44 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRR {f : Assignment} (m : Model f) : RootsLRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 46] (by decide)), (m.upC 44 0 [45, 40] (by decide))⟩, ⟨(m.upC 44 0 [45, 36] (by decide)), (m.upC 44 0 [45, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [45, 12] (by decide)), (m.upC 44 0 [46, 40] (by decide))⟩, ⟨(m.upC 44 0 [46, 60] (by decide)), (m.upC 44 0 [46, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [40, 60] (by decide)), (m.upC 44 0 [36, 60] (by decide))⟩, ⟨(m.upC 44 0 [36, 12] (by decide)), (m.upC 44 0 [60, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide)), (m.upC 44 1 [45, 46] (by decide))⟩, ⟨(m.upC 44 1 [45, 40] (by decide)), (m.upC 44 1 [45, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [45, 60] (by decide)), (m.upC 44 1 [45, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40] (by decide)), (m.upC 44 1 [46, 36] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 60] (by decide)), (m.upC 44 1 [46, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 36] (by decide)), (m.upC 44 1 [40, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [40, 12] (by decide)), (m.upC 44 1 [36, 60] (by decide))⟩, ⟨(m.upC 44 1 [36, 12] (by decide)), (m.upC 44 1 [60, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨linkRootsLRLRRRL m, linkRootsLRLRRRR m⟩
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
theorem linkRootsLRRLLLL {f : Assignment} (m : Model f) : RootsLRRLLLL f :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)), ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 41, 37] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)), (m.upC 45 0 [44, 41, 13] (by decide))⟩, ⟨(m.upC 45 0 [44, 37, 61] (by decide)), (m.upC 45 0 [44, 37, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)), (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 37] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)), (m.upC 45 1 [44, 47, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 41, 37] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 42] (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 42, 38] (by decide)), (m.upC 46 0 [44, 42, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [44, 42, 14] (by decide)), (m.upC 46 0 [44, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [44, 38, 14] (by decide)), (m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLLR {f : Assignment} (m : Model f) : RootsLRRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 38] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 38] (by decide)), (m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [44, 38, 14] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)), (m.sepC 47 (by decide))⟩, ⟨(m.upC 47 0 [46, 43, 39] (by decide)), (m.upC 47 0 [46, 39, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)), (m.upC 47 0 [46, 63, 15] (by decide))⟩, ⟨(m.upC 47 0 [45, 43, 39] (by decide)), (m.upC 47 0 [45, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩, ⟨(m.upC 47 0 [43, 39, 63] (by decide)), (m.upC 47 0 [43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [43, 63, 15] (by decide)), (m.upC 47 0 [39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨linkRootsLRRLLLL m, linkRootsLRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRL {f : Assignment} (m : Model f) : RootsLRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 43, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 63, 15] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)), (m.upC 47 1 [45, 43, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.upC 47 1 [43, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [39, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRR {f : Assignment} (m : Model f) : RootsLRRLLRR f :=
  ⟨⟨⟨⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [52, 16] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩, ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨linkRootsLRRLLRL m, linkRootsLRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRLL {f : Assignment} (m : Model f) : RootsLRRLRLL f :=
  ⟨⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRLR {f : Assignment} (m : Model f) : RootsLRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 54, 48] (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 48, 20] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩, ⟨(m.lowC 52 0 [53, 54, 60, 36, 20] (by decide)), (m.upC 52 1 [53, 54, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨linkRootsLRRLRLL m, linkRootsLRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRL {f : Assignment} (m : Model f) : RootsLRRLRRL f :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 20] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)), (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [52, 55, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 37] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 61, 37] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [52, 37, 21] (by decide)), (m.upC 53 0 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 37] (by decide)), (m.upC 53 0 [55, 49, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)), (m.upC 53 0 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 0 [55, 37, 21] (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRR {f : Assignment} (m : Model f) : RootsLRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 37] (by decide)), (m.upC 53 1 [52, 55, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 61, 37] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)), (m.upC 54 0 [55, 52, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 22] (by decide)), (m.upC 54 0 [55, 50, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 38] (by decide)), (m.upC 54 0 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨linkRootsLRRLRRL m, linkRootsLRRLRRR m⟩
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
theorem linkRootsLRRRLLL {f : Assignment} (m : Model f) : RootsLRRRLLL f :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 38, 22] (by decide)), ⟨(m.upC 54 0 [52, 62, 38] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 38, 22] (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [52, 62, 38] (by decide)), (m.upC 54 1 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [52, 38, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)), (m.upC 54 1 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLLR {f : Assignment} (m : Model f) : RootsLRRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 23] (by decide)), (m.upC 55 0 [54, 51, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 63, 39] (by decide)), (m.upC 55 0 [54, 63, 23] (by decide))⟩, ⟨(m.upC 55 0 [54, 39, 23] (by decide)), (m.upC 55 0 [53, 51, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 63, 39] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 23] (by decide)), (m.upC 55 0 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨linkRootsLRRRLLL m, linkRootsLRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRL {f : Assignment} (m : Model f) : RootsLRRRLRL f :=
  ⟨⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)), ⟨(m.upC 55 1 [54, 63, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 39] (by decide)), (m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 58, 48] (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [57, 48, 40] (by decide)), (m.upC 56 0 [57, 48, 24] (by decide))⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [58, 48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [58, 48, 24] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 0 [48, 40, 24] (by decide)), (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 58, 48] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 48, 40] (by decide)), (m.upC 56 1 [57, 48, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRR {f : Assignment} (m : Model f) : RootsLRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [58, 48, 40] (by decide))⟩, ⟨(m.upC 56 1 [58, 48, 24] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [48, 40, 24] (by decide)), (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)), (m.upC 57 0 [56, 59, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 41] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 41] (by decide)), (m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨linkRootsLRRRLRL m, linkRootsLRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRLL {f : Assignment} (m : Model f) : RootsLRRRRLL f :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)), ⟨(m.upC 57 1 [56, 61, 25] (by decide)), (m.upC 57 1 [56, 41, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 62] (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 42] (by decide)), (m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRLR {f : Assignment} (m : Model f) : RootsLRRRRLR f :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)), ⟨(m.upC 58 0 [62, 50, 42] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)), (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [59, 56, 62] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)), (m.upC 58 1 [59, 56, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨linkRootsLRRRRLL m, linkRootsLRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRL {f : Assignment} (m : Model f) : RootsLRRRRRL f :=
  ⟨⟨⟨⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 63] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 27] (by decide)), (m.upC 59 0 [58, 63, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [58, 63, 27] (by decide)), (m.upC 59 0 [57, 63, 43] (by decide))⟩, ⟨(m.upC 59 0 [57, 63, 27] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [57, 43, 27] (by decide)), (m.upC 59 0 [63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 57, 63] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 43] (by decide)), (m.upC 59 1 [58, 57, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)), (m.upC 59 1 [58, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)), (m.upC 59 1 [57, 63, 51] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRR {f : Assignment} (m : Model f) : RootsLRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.sepC 60 (by decide)), (m.upC 60 0 [61, 62, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 44, 28] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [62, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 62, 44] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩, ⟨(m.upC 60 1 [61, 52, 44] (by decide)), (m.upC 60 1 [61, 44, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 52, 44] (by decide))⟩, ⟨(m.upC 60 1 [62, 44, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [52, 44, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 57] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 53] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.upC 61 0 [60, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨linkRootsLRRRRRL m, linkRootsLRRRRRR m⟩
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
theorem linkRootsRLLLLLL {f : Assignment} (m : Model f) : RootsRLLLLLL f :=
  ⟨⟨⟨⟨(m.upC 61 0 [63, 57, 53] (by decide)), ⟨(m.upC 61 0 [63, 57, 45] (by decide)), (m.upC 61 0 [63, 57, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 53, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [57, 53, 29] (by decide)), (m.upC 61 0 [57, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩, ⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 63, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 45] (by decide)), (m.upC 61 1 [63, 57, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [63, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [57, 53, 29] (by decide)), (m.upC 61 1 [57, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [53, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLLR {f : Assignment} (m : Model f) : RootsRLLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 58, 54] (by decide)), (m.upC 62 0 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 0 [63, 58, 30] (by decide)), (m.upC 62 0 [63, 54, 46] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 54, 30] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 30] (by decide)), (m.upC 62 0 [58, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 60, 58] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 30] (by decide)), (m.upC 62 1 [63, 58, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 46] (by decide)), (m.upC 62 1 [63, 58, 30] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 46] (by decide)), (m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨linkRootsRLLLLLL m, linkRootsRLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRL {f : Assignment} (m : Model f) : RootsRLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)), (m.upC 63 0 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 55] (by decide)), (m.upC 63 0 [61, 59, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 0 [61, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [61, 55, 31] (by decide)), (m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRR {f : Assignment} (m : Model f) : RootsRLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)), ⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))⟩, ⟨(m.lowC 63 0 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨linkRootsRLLLLRL m, linkRootsRLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRLL {f : Assignment} (m : Model f) : RootsRLLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩, ⟨(m.bitC 1 0 (by decide)), (m.bitC 1 1 (by decide))⟩⟩, ⟨⟨(m.conC 7 (by decide)), (m.bitC 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), (m.bitC 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 9 (by decide)), (m.bitC 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨⟨(m.bitC 2 2 (by decide)), (m.bitC 4 3 (by decide))⟩, ⟨(m.bitC 4 5 (by decide)), (m.bitC 5 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRLR {f : Assignment} (m : Model f) : RootsRLLLRLR f :=
  ⟨⟨⟨⟨(m.bitC 5 1 (by decide)), ⟨(m.bitC 5 2 (by decide)), (m.bitC 5 3 (by decide))⟩⟩, ⟨⟨(m.bitC 5 4 (by decide)), (m.bitC 5 5 (by decide))⟩, ⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 6 2 (by decide)), (m.bitC 6 3 (by decide))⟩, ⟨(m.bitC 6 4 (by decide)), (m.bitC 6 5 (by decide))⟩⟩, ⟨⟨(m.bitC 7 0 (by decide)), (m.bitC 7 1 (by decide))⟩, ⟨(m.bitC 7 2 (by decide)), (m.bitC 7 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 4 (by decide)), (m.bitC 7 5 (by decide))⟩, ⟨(m.bitC 8 2 (by decide)), (m.bitC 9 0 (by decide))⟩⟩, ⟨⟨(m.bitC 9 1 (by decide)), (m.bitC 9 2 (by decide))⟩, ⟨(m.bitC 9 3 (by decide)), (m.bitC 9 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 9 5 (by decide)), (m.bitC 10 0 (by decide))⟩, ⟨(m.bitC 10 1 (by decide)), (m.bitC 10 2 (by decide))⟩⟩, ⟨⟨(m.bitC 10 3 (by decide)), (m.bitC 10 4 (by decide))⟩, ⟨(m.bitC 10 5 (by decide)), (m.bitC 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨linkRootsRLLLRLL m, linkRootsRLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRL {f : Assignment} (m : Model f) : RootsRLLLRRL f :=
  ⟨⟨⟨⟨(m.bitC 11 1 (by decide)), ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩⟩, ⟨⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩, ⟨(m.bitC 12 0 (by decide)), (m.bitC 12 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 12 4 (by decide)), (m.bitC 13 0 (by decide))⟩, ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨⟨(m.bitC 13 3 (by decide)), (m.bitC 13 4 (by decide))⟩, ⟨(m.bitC 13 5 (by decide)), (m.bitC 14 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 1 (by decide)), (m.bitC 14 2 (by decide))⟩, ⟨(m.bitC 14 4 (by decide)), (m.bitC 14 5 (by decide))⟩⟩, ⟨⟨(m.bitC 15 0 (by decide)), (m.bitC 15 1 (by decide))⟩, ⟨(m.bitC 15 2 (by decide)), (m.bitC 15 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 15 4 (by decide)), (m.bitC 15 5 (by decide))⟩, ⟨(m.bitC 17 0 (by decide)), (m.bitC 17 4 (by decide))⟩⟩, ⟨⟨(m.bitC 17 5 (by decide)), (m.bitC 18 0 (by decide))⟩, ⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRR {f : Assignment} (m : Model f) : RootsRLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 18 4 (by decide)), (m.bitC 19 0 (by decide))⟩, ⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩⟩, ⟨⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩, ⟨(m.bitC 19 5 (by decide)), (m.bitC 20 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 (by decide)), (m.bitC 20 2 (by decide))⟩, ⟨(m.bitC 20 3 (by decide)), (m.bitC 20 4 (by decide))⟩⟩, ⟨⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩, ⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 3 (by decide)), (m.bitC 21 4 (by decide))⟩, ⟨(m.bitC 22 0 (by decide)), (m.bitC 22 3 (by decide))⟩⟩, ⟨⟨(m.bitC 22 4 (by decide)), (m.bitC 23 5 (by decide))⟩, ⟨(m.bitC 24 0 (by decide)), (m.bitC 24 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 24 2 (by decide)), (m.bitC 24 3 (by decide))⟩, ⟨(m.bitC 24 4 (by decide)), (m.bitC 24 5 (by decide))⟩⟩, ⟨⟨(m.bitC 25 1 (by decide)), (m.bitC 25 2 (by decide))⟩, ⟨(m.bitC 25 3 (by decide)), (m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨linkRootsRLLLRRL m, linkRootsRLLLRRR m⟩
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
theorem linkRootsRLLRLLL {f : Assignment} (m : Model f) : RootsRLLRLLL f :=
  ⟨⟨⟨⟨(m.bitC 26 0 (by decide)), ⟨(m.bitC 26 5 (by decide)), (m.bitC 27 1 (by decide))⟩⟩, ⟨⟨(m.bitC 28 0 (by decide)), (m.bitC 28 1 (by decide))⟩, ⟨(m.bitC 28 4 (by decide)), (m.bitC 29 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 (by decide)), (m.bitC 29 2 (by decide))⟩, ⟨(m.bitC 29 3 (by decide)), (m.bitC 29 4 (by decide))⟩⟩, ⟨⟨(m.bitC 29 5 (by decide)), (m.bitC 30 0 (by decide))⟩, ⟨(m.bitC 30 1 (by decide)), (m.bitC 30 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 30 3 (by decide)), (m.bitC 30 4 (by decide))⟩, ⟨(m.bitC 30 5 (by decide)), (m.conC 5 (by decide))⟩⟩, ⟨⟨(m.bitC 31 0 (by decide)), (m.bitC 31 1 (by decide))⟩, ⟨(m.bitC 31 2 (by decide)), (m.bitC 31 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 4 (by decide)), (m.bitC 31 5 (by decide))⟩, ⟨(m.conC 11 (by decide)), (m.bitC 33 0 (by decide))⟩⟩, ⟨⟨(m.bitC 33 1 (by decide)), (m.bitC 33 2 (by decide))⟩, ⟨(m.bitC 33 3 (by decide)), (m.bitC 33 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLLR {f : Assignment} (m : Model f) : RootsRLLRLLR f :=
  ⟨⟨⟨⟨(m.bitC 33 5 (by decide)), ⟨(m.bitC 34 0 (by decide)), (m.bitC 34 1 (by decide))⟩⟩, ⟨⟨(m.bitC 34 2 (by decide)), (m.bitC 34 3 (by decide))⟩, ⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 (by decide)), (m.bitC 35 1 (by decide))⟩, ⟨(m.bitC 35 2 (by decide)), (m.bitC 35 3 (by decide))⟩⟩, ⟨⟨(m.bitC 35 4 (by decide)), (m.bitC 35 5 (by decide))⟩, ⟨(m.bitC 36 0 (by decide)), (m.bitC 36 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 37 0 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 3 (by decide))⟩⟩, ⟨⟨(m.bitC 37 4 (by decide)), (m.bitC 38 0 (by decide))⟩, ⟨(m.bitC 38 1 (by decide)), (m.bitC 38 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 38 4 (by decide)), (m.bitC 38 5 (by decide))⟩, ⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩⟩, ⟨⟨(m.bitC 39 2 (by decide)), (m.bitC 39 3 (by decide))⟩, ⟨(m.bitC 39 4 (by decide)), (m.bitC 39 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨linkRootsRLLRLLL m, linkRootsRLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRL {f : Assignment} (m : Model f) : RootsRLLRLRL f :=
  ⟨⟨⟨⟨(m.bitC 40 0 (by decide)), ⟨(m.bitC 40 1 (by decide)), (m.bitC 40 2 (by decide))⟩⟩, ⟨⟨(m.bitC 40 3 (by decide)), (m.bitC 40 5 (by decide))⟩, ⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 41 2 (by decide)), (m.bitC 41 4 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 4 (by decide))⟩, ⟨(m.bitC 42 5 (by decide)), (m.bitC 43 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 43 1 (by decide)), (m.bitC 43 2 (by decide))⟩, ⟨(m.bitC 43 3 (by decide)), (m.bitC 43 4 (by decide))⟩⟩, ⟨⟨(m.bitC 43 5 (by decide)), (m.bitC 44 0 (by decide))⟩, ⟨(m.bitC 44 1 (by decide)), (m.bitC 44 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 44 3 (by decide)), (m.bitC 44 4 (by decide))⟩, ⟨(m.bitC 44 5 (by decide)), (m.bitC 45 0 (by decide))⟩⟩, ⟨⟨(m.bitC 46 2 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRR {f : Assignment} (m : Model f) : RootsRLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)), (m.bitC 47 3 (by decide))⟩, ⟨(m.bitC 47 4 (by decide)), (m.conC 10 (by decide))⟩⟩, ⟨⟨(m.bitC 47 5 (by decide)), (m.bitC 48 0 (by decide))⟩, ⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 3 (by decide)), (m.bitC 48 4 (by decide))⟩, ⟨(m.bitC 48 5 (by decide)), (m.bitC 49 5 (by decide))⟩⟩, ⟨⟨(m.bitC 50 0 (by decide)), (m.bitC 50 2 (by decide))⟩, ⟨(m.bitC 50 3 (by decide)), (m.bitC 50 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 0 (by decide)), (m.bitC 52 3 (by decide))⟩, ⟨(m.bitC 53 0 (by decide)), (m.bitC 53 1 (by decide))⟩⟩, ⟨⟨(m.bitC 53 2 (by decide)), (m.bitC 53 3 (by decide))⟩, ⟨(m.bitC 53 4 (by decide)), (m.bitC 53 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 (by decide)), (m.bitC 54 1 (by decide))⟩, ⟨(m.bitC 54 2 (by decide)), (m.bitC 54 3 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 54 4 (by decide))⟩, ⟨(m.bitC 54 5 (by decide)), (m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨linkRootsRLLRLRL m, linkRootsRLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRLL {f : Assignment} (m : Model f) : RootsRLLRRLL f :=
  ⟨⟨⟨⟨(m.bitC 55 2 (by decide)), ⟨(m.bitC 55 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩, ⟨(m.bitC 56 0 (by decide)), (m.bitC 56 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 (by decide)), (m.bitC 57 1 (by decide))⟩, ⟨(m.bitC 57 2 (by decide)), (m.bitC 57 3 (by decide))⟩⟩, ⟨⟨(m.bitC 57 4 (by decide)), (m.bitC 57 5 (by decide))⟩, ⟨(m.bitC 58 0 (by decide)), (m.bitC 58 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 58 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 58 3 (by decide)), (m.bitC 58 4 (by decide))⟩⟩, ⟨⟨(m.bitC 58 5 (by decide)), (m.bitC 59 0 (by decide))⟩, ⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 4 (by decide)), (m.bitC 59 5 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨⟨(m.bitC 61 0 (by decide)), (m.bitC 61 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRLR {f : Assignment} (m : Model f) : RootsRLLRRLR f :=
  ⟨⟨⟨⟨(m.bitC 61 4 (by decide)), ⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩, ⟨(m.bitC 62 2 (by decide)), (m.bitC 62 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 62 4 (by decide)), (m.bitC 62 5 (by decide))⟩, ⟨(m.bitC 63 0 (by decide)), (m.bitC 63 1 (by decide))⟩⟩, ⟨⟨(m.bitC 63 2 (by decide)), (m.bitC 63 3 (by decide))⟩, ⟨(m.bitC 63 4 (by decide)), (m.bitC 63 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [7] [16, 32] 0 1 (by decide)), (m.poolC true [7] [16, 32] 1 0 (by decide))⟩, ⟨(m.poolC true [11] [16, 32] 1 0 (by decide)), (m.poolC true [13] [16, 32] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14] [16, 32] 1 0 (by decide)), (m.poolC true [31] [16, 32] 1 0 (by decide))⟩, ⟨(m.poolC true [37] [16, 32] 1 0 (by decide)), (m.poolC true [38] [16, 32] 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [38] [16, 32] 1 0 (by decide)), (m.poolC true [47] [16, 32] 1 0 (by decide))⟩, ⟨(m.poolC true [55] [16, 32] 1 0 (by decide)), (m.poolC true [61] [16, 32] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [62] [16, 32] 1 0 (by decide)), (m.poolC true [7, 11] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [7, 11] [32] 0 0 (by decide)), (m.poolC true [7, 13] [16] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨linkRootsRLLRRLL m, linkRootsRLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRL {f : Assignment} (m : Model f) : RootsRLLRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 13] [16] 1 0 (by decide)), ⟨(m.poolC true [7, 14] [16] 0 0 (by decide)), (m.poolC true [7, 14] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 14] [32] 0 0 (by decide)), (m.poolC true [7, 14] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [7, 21] [16] 0 0 (by decide)), (m.poolC true [7, 21] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 21] [32] 0 0 (by decide)), (m.poolC true [7, 21] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [7, 22] [16] 1 0 (by decide)), (m.poolC true [7, 22] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 25] [16] 1 0 (by decide)), (m.poolC true [7, 25] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 26] [16] 1 0 (by decide)), (m.poolC true [7, 26] [32] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [7, 28] [16] 1 0 (by decide)), (m.poolC true [7, 31] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [7, 31] [32] 0 1 (by decide)), (m.poolC true [7, 35] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 35] [32] 0 1 (by decide)), (m.poolC true [7, 37] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 37] [16] 1 0 (by decide)), (m.poolC true [7, 37] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 37] [32] 0 1 (by decide)), (m.poolC true [7, 38] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 38] [16] 1 0 (by decide)), (m.poolC true [7, 38] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 38] [32] 0 1 (by decide)), (m.poolC true [7, 41] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 41] [16] 1 0 (by decide)), (m.poolC true [7, 41] [32] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRR {f : Assignment} (m : Model f) : RootsRLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [7, 42] [16] 0 0 (by decide)), (m.poolC true [7, 42] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [7, 42] [32] 0 0 (by decide)), (m.poolC true [7, 42] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 47] [16] 1 0 (by decide)), (m.poolC true [7, 47] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [7, 55] [16] 0 0 (by decide)), (m.poolC true [7, 55] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 55] [32] 0 0 (by decide)), (m.poolC true [7, 55] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [7, 59] [16] 0 0 (by decide)), (m.poolC true [7, 59] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 59] [32] 0 0 (by decide)), (m.poolC true [7, 59] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [7, 62] [16] 0 0 (by decide)), (m.poolC true [11, 13] [16] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [11, 13] [16] 1 0 (by decide)), (m.poolC true [11, 13] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 14] [16] 1 0 (by decide)), (m.poolC true [11, 14] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 14] [32] 0 1 (by decide)), (m.poolC true [11, 21] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [11, 22] [16] 1 0 (by decide)), (m.poolC true [11, 25] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 25] [32] 0 0 (by decide)), (m.poolC true [11, 26] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [11, 28] [16] 1 0 (by decide)), (m.poolC true [11, 31] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 31] [32] 0 1 (by decide)), (m.poolC true [11, 35] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [11, 35] [32] 0 0 (by decide)), (m.poolC true [11, 35] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨linkRootsRLLRRRL m, linkRootsRLLRRRR m⟩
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
theorem linkRootsRLRLLLL {f : Assignment} (m : Model f) : RootsRLRLLLL f :=
  ⟨⟨⟨⟨(m.poolC true [11, 37] [16] 1 0 (by decide)), ⟨(m.poolC true [11, 38] [16] 0 0 (by decide)), (m.poolC true [11, 38] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 38] [32] 0 0 (by decide)), (m.poolC true [11, 38] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [11, 41] [16] 1 0 (by decide)), (m.poolC true [11, 41] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 42] [16] 0 0 (by decide)), (m.poolC true [11, 42] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [11, 42] [32] 0 0 (by decide)), (m.poolC true [11, 42] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 47] [16] 0 0 (by decide)), (m.poolC true [11, 47] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [11, 47] [32] 0 0 (by decide)), (m.poolC true [11, 47] [32] 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [11, 55] [16] 1 0 (by decide)), (m.poolC true [11, 55] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 59] [16] 1 0 (by decide)), (m.poolC true [11, 59] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 61] [16] 0 0 (by decide)), (m.poolC true [11, 61] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [11, 62] [16] 0 0 (by decide)), (m.poolC true [11, 62] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 14] [16] 0 0 (by decide)), (m.poolC true [13, 21] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [13, 21] [32] 0 0 (by decide)), (m.poolC true [13, 22] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 22] [32] 0 0 (by decide)), (m.poolC true [13, 25] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 28] [16] 0 0 (by decide)), (m.poolC true [13, 28] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLLR {f : Assignment} (m : Model f) : RootsRLRLLLR f :=
  ⟨⟨⟨⟨(m.poolC true [13, 31] [16] 1 0 (by decide)), ⟨(m.poolC true [13, 31] [32] 0 1 (by decide)), (m.poolC true [13, 35] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 35] [32] 0 1 (by decide)), (m.poolC true [13, 37] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 37] [16] 1 0 (by decide)), (m.poolC true [13, 37] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 38] [16] 0 0 (by decide)), (m.poolC true [13, 38] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 38] [32] 0 1 (by decide)), (m.poolC true [13, 41] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 41] [32] 0 0 (by decide)), (m.poolC true [13, 41] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [13, 47] [16] 1 0 (by decide)), (m.poolC true [13, 47] [32] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [13, 55] [16] 0 0 (by decide)), (m.poolC true [13, 55] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 55] [32] 0 1 (by decide)), (m.poolC true [13, 59] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 61] [16] 0 0 (by decide)), (m.poolC true [13, 61] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [13, 62] [16] 0 0 (by decide)), (m.poolC true [14, 22] [16] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 22] [16] 1 0 (by decide)), (m.poolC true [14, 22] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 26] [16] 1 0 (by decide)), (m.poolC true [14, 26] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 26] [32] 0 1 (by decide)), (m.poolC true [14, 28] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 31] [16] 0 0 (by decide)), (m.poolC true [14, 31] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨linkRootsRLRLLLL m, linkRootsRLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRL {f : Assignment} (m : Model f) : RootsRLRLLRL f :=
  ⟨⟨⟨⟨(m.poolC true [14, 31] [32] 0 0 (by decide)), ⟨(m.poolC true [14, 31] [32] 0 1 (by decide)), (m.poolC true [14, 35] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 35] [16] 1 0 (by decide)), (m.poolC true [14, 35] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [14, 37] [16] 0 0 (by decide)), (m.poolC true [14, 37] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 37] [32] 0 1 (by decide)), (m.poolC true [14, 38] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 38] [16] 1 0 (by decide)), (m.poolC true [14, 38] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 41] [16] 0 0 (by decide)), (m.poolC true [14, 41] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [14, 41] [32] 0 1 (by decide)), (m.poolC true [14, 42] [16] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [14, 42] [32] 0 1 (by decide)), (m.poolC true [14, 47] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [14, 47] [32] 0 0 (by decide)), (m.poolC true [14, 47] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 55] [16] 0 0 (by decide)), (m.poolC true [14, 55] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [14, 55] [32] 0 0 (by decide)), (m.poolC true [14, 59] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 61] [16] 0 0 (by decide)), (m.poolC true [14, 61] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [14, 62] [16] 0 0 (by decide)), (m.poolC true [14, 62] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 62] [32] 0 0 (by decide)), (m.poolC true [14, 62] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [21, 22] [16] 0 0 (by decide)), (m.poolC true [21, 22] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRR {f : Assignment} (m : Model f) : RootsRLRLLRR f :=
  ⟨⟨⟨⟨(m.poolC true [21, 22] [32] 0 0 (by decide)), ⟨(m.poolC true [21, 22] [32] 0 1 (by decide)), (m.poolC true [21, 25] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 25] [32] 0 0 (by decide)), (m.poolC true [21, 26] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [21, 28] [16] 1 0 (by decide)), (m.poolC true [21, 28] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 31] [16] 0 0 (by decide)), (m.poolC true [21, 31] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [21, 31] [32] 0 0 (by decide)), (m.poolC true [21, 31] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 35] [16] 1 0 (by decide)), (m.poolC true [21, 37] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 41] [16] 1 0 (by decide)), (m.poolC true [21, 47] [16] 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [21, 47] [32] 0 0 (by decide)), (m.poolC true [21, 55] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [21, 59] [16] 1 0 (by decide)), (m.poolC true [21, 59] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 59] [32] 0 1 (by decide)), (m.poolC true [21, 61] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [22, 26] [16] 1 0 (by decide)), (m.poolC true [22, 26] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 28] [16] 1 0 (by decide)), (m.poolC true [22, 28] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [22, 31] [16] 1 0 (by decide)), (m.poolC true [22, 31] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 31] [32] 0 1 (by decide)), (m.poolC true [22, 35] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [22, 35] [32] 0 1 (by decide)), (m.poolC true [22, 37] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨linkRootsRLRLLRL m, linkRootsRLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRLL {f : Assignment} (m : Model f) : RootsRLRLRLL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 37] [32] 0 0 (by decide)), ⟨(m.poolC true [22, 38] [16] 1 0 (by decide)), (m.poolC true [22, 38] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 38] [32] 0 1 (by decide)), (m.poolC true [22, 41] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [22, 42] [32] 0 1 (by decide)), (m.poolC true [22, 47] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 47] [32] 0 1 (by decide)), (m.poolC true [22, 55] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [22, 55] [32] 0 0 (by decide)), (m.poolC true [22, 55] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 59] [16] 1 0 (by decide)), (m.poolC true [22, 59] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 62] [16] 0 0 (by decide)), (m.poolC true [22, 62] [16] 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [22, 62] [32] 0 0 (by decide)), (m.poolC true [25, 26] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [25, 28] [16] 1 0 (by decide)), (m.poolC true [25, 31] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 31] [32] 0 1 (by decide)), (m.poolC true [25, 35] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [25, 35] [32] 0 1 (by decide)), (m.poolC true [25, 37] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 37] [32] 0 1 (by decide)), (m.poolC true [25, 38] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 38] [16] 1 0 (by decide)), (m.poolC true [25, 41] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 41] [32] 0 1 (by decide)), (m.poolC true [25, 42] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [25, 42] [32] 0 0 (by decide)), (m.poolC true [25, 47] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRLR {f : Assignment} (m : Model f) : RootsRLRLRLR f :=
  ⟨⟨⟨⟨(m.poolC true [25, 55] [16] 1 0 (by decide)), ⟨(m.poolC true [25, 55] [32] 0 1 (by decide)), (m.poolC true [25, 59] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 59] [32] 0 0 (by decide)), (m.poolC true [25, 61] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 61] [32] 0 1 (by decide)), (m.poolC true [26, 28] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 31] [16] 1 0 (by decide)), (m.poolC true [26, 31] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [26, 35] [16] 1 0 (by decide)), (m.poolC true [26, 35] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 37] [16] 1 0 (by decide)), (m.poolC true [26, 37] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 38] [32] 0 1 (by decide)), (m.poolC true [26, 41] [16] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [26, 41] [16] 1 0 (by decide)), (m.poolC true [26, 41] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 42] [16] 0 0 (by decide)), (m.poolC true [26, 42] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 42] [32] 0 0 (by decide)), (m.poolC true [26, 47] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 47] [16] 1 0 (by decide)), (m.poolC true [26, 47] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 55] [16] 1 0 (by decide)), (m.poolC true [26, 55] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 55] [32] 0 1 (by decide)), (m.poolC true [26, 59] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 59] [32] 0 0 (by decide)), (m.poolC true [26, 62] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 62] [16] 1 0 (by decide)), (m.poolC true [28, 31] [16] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨linkRootsRLRLRLL m, linkRootsRLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRL {f : Assignment} (m : Model f) : RootsRLRLRRL f :=
  ⟨⟨⟨⟨(m.poolC true [28, 31] [16] 1 0 (by decide)), ⟨(m.poolC true [28, 31] [32] 0 1 (by decide)), (m.poolC true [28, 35] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 35] [16] 1 0 (by decide)), (m.poolC true [28, 35] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [28, 37] [16] 1 0 (by decide)), (m.poolC true [28, 38] [16] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [28, 41] [16] 1 0 (by decide)), (m.poolC true [28, 42] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [28, 42] [32] 0 1 (by decide)), (m.poolC true [28, 47] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 55] [16] 0 0 (by decide)), (m.poolC true [28, 55] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [28, 55] [32] 0 1 (by decide)), (m.poolC true [28, 59] [16] 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [28, 59] [32] 0 1 (by decide)), (m.poolC true [28, 61] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 61] [16] 1 0 (by decide)), (m.poolC true [28, 61] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 62] [16] 0 0 (by decide)), (m.poolC true [28, 62] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [31, 35] [16] 0 0 (by decide)), (m.poolC true [31, 35] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 35] [32] 0 1 (by decide)), (m.poolC true [31, 37] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 37] [16] 1 0 (by decide)), (m.poolC true [31, 37] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 38] [16] 0 0 (by decide)), (m.poolC true [31, 38] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 38] [32] 0 1 (by decide)), (m.poolC true [31, 41] [32] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRR {f : Assignment} (m : Model f) : RootsRLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [31, 41] [32] 0 1 (by decide)), (m.poolC true [31, 42] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 42] [16] 1 0 (by decide)), (m.poolC true [31, 42] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 47] [16] 1 0 (by decide)), (m.poolC true [31, 47] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 47] [32] 0 1 (by decide)), (m.poolC true [31, 55] [16] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 55] [16] 1 0 (by decide)), (m.poolC true [31, 55] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 55] [32] 0 1 (by decide)), (m.poolC true [31, 59] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 59] [32] 0 1 (by decide)), (m.poolC true [31, 61] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 61] [16] 1 0 (by decide)), (m.poolC true [31, 61] [32] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [31, 61] [32] 0 1 (by decide)), (m.poolC true [31, 62] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 62] [16] 1 0 (by decide)), (m.poolC true [31, 62] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 37] [16] 0 0 (by decide)), (m.poolC true [35, 37] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [35, 37] [32] 0 0 (by decide)), (m.poolC true [35, 37] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 38] [16] 0 0 (by decide)), (m.poolC true [35, 38] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [35, 38] [32] 0 1 (by decide)), (m.poolC true [35, 41] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 41] [16] 1 0 (by decide)), (m.poolC true [35, 41] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [35, 42] [16] 0 0 (by decide)), (m.poolC true [35, 42] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨linkRootsRLRLRRL m, linkRootsRLRLRRR m⟩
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
theorem linkRootsRLRRLLL {f : Assignment} (m : Model f) : RootsRLRRLLL f :=
  ⟨⟨⟨⟨(m.poolC true [35, 42] [32] 0 1 (by decide)), ⟨(m.poolC true [35, 47] [16] 0 0 (by decide)), (m.poolC true [35, 47] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 47] [32] 0 1 (by decide)), (m.poolC true [35, 55] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 55] [16] 1 0 (by decide)), (m.poolC true [35, 55] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 55] [32] 0 1 (by decide)), (m.poolC true [35, 59] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [35, 59] [32] 0 0 (by decide)), (m.poolC true [35, 59] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 61] [32] 0 1 (by decide)), (m.poolC true [35, 62] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [35, 62] [32] 0 1 (by decide)), (m.poolC true [37, 38] [16] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [37, 41] [16] 1 0 (by decide)), (m.poolC true [37, 41] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [37, 42] [16] 1 0 (by decide)), (m.poolC true [37, 47] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [37, 47] [16] 1 0 (by decide)), (m.poolC true [37, 47] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 47] [32] 0 1 (by decide)), (m.poolC true [37, 55] [16] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [37, 55] [16] 1 0 (by decide)), (m.poolC true [37, 55] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 55] [32] 0 1 (by decide)), (m.poolC true [37, 59] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [37, 59] [16] 1 0 (by decide)), (m.poolC true [37, 59] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 59] [32] 0 1 (by decide)), (m.poolC true [37, 61] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLLR {f : Assignment} (m : Model f) : RootsRLRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [37, 61] [32] 0 1 (by decide)), ⟨(m.poolC true [37, 62] [16] 1 0 (by decide)), (m.poolC true [37, 62] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [38, 41] [16] 0 0 (by decide)), (m.poolC true [38, 41] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [38, 42] [16] 0 0 (by decide)), (m.poolC true [38, 42] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [38, 42] [32] 0 0 (by decide)), (m.poolC true [38, 42] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [38, 47] [16] 0 0 (by decide)), (m.poolC true [38, 47] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [38, 47] [32] 0 1 (by decide)), (m.poolC true [38, 55] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 55] [16] 1 0 (by decide)), (m.poolC true [38, 55] [32] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [38, 55] [32] 0 1 (by decide)), (m.poolC true [38, 59] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 59] [16] 1 0 (by decide)), (m.poolC true [38, 59] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [38, 61] [16] 0 0 (by decide)), (m.poolC true [38, 61] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [38, 61] [32] 0 0 (by decide)), (m.poolC true [38, 61] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [38, 62] [16] 0 0 (by decide)), (m.poolC true [38, 62] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [38, 62] [32] 0 1 (by decide)), (m.poolC true [41, 42] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [41, 42] [32] 0 1 (by decide)), (m.poolC true [41, 47] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [41, 47] [32] 0 1 (by decide)), (m.poolC true [41, 55] [16] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨linkRootsRLRRLLL m, linkRootsRLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRL {f : Assignment} (m : Model f) : RootsRLRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [41, 55] [16] 1 0 (by decide)), ⟨(m.poolC true [41, 55] [32] 0 0 (by decide)), (m.poolC true [41, 55] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [41, 59] [16] 0 0 (by decide)), (m.poolC true [41, 59] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [41, 59] [32] 0 0 (by decide)), (m.poolC true [41, 59] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [41, 61] [16] 0 0 (by decide)), (m.poolC true [41, 61] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [41, 62] [16] 0 0 (by decide)), (m.poolC true [41, 62] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [41, 62] [32] 0 1 (by decide)), (m.poolC true [42, 47] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [42, 47] [16] 1 0 (by decide)), (m.poolC true [42, 47] [32] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [42, 47] [32] 0 1 (by decide)), (m.poolC true [42, 55] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [42, 55] [16] 1 0 (by decide)), (m.poolC true [42, 55] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [42, 59] [16] 0 0 (by decide)), (m.poolC true [42, 59] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [42, 59] [32] 0 0 (by decide)), (m.poolC true [42, 59] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [42, 61] [32] 0 1 (by decide)), (m.poolC true [42, 62] [16] 0 0 (by decide))⟩, ⟨(m.poolC true [47, 55] [16] 0 0 (by decide)), (m.poolC true [47, 55] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [47, 55] [32] 0 0 (by decide)), (m.poolC true [47, 55] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [47, 59] [16] 0 0 (by decide)), (m.poolC true [47, 59] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRR {f : Assignment} (m : Model f) : RootsRLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [47, 59] [32] 0 0 (by decide)), (m.poolC true [47, 59] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [47, 61] [16] 0 0 (by decide)), (m.poolC true [47, 61] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [47, 62] [16] 0 0 (by decide)), (m.poolC true [47, 62] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [47, 62] [32] 0 0 (by decide)), (m.poolC true [47, 62] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [55, 59] [16] 0 0 (by decide)), (m.poolC true [55, 59] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [55, 59] [32] 0 0 (by decide)), (m.poolC true [55, 59] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [55, 61] [16] 0 0 (by decide)), (m.poolC true [55, 61] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [55, 62] [16] 0 0 (by decide)), (m.poolC true [55, 62] [16] 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [55, 62] [32] 0 0 (by decide)), (m.poolC true [55, 62] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [59, 61] [16] 0 0 (by decide)), (m.poolC true [59, 61] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [59, 61] [32] 0 0 (by decide)), (m.poolC true [59, 61] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [59, 62] [16] 0 0 (by decide)), (m.poolC true [59, 62] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [59, 62] [32] 0 0 (by decide)), (m.poolC true [59, 62] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [61, 62] [16] 0 0 (by decide)), (m.poolC true [7, 11, 13] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 11, 14] [] 0 0 (by decide)), (m.poolC true [7, 11, 21] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 11, 22] [] 0 0 (by decide)), (m.poolC true [7, 11, 25] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨linkRootsRLRRLRL m, linkRootsRLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRLL {f : Assignment} (m : Model f) : RootsRLRRRLL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 11, 26] [] 0 0 (by decide)), ⟨(m.poolC true [7, 11, 28] [] 0 0 (by decide)), (m.poolC true [7, 11, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 11, 35] [] 0 0 (by decide)), (m.poolC true [7, 11, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 11, 38] [] 0 0 (by decide)), (m.poolC true [7, 11, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 11, 42] [] 0 0 (by decide)), (m.poolC true [7, 11, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 11, 55] [] 0 0 (by decide)), (m.poolC true [7, 11, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 11, 61] [] 0 0 (by decide)), (m.poolC true [7, 11, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 13, 14] [] 0 0 (by decide)), (m.poolC true [7, 13, 21] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [7, 13, 22] [] 0 0 (by decide)), (m.poolC true [7, 13, 25] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 13, 26] [] 0 0 (by decide)), (m.poolC true [7, 13, 28] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 13, 31] [] 0 0 (by decide)), (m.poolC true [7, 13, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 13, 37] [] 0 0 (by decide)), (m.poolC true [7, 13, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 13, 41] [] 0 0 (by decide)), (m.poolC true [7, 13, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 13, 47] [] 0 0 (by decide)), (m.poolC true [7, 13, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 13, 59] [] 0 0 (by decide)), (m.poolC true [7, 13, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 13, 62] [] 0 0 (by decide)), (m.poolC true [7, 14, 21] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRLR {f : Assignment} (m : Model f) : RootsRLRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 14, 22] [] 0 0 (by decide)), ⟨(m.poolC true [7, 14, 25] [] 0 0 (by decide)), (m.poolC true [7, 14, 26] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 14, 28] [] 0 0 (by decide)), (m.poolC true [7, 14, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 14, 35] [] 0 0 (by decide)), (m.poolC true [7, 14, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 14, 38] [] 0 0 (by decide)), (m.poolC true [7, 14, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 14, 42] [] 0 0 (by decide)), (m.poolC true [7, 14, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 14, 55] [] 0 0 (by decide)), (m.poolC true [7, 14, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 14, 61] [] 0 0 (by decide)), (m.poolC true [7, 14, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [7, 21, 22] [] 0 0 (by decide)), (m.poolC true [7, 21, 25] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 26] [] 0 0 (by decide)), (m.poolC true [7, 21, 28] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 21, 31] [] 0 0 (by decide)), (m.poolC true [7, 21, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 37] [] 0 0 (by decide)), (m.poolC true [7, 21, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 21, 41] [] 0 0 (by decide)), (m.poolC true [7, 21, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 47] [] 0 0 (by decide)), (m.poolC true [7, 21, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 21, 59] [] 0 0 (by decide)), (m.poolC true [7, 21, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 62] [] 0 0 (by decide)), (m.poolC true [7, 22, 25] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨linkRootsRLRRRLL m, linkRootsRLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRL {f : Assignment} (m : Model f) : RootsRLRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 22, 26] [] 0 0 (by decide)), ⟨(m.poolC true [7, 22, 28] [] 0 0 (by decide)), (m.poolC true [7, 22, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 22, 35] [] 0 0 (by decide)), (m.poolC true [7, 22, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 38] [] 0 0 (by decide)), (m.poolC true [7, 22, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 22, 42] [] 0 0 (by decide)), (m.poolC true [7, 22, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 55] [] 0 0 (by decide)), (m.poolC true [7, 22, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 22, 61] [] 0 0 (by decide)), (m.poolC true [7, 22, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 25, 26] [] 0 0 (by decide)), (m.poolC true [7, 25, 28] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [7, 25, 31] [] 0 0 (by decide)), (m.poolC true [7, 25, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 25, 37] [] 0 0 (by decide)), (m.poolC true [7, 25, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 25, 41] [] 0 0 (by decide)), (m.poolC true [7, 25, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 25, 47] [] 0 0 (by decide)), (m.poolC true [7, 25, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 25, 59] [] 0 0 (by decide)), (m.poolC true [7, 25, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 25, 62] [] 0 0 (by decide)), (m.poolC true [7, 26, 28] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 26, 31] [] 0 0 (by decide)), (m.poolC true [7, 26, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 26, 37] [] 0 0 (by decide)), (m.poolC true [7, 26, 38] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRR {f : Assignment} (m : Model f) : RootsRLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [7, 26, 41] [] 0 0 (by decide)), (m.poolC true [7, 26, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 26, 47] [] 0 0 (by decide)), (m.poolC true [7, 26, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 26, 59] [] 0 0 (by decide)), (m.poolC true [7, 26, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 26, 62] [] 0 0 (by decide)), (m.poolC true [7, 28, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 28, 35] [] 0 0 (by decide)), (m.poolC true [7, 28, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 28, 38] [] 0 0 (by decide)), (m.poolC true [7, 28, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 28, 42] [] 0 0 (by decide)), (m.poolC true [7, 28, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 28, 55] [] 0 0 (by decide)), (m.poolC true [7, 28, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [7, 28, 61] [] 0 0 (by decide)), (m.poolC true [7, 28, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 35] [] 0 0 (by decide)), (m.poolC true [7, 31, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 31, 38] [] 0 0 (by decide)), (m.poolC true [7, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 42] [] 0 0 (by decide)), (m.poolC true [7, 31, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 31, 55] [] 0 0 (by decide)), (m.poolC true [7, 31, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 61] [] 0 0 (by decide)), (m.poolC true [7, 31, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 35, 37] [] 0 0 (by decide)), (m.poolC true [7, 35, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 35, 41] [] 0 0 (by decide)), (m.poolC true [7, 35, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨linkRootsRLRRRRL m, linkRootsRLRRRRR m⟩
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
theorem linkRootsRRLLLLL {f : Assignment} (m : Model f) : RootsRRLLLLL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 35, 47] [] 0 0 (by decide)), ⟨(m.poolC true [7, 35, 55] [] 0 0 (by decide)), (m.poolC true [7, 35, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 35, 61] [] 0 0 (by decide)), (m.poolC true [7, 35, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 37, 38] [] 0 0 (by decide)), (m.poolC true [7, 37, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 37, 42] [] 0 0 (by decide)), (m.poolC true [7, 37, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 37, 55] [] 0 0 (by decide)), (m.poolC true [7, 37, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 37, 61] [] 0 0 (by decide)), (m.poolC true [7, 37, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 38, 41] [] 0 0 (by decide)), (m.poolC true [7, 38, 42] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [7, 38, 47] [] 0 0 (by decide)), (m.poolC true [7, 38, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 38, 59] [] 0 0 (by decide)), (m.poolC true [7, 38, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 38, 62] [] 0 0 (by decide)), (m.poolC true [7, 41, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 41, 47] [] 0 0 (by decide)), (m.poolC true [7, 41, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 41, 59] [] 0 0 (by decide)), (m.poolC true [7, 41, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 41, 62] [] 0 0 (by decide)), (m.poolC true [7, 42, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 42, 55] [] 0 0 (by decide)), (m.poolC true [7, 42, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 42, 61] [] 0 0 (by decide)), (m.poolC true [7, 42, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLLR {f : Assignment} (m : Model f) : RootsRRLLLLR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 47, 59] [] 0 0 (by decide)), (m.poolC true [7, 47, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 47, 62] [] 0 0 (by decide)), (m.poolC true [7, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 55, 61] [] 0 0 (by decide)), (m.poolC true [7, 55, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 59, 61] [] 0 0 (by decide)), (m.poolC true [7, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 61, 62] [] 0 0 (by decide)), (m.poolC true [11, 13, 14] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 13, 21] [] 0 0 (by decide)), (m.poolC true [11, 13, 22] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 13, 25] [] 0 0 (by decide)), (m.poolC true [11, 13, 26] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [11, 13, 28] [] 0 0 (by decide)), (m.poolC true [11, 13, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 13, 35] [] 0 0 (by decide)), (m.poolC true [11, 13, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 13, 38] [] 0 0 (by decide)), (m.poolC true [11, 13, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 13, 42] [] 0 0 (by decide)), (m.poolC true [11, 13, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 13, 55] [] 0 0 (by decide)), (m.poolC true [11, 13, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 13, 61] [] 0 0 (by decide)), (m.poolC true [11, 13, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 14, 21] [] 0 0 (by decide)), (m.poolC true [11, 14, 22] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 14, 25] [] 0 0 (by decide)), (m.poolC true [11, 14, 26] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨linkRootsRRLLLLL m, linkRootsRRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRL {f : Assignment} (m : Model f) : RootsRRLLLRL f :=
  ⟨⟨⟨⟨(m.poolC true [11, 14, 28] [] 0 0 (by decide)), ⟨(m.poolC true [11, 14, 31] [] 0 0 (by decide)), (m.poolC true [11, 14, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 14, 37] [] 0 0 (by decide)), (m.poolC true [11, 14, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 14, 41] [] 0 0 (by decide)), (m.poolC true [11, 14, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 14, 47] [] 0 0 (by decide)), (m.poolC true [11, 14, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 14, 59] [] 0 0 (by decide)), (m.poolC true [11, 14, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 14, 62] [] 0 0 (by decide)), (m.poolC true [11, 21, 22] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 21, 25] [] 0 0 (by decide)), (m.poolC true [11, 21, 26] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [11, 21, 28] [] 0 0 (by decide)), (m.poolC true [11, 21, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 21, 35] [] 0 0 (by decide)), (m.poolC true [11, 21, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 21, 38] [] 0 0 (by decide)), (m.poolC true [11, 21, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 21, 42] [] 0 0 (by decide)), (m.poolC true [11, 21, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 21, 55] [] 0 0 (by decide)), (m.poolC true [11, 21, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 21, 61] [] 0 0 (by decide)), (m.poolC true [11, 21, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 22, 25] [] 0 0 (by decide)), (m.poolC true [11, 22, 26] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 22, 28] [] 0 0 (by decide)), (m.poolC true [11, 22, 31] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRR {f : Assignment} (m : Model f) : RootsRRLLLRR f :=
  ⟨⟨⟨⟨(m.poolC true [11, 22, 35] [] 0 0 (by decide)), ⟨(m.poolC true [11, 22, 37] [] 0 0 (by decide)), (m.poolC true [11, 22, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 22, 41] [] 0 0 (by decide)), (m.poolC true [11, 22, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 22, 55] [] 0 0 (by decide)), (m.poolC true [11, 22, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 22, 61] [] 0 0 (by decide)), (m.poolC true [11, 22, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 25, 26] [] 0 0 (by decide)), (m.poolC true [11, 25, 28] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 25, 37] [] 0 0 (by decide)), (m.poolC true [11, 25, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 25, 41] [] 0 0 (by decide)), (m.poolC true [11, 25, 42] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [11, 25, 47] [] 0 0 (by decide)), (m.poolC true [11, 25, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 25, 59] [] 0 0 (by decide)), (m.poolC true [11, 25, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 25, 62] [] 0 0 (by decide)), (m.poolC true [11, 26, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 26, 31] [] 0 0 (by decide)), (m.poolC true [11, 26, 35] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 26, 37] [] 0 0 (by decide)), (m.poolC true [11, 26, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 26, 41] [] 0 0 (by decide)), (m.poolC true [11, 26, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 26, 47] [] 0 0 (by decide)), (m.poolC true [11, 26, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 26, 59] [] 0 0 (by decide)), (m.poolC true [11, 26, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨linkRootsRRLLLRL m, linkRootsRRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRLL {f : Assignment} (m : Model f) : RootsRRLLRLL f :=
  ⟨⟨⟨⟨(m.poolC true [11, 26, 62] [] 0 0 (by decide)), ⟨(m.poolC true [11, 28, 31] [] 0 0 (by decide)), (m.poolC true [11, 28, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 28, 37] [] 0 0 (by decide)), (m.poolC true [11, 28, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 28, 41] [] 0 0 (by decide)), (m.poolC true [11, 28, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 28, 47] [] 0 0 (by decide)), (m.poolC true [11, 28, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 28, 59] [] 0 0 (by decide)), (m.poolC true [11, 28, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 31, 35] [] 0 0 (by decide)), (m.poolC true [11, 31, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 31, 38] [] 0 0 (by decide)), (m.poolC true [11, 31, 41] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [11, 31, 42] [] 0 0 (by decide)), (m.poolC true [11, 31, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 31, 55] [] 0 0 (by decide)), (m.poolC true [11, 31, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 31, 61] [] 0 0 (by decide)), (m.poolC true [11, 31, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 35, 37] [] 0 0 (by decide)), (m.poolC true [11, 35, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 35, 41] [] 0 0 (by decide)), (m.poolC true [11, 35, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 35, 47] [] 0 0 (by decide)), (m.poolC true [11, 35, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 35, 59] [] 0 0 (by decide)), (m.poolC true [11, 35, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 35, 62] [] 0 0 (by decide)), (m.poolC true [11, 37, 38] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRLR {f : Assignment} (m : Model f) : RootsRRLLRLR f :=
  ⟨⟨⟨⟨(m.poolC true [11, 37, 41] [] 0 0 (by decide)), ⟨(m.poolC true [11, 37, 42] [] 0 0 (by decide)), (m.poolC true [11, 37, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 37, 55] [] 0 0 (by decide)), (m.poolC true [11, 37, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 37, 61] [] 0 0 (by decide)), (m.poolC true [11, 37, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 38, 41] [] 0 0 (by decide)), (m.poolC true [11, 38, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 38, 47] [] 0 0 (by decide)), (m.poolC true [11, 38, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 38, 59] [] 0 0 (by decide)), (m.poolC true [11, 38, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 38, 62] [] 0 0 (by decide)), (m.poolC true [11, 41, 42] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [11, 41, 47] [] 0 0 (by decide)), (m.poolC true [11, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 41, 59] [] 0 0 (by decide)), (m.poolC true [11, 41, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 41, 62] [] 0 0 (by decide)), (m.poolC true [11, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 42, 55] [] 0 0 (by decide)), (m.poolC true [11, 42, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 42, 61] [] 0 0 (by decide)), (m.poolC true [11, 42, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 47, 55] [] 0 0 (by decide)), (m.poolC true [11, 47, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 47, 61] [] 0 0 (by decide)), (m.poolC true [11, 47, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 55, 59] [] 0 0 (by decide)), (m.poolC true [11, 55, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨linkRootsRRLLRLL m, linkRootsRRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRL {f : Assignment} (m : Model f) : RootsRRLLRRL f :=
  ⟨⟨⟨⟨(m.poolC true [11, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [11, 59, 61] [] 0 0 (by decide)), (m.poolC true [11, 59, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 61, 62] [] 0 0 (by decide)), (m.poolC true [13, 14, 21] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 14, 22] [] 0 0 (by decide)), (m.poolC true [13, 14, 25] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 14, 26] [] 0 0 (by decide)), (m.poolC true [13, 14, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 14, 31] [] 0 0 (by decide)), (m.poolC true [13, 14, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 14, 37] [] 0 0 (by decide)), (m.poolC true [13, 14, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 14, 41] [] 0 0 (by decide)), (m.poolC true [13, 14, 42] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [13, 14, 47] [] 0 0 (by decide)), (m.poolC true [13, 14, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 14, 59] [] 0 0 (by decide)), (m.poolC true [13, 14, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 14, 62] [] 0 0 (by decide)), (m.poolC true [13, 21, 22] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 21, 25] [] 0 0 (by decide)), (m.poolC true [13, 21, 26] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 21, 28] [] 0 0 (by decide)), (m.poolC true [13, 21, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 21, 35] [] 0 0 (by decide)), (m.poolC true [13, 21, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 21, 38] [] 0 0 (by decide)), (m.poolC true [13, 21, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 21, 42] [] 0 0 (by decide)), (m.poolC true [13, 21, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRR {f : Assignment} (m : Model f) : RootsRRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [13, 21, 55] [] 0 0 (by decide)), (m.poolC true [13, 21, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 21, 61] [] 0 0 (by decide)), (m.poolC true [13, 21, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 22, 28] [] 0 0 (by decide)), (m.poolC true [13, 22, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 22, 35] [] 0 0 (by decide)), (m.poolC true [13, 22, 37] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 22, 38] [] 0 0 (by decide)), (m.poolC true [13, 22, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 22, 42] [] 0 0 (by decide)), (m.poolC true [13, 22, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 22, 55] [] 0 0 (by decide)), (m.poolC true [13, 22, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 22, 61] [] 0 0 (by decide)), (m.poolC true [13, 22, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [13, 25, 26] [] 0 0 (by decide)), (m.poolC true [13, 25, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 25, 31] [] 0 0 (by decide)), (m.poolC true [13, 25, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 25, 37] [] 0 0 (by decide)), (m.poolC true [13, 25, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 25, 41] [] 0 0 (by decide)), (m.poolC true [13, 25, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 25, 47] [] 0 0 (by decide)), (m.poolC true [13, 25, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 25, 59] [] 0 0 (by decide)), (m.poolC true [13, 25, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 25, 62] [] 0 0 (by decide)), (m.poolC true [13, 26, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 26, 31] [] 0 0 (by decide)), (m.poolC true [13, 26, 35] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨linkRootsRRLLRRL m, linkRootsRRLLRRR m⟩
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
theorem linkRootsRRLRLLL {f : Assignment} (m : Model f) : RootsRRLRLLL f :=
  ⟨⟨⟨⟨(m.poolC true [13, 26, 38] [] 0 0 (by decide)), ⟨(m.poolC true [13, 26, 41] [] 0 0 (by decide)), (m.poolC true [13, 26, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 26, 47] [] 0 0 (by decide)), (m.poolC true [13, 26, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 26, 59] [] 0 0 (by decide)), (m.poolC true [13, 26, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 26, 62] [] 0 0 (by decide)), (m.poolC true [13, 28, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 28, 35] [] 0 0 (by decide)), (m.poolC true [13, 28, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 28, 41] [] 0 0 (by decide)), (m.poolC true [13, 28, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 28, 47] [] 0 0 (by decide)), (m.poolC true [13, 28, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [13, 28, 59] [] 0 0 (by decide)), (m.poolC true [13, 28, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 28, 62] [] 0 0 (by decide)), (m.poolC true [13, 31, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 31, 37] [] 0 0 (by decide)), (m.poolC true [13, 31, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 31, 41] [] 0 0 (by decide)), (m.poolC true [13, 31, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 31, 47] [] 0 0 (by decide)), (m.poolC true [13, 31, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 31, 59] [] 0 0 (by decide)), (m.poolC true [13, 31, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 31, 62] [] 0 0 (by decide)), (m.poolC true [13, 35, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 35, 38] [] 0 0 (by decide)), (m.poolC true [13, 35, 41] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLLR {f : Assignment} (m : Model f) : RootsRRLRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [13, 35, 42] [] 0 0 (by decide)), ⟨(m.poolC true [13, 35, 47] [] 0 0 (by decide)), (m.poolC true [13, 35, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 35, 59] [] 0 0 (by decide)), (m.poolC true [13, 35, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 35, 62] [] 0 0 (by decide)), (m.poolC true [13, 37, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 37, 41] [] 0 0 (by decide)), (m.poolC true [13, 37, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 37, 47] [] 0 0 (by decide)), (m.poolC true [13, 37, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 37, 59] [] 0 0 (by decide)), (m.poolC true [13, 37, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 37, 62] [] 0 0 (by decide)), (m.poolC true [13, 38, 41] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [13, 38, 42] [] 0 0 (by decide)), (m.poolC true [13, 38, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 38, 55] [] 0 0 (by decide)), (m.poolC true [13, 38, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 38, 61] [] 0 0 (by decide)), (m.poolC true [13, 38, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 41, 42] [] 0 0 (by decide)), (m.poolC true [13, 41, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 41, 55] [] 0 0 (by decide)), (m.poolC true [13, 41, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 41, 62] [] 0 0 (by decide)), (m.poolC true [13, 42, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 42, 55] [] 0 0 (by decide)), (m.poolC true [13, 42, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 42, 61] [] 0 0 (by decide)), (m.poolC true [13, 42, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨linkRootsRRLRLLL m, linkRootsRRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRL {f : Assignment} (m : Model f) : RootsRRLRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [13, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [13, 47, 59] [] 0 0 (by decide)), (m.poolC true [13, 47, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 47, 62] [] 0 0 (by decide)), (m.poolC true [13, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 55, 61] [] 0 0 (by decide)), (m.poolC true [13, 55, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 59, 61] [] 0 0 (by decide)), (m.poolC true [13, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 61, 62] [] 0 0 (by decide)), (m.poolC true [14, 21, 22] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 21, 26] [] 0 0 (by decide)), (m.poolC true [14, 21, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 21, 31] [] 0 0 (by decide)), (m.poolC true [14, 21, 35] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [14, 21, 37] [] 0 0 (by decide)), (m.poolC true [14, 21, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 21, 47] [] 0 0 (by decide)), (m.poolC true [14, 21, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 21, 59] [] 0 0 (by decide)), (m.poolC true [14, 21, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 21, 62] [] 0 0 (by decide)), (m.poolC true [14, 22, 25] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 22, 26] [] 0 0 (by decide)), (m.poolC true [14, 22, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 22, 31] [] 0 0 (by decide)), (m.poolC true [14, 22, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 22, 37] [] 0 0 (by decide)), (m.poolC true [14, 22, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 22, 41] [] 0 0 (by decide)), (m.poolC true [14, 22, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRR {f : Assignment} (m : Model f) : RootsRRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [14, 22, 47] [] 0 0 (by decide)), (m.poolC true [14, 22, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 22, 59] [] 0 0 (by decide)), (m.poolC true [14, 22, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 22, 62] [] 0 0 (by decide)), (m.poolC true [14, 25, 26] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 25, 28] [] 0 0 (by decide)), (m.poolC true [14, 25, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 25, 35] [] 0 0 (by decide)), (m.poolC true [14, 25, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 25, 38] [] 0 0 (by decide)), (m.poolC true [14, 25, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 25, 42] [] 0 0 (by decide)), (m.poolC true [14, 25, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 25, 55] [] 0 0 (by decide)), (m.poolC true [14, 25, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [14, 25, 61] [] 0 0 (by decide)), (m.poolC true [14, 25, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 26, 28] [] 0 0 (by decide)), (m.poolC true [14, 26, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 26, 35] [] 0 0 (by decide)), (m.poolC true [14, 26, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 26, 38] [] 0 0 (by decide)), (m.poolC true [14, 26, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 26, 42] [] 0 0 (by decide)), (m.poolC true [14, 26, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 26, 55] [] 0 0 (by decide)), (m.poolC true [14, 26, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 26, 61] [] 0 0 (by decide)), (m.poolC true [14, 26, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 28, 31] [] 0 0 (by decide)), (m.poolC true [14, 28, 35] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨linkRootsRRLRLRL m, linkRootsRRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRLL {f : Assignment} (m : Model f) : RootsRRLRRLL f :=
  ⟨⟨⟨⟨(m.poolC true [14, 28, 37] [] 0 0 (by decide)), ⟨(m.poolC true [14, 28, 38] [] 0 0 (by decide)), (m.poolC true [14, 28, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 28, 47] [] 0 0 (by decide)), (m.poolC true [14, 28, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 28, 59] [] 0 0 (by decide)), (m.poolC true [14, 28, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 31, 35] [] 0 0 (by decide)), (m.poolC true [14, 31, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 31, 38] [] 0 0 (by decide)), (m.poolC true [14, 31, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 31, 42] [] 0 0 (by decide)), (m.poolC true [14, 31, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 31, 55] [] 0 0 (by decide)), (m.poolC true [14, 31, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [14, 31, 61] [] 0 0 (by decide)), (m.poolC true [14, 31, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 35, 37] [] 0 0 (by decide)), (m.poolC true [14, 35, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 35, 41] [] 0 0 (by decide)), (m.poolC true [14, 35, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 35, 47] [] 0 0 (by decide)), (m.poolC true [14, 35, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 35, 59] [] 0 0 (by decide)), (m.poolC true [14, 35, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 35, 62] [] 0 0 (by decide)), (m.poolC true [14, 37, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 37, 41] [] 0 0 (by decide)), (m.poolC true [14, 37, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 37, 47] [] 0 0 (by decide)), (m.poolC true [14, 37, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRLR {f : Assignment} (m : Model f) : RootsRRLRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [14, 37, 59] [] 0 0 (by decide)), ⟨(m.poolC true [14, 37, 61] [] 0 0 (by decide)), (m.poolC true [14, 37, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 38, 41] [] 0 0 (by decide)), (m.poolC true [14, 38, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 38, 47] [] 0 0 (by decide)), (m.poolC true [14, 38, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 38, 59] [] 0 0 (by decide)), (m.poolC true [14, 38, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 38, 62] [] 0 0 (by decide)), (m.poolC true [14, 41, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 41, 47] [] 0 0 (by decide)), (m.poolC true [14, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 41, 59] [] 0 0 (by decide)), (m.poolC true [14, 41, 61] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [14, 41, 62] [] 0 0 (by decide)), (m.poolC true [14, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 42, 55] [] 0 0 (by decide)), (m.poolC true [14, 42, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 42, 61] [] 0 0 (by decide)), (m.poolC true [14, 42, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 47, 55] [] 0 0 (by decide)), (m.poolC true [14, 47, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [14, 47, 61] [] 0 0 (by decide)), (m.poolC true [14, 47, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 55, 59] [] 0 0 (by decide)), (m.poolC true [14, 55, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 55, 62] [] 0 0 (by decide)), (m.poolC true [14, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 59, 62] [] 0 0 (by decide)), (m.poolC true [14, 61, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨linkRootsRRLRRLL m, linkRootsRRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRL {f : Assignment} (m : Model f) : RootsRRLRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [21, 22, 25] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 26] [] 0 0 (by decide)), (m.poolC true [21, 22, 28] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 22, 31] [] 0 0 (by decide)), (m.poolC true [21, 22, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 37] [] 0 0 (by decide)), (m.poolC true [21, 22, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 22, 42] [] 0 0 (by decide)), (m.poolC true [21, 22, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 55] [] 0 0 (by decide)), (m.poolC true [21, 22, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 22, 61] [] 0 0 (by decide)), (m.poolC true [21, 22, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 25, 26] [] 0 0 (by decide)), (m.poolC true [21, 25, 28] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [21, 25, 31] [] 0 0 (by decide)), (m.poolC true [21, 25, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 25, 37] [] 0 0 (by decide)), (m.poolC true [21, 25, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 25, 47] [] 0 0 (by decide)), (m.poolC true [21, 25, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 25, 59] [] 0 0 (by decide)), (m.poolC true [21, 25, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 25, 62] [] 0 0 (by decide)), (m.poolC true [21, 26, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 26, 35] [] 0 0 (by decide)), (m.poolC true [21, 26, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 26, 38] [] 0 0 (by decide)), (m.poolC true [21, 26, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 26, 42] [] 0 0 (by decide)), (m.poolC true [21, 26, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRR {f : Assignment} (m : Model f) : RootsRRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [21, 26, 55] [] 0 0 (by decide)), (m.poolC true [21, 26, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 26, 61] [] 0 0 (by decide)), (m.poolC true [21, 26, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 28, 31] [] 0 0 (by decide)), (m.poolC true [21, 28, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 28, 38] [] 0 0 (by decide)), (m.poolC true [21, 28, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 28, 42] [] 0 0 (by decide)), (m.poolC true [21, 28, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 28, 55] [] 0 0 (by decide)), (m.poolC true [21, 28, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 28, 61] [] 0 0 (by decide)), (m.poolC true [21, 28, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 35] [] 0 0 (by decide)), (m.poolC true [21, 31, 37] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [21, 31, 38] [] 0 0 (by decide)), (m.poolC true [21, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 42] [] 0 0 (by decide)), (m.poolC true [21, 31, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 31, 55] [] 0 0 (by decide)), (m.poolC true [21, 31, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 61] [] 0 0 (by decide)), (m.poolC true [21, 31, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 35, 37] [] 0 0 (by decide)), (m.poolC true [21, 35, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 35, 41] [] 0 0 (by decide)), (m.poolC true [21, 35, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 35, 47] [] 0 0 (by decide)), (m.poolC true [21, 35, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 35, 59] [] 0 0 (by decide)), (m.poolC true [21, 35, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨linkRootsRRLRRRL m, linkRootsRRLRRRR m⟩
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
theorem linkRootsRRRLLLL {f : Assignment} (m : Model f) : RootsRRRLLLL f :=
  ⟨⟨⟨⟨(m.poolC true [21, 35, 62] [] 0 0 (by decide)), ⟨(m.poolC true [21, 37, 38] [] 0 0 (by decide)), (m.poolC true [21, 37, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 37, 42] [] 0 0 (by decide)), (m.poolC true [21, 37, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 37, 55] [] 0 0 (by decide)), (m.poolC true [21, 37, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 37, 61] [] 0 0 (by decide)), (m.poolC true [21, 37, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 38, 41] [] 0 0 (by decide)), (m.poolC true [21, 38, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 38, 47] [] 0 0 (by decide)), (m.poolC true [21, 38, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 38, 59] [] 0 0 (by decide)), (m.poolC true [21, 38, 61] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [21, 38, 62] [] 0 0 (by decide)), (m.poolC true [21, 41, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 41, 55] [] 0 0 (by decide)), (m.poolC true [21, 41, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 41, 61] [] 0 0 (by decide)), (m.poolC true [21, 41, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 42, 47] [] 0 0 (by decide)), (m.poolC true [21, 42, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 42, 59] [] 0 0 (by decide)), (m.poolC true [21, 42, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 42, 62] [] 0 0 (by decide)), (m.poolC true [21, 47, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 47, 59] [] 0 0 (by decide)), (m.poolC true [21, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 47, 62] [] 0 0 (by decide)), (m.poolC true [21, 55, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLLR {f : Assignment} (m : Model f) : RootsRRRLLLR f :=
  ⟨⟨⟨⟨(m.poolC true [21, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [21, 55, 62] [] 0 0 (by decide)), (m.poolC true [21, 59, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 59, 62] [] 0 0 (by decide)), (m.poolC true [21, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 25, 26] [] 0 0 (by decide)), (m.poolC true [22, 25, 28] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 25, 31] [] 0 0 (by decide)), (m.poolC true [22, 25, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 25, 37] [] 0 0 (by decide)), (m.poolC true [22, 25, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 25, 41] [] 0 0 (by decide)), (m.poolC true [22, 25, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 25, 47] [] 0 0 (by decide)), (m.poolC true [22, 25, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [22, 25, 59] [] 0 0 (by decide)), (m.poolC true [22, 25, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 25, 62] [] 0 0 (by decide)), (m.poolC true [22, 26, 28] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 26, 31] [] 0 0 (by decide)), (m.poolC true [22, 26, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 26, 38] [] 0 0 (by decide)), (m.poolC true [22, 26, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 26, 42] [] 0 0 (by decide)), (m.poolC true [22, 26, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 26, 55] [] 0 0 (by decide)), (m.poolC true [22, 26, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 26, 61] [] 0 0 (by decide)), (m.poolC true [22, 26, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 28, 31] [] 0 0 (by decide)), (m.poolC true [22, 28, 35] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨linkRootsRRRLLLL m, linkRootsRRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRL {f : Assignment} (m : Model f) : RootsRRRLLRL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 28, 37] [] 0 0 (by decide)), ⟨(m.poolC true [22, 28, 38] [] 0 0 (by decide)), (m.poolC true [22, 28, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 28, 42] [] 0 0 (by decide)), (m.poolC true [22, 28, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 28, 55] [] 0 0 (by decide)), (m.poolC true [22, 28, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 28, 61] [] 0 0 (by decide)), (m.poolC true [22, 28, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 35] [] 0 0 (by decide)), (m.poolC true [22, 31, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 31, 38] [] 0 0 (by decide)), (m.poolC true [22, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 42] [] 0 0 (by decide)), (m.poolC true [22, 31, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [22, 31, 55] [] 0 0 (by decide)), (m.poolC true [22, 31, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 61] [] 0 0 (by decide)), (m.poolC true [22, 31, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 35, 37] [] 0 0 (by decide)), (m.poolC true [22, 35, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 35, 41] [] 0 0 (by decide)), (m.poolC true [22, 35, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 35, 47] [] 0 0 (by decide)), (m.poolC true [22, 35, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 35, 59] [] 0 0 (by decide)), (m.poolC true [22, 35, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 35, 62] [] 0 0 (by decide)), (m.poolC true [22, 37, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 37, 42] [] 0 0 (by decide)), (m.poolC true [22, 37, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRR {f : Assignment} (m : Model f) : RootsRRRLLRR f :=
  ⟨⟨⟨⟨(m.poolC true [22, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [22, 37, 59] [] 0 0 (by decide)), (m.poolC true [22, 37, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 37, 62] [] 0 0 (by decide)), (m.poolC true [22, 38, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 38, 42] [] 0 0 (by decide)), (m.poolC true [22, 38, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 38, 55] [] 0 0 (by decide)), (m.poolC true [22, 38, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 38, 61] [] 0 0 (by decide)), (m.poolC true [22, 38, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 41, 42] [] 0 0 (by decide)), (m.poolC true [22, 41, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 41, 55] [] 0 0 (by decide)), (m.poolC true [22, 41, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [22, 41, 61] [] 0 0 (by decide)), (m.poolC true [22, 41, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 42, 47] [] 0 0 (by decide)), (m.poolC true [22, 42, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 42, 59] [] 0 0 (by decide)), (m.poolC true [22, 42, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 42, 62] [] 0 0 (by decide)), (m.poolC true [22, 47, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 47, 59] [] 0 0 (by decide)), (m.poolC true [22, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 47, 62] [] 0 0 (by decide)), (m.poolC true [22, 55, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 55, 61] [] 0 0 (by decide)), (m.poolC true [22, 55, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 59, 61] [] 0 0 (by decide)), (m.poolC true [22, 59, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨linkRootsRRRLLRL m, linkRootsRRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRLL {f : Assignment} (m : Model f) : RootsRRRLRLL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 61, 62] [] 0 0 (by decide)), ⟨(m.poolC true [25, 26, 28] [] 0 0 (by decide)), (m.poolC true [25, 26, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 26, 35] [] 0 0 (by decide)), (m.poolC true [25, 26, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 26, 38] [] 0 0 (by decide)), (m.poolC true [25, 26, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 26, 42] [] 0 0 (by decide)), (m.poolC true [25, 26, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 26, 55] [] 0 0 (by decide)), (m.poolC true [25, 26, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 26, 61] [] 0 0 (by decide)), (m.poolC true [25, 26, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 28, 31] [] 0 0 (by decide)), (m.poolC true [25, 28, 35] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [25, 28, 37] [] 0 0 (by decide)), (m.poolC true [25, 28, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 28, 41] [] 0 0 (by decide)), (m.poolC true [25, 28, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 28, 47] [] 0 0 (by decide)), (m.poolC true [25, 28, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 28, 59] [] 0 0 (by decide)), (m.poolC true [25, 28, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 31, 35] [] 0 0 (by decide)), (m.poolC true [25, 31, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 31, 41] [] 0 0 (by decide)), (m.poolC true [25, 31, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 31, 47] [] 0 0 (by decide)), (m.poolC true [25, 31, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 31, 59] [] 0 0 (by decide)), (m.poolC true [25, 31, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRLR {f : Assignment} (m : Model f) : RootsRRRLRLR f :=
  ⟨⟨⟨⟨(m.poolC true [25, 31, 62] [] 0 0 (by decide)), ⟨(m.poolC true [25, 35, 37] [] 0 0 (by decide)), (m.poolC true [25, 35, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 35, 41] [] 0 0 (by decide)), (m.poolC true [25, 35, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 35, 47] [] 0 0 (by decide)), (m.poolC true [25, 35, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 35, 59] [] 0 0 (by decide)), (m.poolC true [25, 35, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 35, 62] [] 0 0 (by decide)), (m.poolC true [25, 37, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 37, 41] [] 0 0 (by decide)), (m.poolC true [25, 37, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 37, 47] [] 0 0 (by decide)), (m.poolC true [25, 37, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [25, 37, 59] [] 0 0 (by decide)), (m.poolC true [25, 37, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 37, 62] [] 0 0 (by decide)), (m.poolC true [25, 38, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 38, 42] [] 0 0 (by decide)), (m.poolC true [25, 38, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 38, 55] [] 0 0 (by decide)), (m.poolC true [25, 38, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 38, 61] [] 0 0 (by decide)), (m.poolC true [25, 38, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 41, 42] [] 0 0 (by decide)), (m.poolC true [25, 41, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 41, 55] [] 0 0 (by decide)), (m.poolC true [25, 41, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 41, 62] [] 0 0 (by decide)), (m.poolC true [25, 42, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨linkRootsRRRLRLL m, linkRootsRRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRL {f : Assignment} (m : Model f) : RootsRRRLRRL f :=
  ⟨⟨⟨⟨(m.poolC true [25, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [25, 42, 59] [] 0 0 (by decide)), (m.poolC true [25, 42, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 42, 62] [] 0 0 (by decide)), (m.poolC true [25, 47, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 47, 59] [] 0 0 (by decide)), (m.poolC true [25, 47, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [25, 47, 62] [] 0 0 (by decide)), (m.poolC true [25, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 55, 61] [] 0 0 (by decide)), (m.poolC true [25, 55, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 59, 61] [] 0 0 (by decide)), (m.poolC true [25, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 61, 62] [] 0 0 (by decide)), (m.poolC true [26, 28, 31] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [26, 28, 35] [] 0 0 (by decide)), (m.poolC true [26, 28, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 28, 41] [] 0 0 (by decide)), (m.poolC true [26, 28, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 28, 47] [] 0 0 (by decide)), (m.poolC true [26, 28, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 28, 59] [] 0 0 (by decide)), (m.poolC true [26, 28, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 28, 62] [] 0 0 (by decide)), (m.poolC true [26, 31, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 31, 37] [] 0 0 (by decide)), (m.poolC true [26, 31, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 31, 41] [] 0 0 (by decide)), (m.poolC true [26, 31, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 31, 47] [] 0 0 (by decide)), (m.poolC true [26, 31, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRR {f : Assignment} (m : Model f) : RootsRRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [26, 31, 59] [] 0 0 (by decide)), (m.poolC true [26, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 31, 62] [] 0 0 (by decide)), (m.poolC true [26, 35, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 35, 38] [] 0 0 (by decide)), (m.poolC true [26, 35, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 35, 42] [] 0 0 (by decide)), (m.poolC true [26, 35, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 35, 55] [] 0 0 (by decide)), (m.poolC true [26, 35, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 35, 61] [] 0 0 (by decide)), (m.poolC true [26, 35, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 37, 38] [] 0 0 (by decide)), (m.poolC true [26, 37, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 37, 42] [] 0 0 (by decide)), (m.poolC true [26, 37, 47] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [26, 37, 55] [] 0 0 (by decide)), (m.poolC true [26, 37, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 37, 61] [] 0 0 (by decide)), (m.poolC true [26, 37, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 38, 41] [] 0 0 (by decide)), (m.poolC true [26, 38, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 38, 47] [] 0 0 (by decide)), (m.poolC true [26, 38, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 38, 59] [] 0 0 (by decide)), (m.poolC true [26, 38, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 38, 62] [] 0 0 (by decide)), (m.poolC true [26, 41, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 41, 47] [] 0 0 (by decide)), (m.poolC true [26, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 41, 59] [] 0 0 (by decide)), (m.poolC true [26, 41, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨linkRootsRRRLRRL m, linkRootsRRRLRRR m⟩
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
theorem linkRootsRRRRLLL {f : Assignment} (m : Model f) : RootsRRRRLLL f :=
  ⟨⟨⟨⟨(m.poolC true [26, 41, 62] [] 0 0 (by decide)), ⟨(m.poolC true [26, 42, 47] [] 0 0 (by decide)), (m.poolC true [26, 42, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 42, 59] [] 0 0 (by decide)), (m.poolC true [26, 42, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 42, 62] [] 0 0 (by decide)), (m.poolC true [26, 47, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 47, 59] [] 0 0 (by decide)), (m.poolC true [26, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 47, 62] [] 0 0 (by decide)), (m.poolC true [26, 55, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 55, 61] [] 0 0 (by decide)), (m.poolC true [26, 55, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 59, 61] [] 0 0 (by decide)), (m.poolC true [26, 59, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [26, 61, 62] [] 0 0 (by decide)), (m.poolC true [28, 31, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 31, 37] [] 0 0 (by decide)), (m.poolC true [28, 31, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 31, 41] [] 0 0 (by decide)), (m.poolC true [28, 31, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 31, 47] [] 0 0 (by decide)), (m.poolC true [28, 31, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [28, 31, 59] [] 0 0 (by decide)), (m.poolC true [28, 31, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 31, 62] [] 0 0 (by decide)), (m.poolC true [28, 35, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 35, 38] [] 0 0 (by decide)), (m.poolC true [28, 35, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 35, 42] [] 0 0 (by decide)), (m.poolC true [28, 35, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLLR {f : Assignment} (m : Model f) : RootsRRRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [28, 35, 55] [] 0 0 (by decide)), ⟨(m.poolC true [28, 35, 59] [] 0 0 (by decide)), (m.poolC true [28, 35, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 35, 62] [] 0 0 (by decide)), (m.poolC true [28, 37, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 37, 41] [] 0 0 (by decide)), (m.poolC true [28, 37, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [28, 37, 47] [] 0 0 (by decide)), (m.poolC true [28, 37, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 37, 59] [] 0 0 (by decide)), (m.poolC true [28, 37, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 37, 62] [] 0 0 (by decide)), (m.poolC true [28, 38, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 38, 47] [] 0 0 (by decide)), (m.poolC true [28, 38, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [28, 38, 59] [] 0 0 (by decide)), (m.poolC true [28, 38, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 41, 47] [] 0 0 (by decide)), (m.poolC true [28, 41, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 41, 59] [] 0 0 (by decide)), (m.poolC true [28, 41, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 41, 62] [] 0 0 (by decide)), (m.poolC true [28, 42, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [28, 42, 55] [] 0 0 (by decide)), (m.poolC true [28, 42, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 42, 62] [] 0 0 (by decide)), (m.poolC true [28, 47, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 47, 59] [] 0 0 (by decide)), (m.poolC true [28, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28, 47, 62] [] 0 0 (by decide)), (m.poolC true [28, 55, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨linkRootsRRRRLLL m, linkRootsRRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRL {f : Assignment} (m : Model f) : RootsRRRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [28, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [28, 55, 62] [] 0 0 (by decide)), (m.poolC true [28, 59, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [28, 59, 62] [] 0 0 (by decide)), (m.poolC true [28, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 35, 37] [] 0 0 (by decide)), (m.poolC true [31, 35, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 35, 41] [] 0 0 (by decide)), (m.poolC true [31, 35, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 35, 47] [] 0 0 (by decide)), (m.poolC true [31, 35, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 35, 59] [] 0 0 (by decide)), (m.poolC true [31, 35, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 35, 62] [] 0 0 (by decide)), (m.poolC true [31, 37, 38] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [31, 37, 41] [] 0 0 (by decide)), (m.poolC true [31, 37, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 37, 47] [] 0 0 (by decide)), (m.poolC true [31, 37, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 37, 59] [] 0 0 (by decide)), (m.poolC true [31, 37, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 37, 62] [] 0 0 (by decide)), (m.poolC true [31, 38, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 38, 42] [] 0 0 (by decide)), (m.poolC true [31, 38, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 38, 55] [] 0 0 (by decide)), (m.poolC true [31, 38, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 38, 61] [] 0 0 (by decide)), (m.poolC true [31, 38, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 41, 42] [] 0 0 (by decide)), (m.poolC true [31, 41, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRR {f : Assignment} (m : Model f) : RootsRRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [31, 41, 55] [] 0 0 (by decide)), (m.poolC true [31, 41, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 41, 61] [] 0 0 (by decide)), (m.poolC true [31, 41, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 42, 47] [] 0 0 (by decide)), (m.poolC true [31, 42, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 42, 59] [] 0 0 (by decide)), (m.poolC true [31, 42, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 42, 62] [] 0 0 (by decide)), (m.poolC true [31, 47, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 47, 59] [] 0 0 (by decide)), (m.poolC true [31, 47, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 47, 62] [] 0 0 (by decide)), (m.poolC true [31, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 55, 61] [] 0 0 (by decide)), (m.poolC true [31, 55, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [31, 59, 61] [] 0 0 (by decide)), (m.poolC true [31, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 61, 62] [] 0 0 (by decide)), (m.poolC true [35, 37, 38] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 37, 41] [] 0 0 (by decide)), (m.poolC true [35, 37, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 37, 47] [] 0 0 (by decide)), (m.poolC true [35, 37, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 37, 59] [] 0 0 (by decide)), (m.poolC true [35, 37, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 37, 62] [] 0 0 (by decide)), (m.poolC true [35, 38, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 38, 42] [] 0 0 (by decide)), (m.poolC true [35, 38, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 38, 55] [] 0 0 (by decide)), (m.poolC true [35, 38, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨linkRootsRRRRLRL m, linkRootsRRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRLL {f : Assignment} (m : Model f) : RootsRRRRRLL f :=
  ⟨⟨⟨⟨(m.poolC true [35, 38, 61] [] 0 0 (by decide)), ⟨(m.poolC true [35, 38, 62] [] 0 0 (by decide)), (m.poolC true [35, 41, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 41, 47] [] 0 0 (by decide)), (m.poolC true [35, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 41, 59] [] 0 0 (by decide)), (m.poolC true [35, 41, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 41, 62] [] 0 0 (by decide)), (m.poolC true [35, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 42, 55] [] 0 0 (by decide)), (m.poolC true [35, 42, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 42, 61] [] 0 0 (by decide)), (m.poolC true [35, 42, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 47, 55] [] 0 0 (by decide)), (m.poolC true [35, 47, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [35, 47, 61] [] 0 0 (by decide)), (m.poolC true [35, 47, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 55, 59] [] 0 0 (by decide)), (m.poolC true [35, 55, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 55, 62] [] 0 0 (by decide)), (m.poolC true [35, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 59, 62] [] 0 0 (by decide)), (m.poolC true [35, 61, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [37, 38, 41] [] 0 0 (by decide)), (m.poolC true [37, 38, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 38, 47] [] 0 0 (by decide)), (m.poolC true [37, 38, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [37, 38, 59] [] 0 0 (by decide)), (m.poolC true [37, 38, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 38, 62] [] 0 0 (by decide)), (m.poolC true [37, 41, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRLR {f : Assignment} (m : Model f) : RootsRRRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [37, 41, 47] [] 0 0 (by decide)), ⟨(m.poolC true [37, 41, 55] [] 0 0 (by decide)), (m.poolC true [37, 41, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [37, 41, 61] [] 0 0 (by decide)), (m.poolC true [37, 41, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 42, 47] [] 0 0 (by decide)), (m.poolC true [37, 42, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [37, 42, 59] [] 0 0 (by decide)), (m.poolC true [37, 42, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 42, 62] [] 0 0 (by decide)), (m.poolC true [37, 47, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [37, 47, 59] [] 0 0 (by decide)), (m.poolC true [37, 47, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 47, 62] [] 0 0 (by decide)), (m.poolC true [37, 55, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [37, 55, 61] [] 0 0 (by decide)), (m.poolC true [37, 55, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 59, 61] [] 0 0 (by decide)), (m.poolC true [37, 59, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [37, 61, 62] [] 0 0 (by decide)), (m.poolC true [38, 41, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 41, 47] [] 0 0 (by decide)), (m.poolC true [38, 41, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [38, 41, 59] [] 0 0 (by decide)), (m.poolC true [38, 41, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 41, 62] [] 0 0 (by decide)), (m.poolC true [38, 42, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [38, 42, 55] [] 0 0 (by decide)), (m.poolC true [38, 42, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 42, 61] [] 0 0 (by decide)), (m.poolC true [38, 42, 62] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨linkRootsRRRRRLL m, linkRootsRRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [38, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [38, 47, 59] [] 0 0 (by decide)), (m.poolC true [38, 47, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [38, 47, 62] [] 0 0 (by decide)), (m.poolC true [38, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 55, 61] [] 0 0 (by decide)), (m.poolC true [38, 55, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [38, 59, 61] [] 0 0 (by decide)), (m.poolC true [38, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [38, 61, 62] [] 0 0 (by decide)), (m.poolC true [41, 42, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [41, 42, 55] [] 0 0 (by decide)), (m.poolC true [41, 42, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [41, 42, 61] [] 0 0 (by decide)), (m.poolC true [41, 42, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [41, 47, 55] [] 0 0 (by decide)), (m.poolC true [41, 47, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [41, 47, 61] [] 0 0 (by decide)), (m.poolC true [41, 47, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [41, 55, 59] [] 0 0 (by decide)), (m.poolC true [41, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [41, 55, 62] [] 0 0 (by decide)), (m.poolC true [41, 59, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [41, 59, 62] [] 0 0 (by decide)), (m.poolC true [41, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [42, 47, 55] [] 0 0 (by decide)), (m.poolC true [42, 47, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [42, 47, 61] [] 0 0 (by decide)), (m.poolC true [42, 47, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [42, 55, 59] [] 0 0 (by decide)), (m.poolC true [42, 55, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.poolC true [42, 55, 62] [] 0 0 (by decide)), (m.poolC true [42, 59, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [42, 59, 62] [] 0 0 (by decide)), (m.poolC true [42, 61, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [47, 55, 59] [] 0 0 (by decide)), (m.poolC true [47, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [47, 55, 62] [] 0 0 (by decide)), (m.poolC true [47, 59, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [47, 59, 62] [] 0 0 (by decide)), (m.poolC true [47, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [55, 59, 61] [] 0 0 (by decide)), (m.poolC true [55, 59, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [55, 61, 62] [] 0 0 (by decide)), (m.poolC true [59, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC false [5] [] 0 0 (by decide)), (m.poolC false [6] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC false [9] [] 0 0 (by decide)), (m.poolC false [10] [] 0 0 (by decide))⟩, ⟨(m.poolC false [15] [] 0 0 (by decide)), (m.poolC false [20] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [24] [] 0 0 (by decide)), (m.poolC false [29] [] 0 0 (by decide))⟩, ⟨(m.poolC false [30] [] 0 0 (by decide)), (m.poolC false [33] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC false [34] [] 0 0 (by decide)), (m.poolC false [39] [] 0 0 (by decide))⟩, ⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [53] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [54] [] 0 0 (by decide)), (m.poolC false [57] [] 0 0 (by decide))⟩, ⟨(m.poolC false [58] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨linkRootsRRRRRRL m, linkRootsRRRRRRR m⟩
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
end Cert112256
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
namespace Packed112256
open Replay
def s0 := Cert112256.trie
theorem start {f : Nat → Bool} (c : Cert112256.Roots f) : Good f s0 := init c
end Packed112256
namespace Packed112256
open Replay
def a0 : List Nat := [1879216128,2555188035206958122131335024644,36243148805,37316890630,39464374279,43759341576,52349276169,37316956170,39464439819,43759407116,39464570893,234555518615963271040208910,28589718409231,151736094461968,327691245096977,362878838411282,50581561643028,156134677909525,156136825393174,437642407940119,437650461003800,32988838858777,94561490014234,94562026885147,376074588753948,446447627898909,340888606314526,393666775060513,15302430758,28187332647,28186021928,47518552105,49666035754,44833214507,62550937644,47518486573,49666363438,47517569071,62551265328,49665052721,62549954610,280497946928769688548937779,248502781775924,389274098110517,424459007135798,389274097193015,530012123402296,424459007070265,389273560322106,530012123336763,424459006152764,530016418435133,530012122419262,125359090339903,266097115566144,547608604741697,25504419910,59868352583,59330891848,67384545353,59329318986,67384610891,59866189900,56644964429,67383955534,54497480783,302264220284761723038928976,213330223075409,213330222813266,494839563456595,556413288878164,494839561883733,556412214612054,486039173894231,556412213039192,213330759749721,279301994811482,213330758176859,279301457416284,494840100655197,494840100393054,560811335454815,494840098820192,490439906398305,490439904825442,560810798059619,490437757341796,560810796486757,27652165734,28725973096,30873456745,3505984024444309669313946652779,62016098412,63089840237,65237323886,63089905775,65237389424,65237520497,63088726130,63087677555,292594584795459331124433012,257314983678069,239720649101430,257312835145847,521231064535160,538824324321401,521229988696187,525629111111805,543222907768958,525628573192319,508027796164737,266112150573186,248517815996547,530027157557380,547621491216517,530027156639878,547619342684295,239722258862216,525630184984713,552019000922251,525629647065228,525629646016653,538825933295759,543223980855440,279308972953746,560818852565139,556420268658836,326421482892980178360176790,394124871142814690421444760,26288072925101709092265624376316062,20041318533635195931961091363705004,3208882039284141689260636278961,16592908796436994695041424682826949242754044085,296222541981125046874837175,440067299581741681996075193,440067299473642096799649979,3621327331611840701,47815924366840888201410,160535408840899,318895152140484,442040454451397,318895152074950,442042602000583,349686847082696,349686309949641,349686309687498,411260035109067,11543875788,44834066638,45907808463,503624917749969,402468237447378,384873902870739,402466088915156,18524246229,19061117142,53425049816,56646275290,455252849823963,450854264344797,516826037850334,33650680691583858905313,36159437876812269129956,4630256798813524198,2446465739432959646180431696105,1079570767099259276810846015728,282916093679866526156787953,21905804651392263586285934392578290,30698534977287810683127,4630195255420915960,304685909243114665285390586,291381820521664366560678140,74445043937909463438844556570116952319,4630248031981867264,105504936193,104967147780,80271085829,34978161647362199851270,108725244168,104431194377,80271020298,298639951835304640101421328,304685466395120916144754963,4305896496074789140,307102875222424809083965717,36454117368043124986136,4630230445700157721,106579595547,87787278620,104430276899,4341995663449788709,302264220284744116625576231,3238567211604133253529505108264,104432111913,307103760846306325154500906,307104351142116683860152619,27260836193214437441341686353760557,2377133842644538224448683610417,9087599107054003612146913492767032,108725178681,2900663446676574522,3208882039284051617268090605884,309518217960349259887186237,36454171411238653432136,2545504570533984608381611708746,34535439789593975918924,36454207455420778877262,298639213893532476998521167,3405066604941152592,20041219535912295698814517962772817,85639795027,307103613092187759883948372,2535607094701117591555760591193,100137079132,27894755987648677482846,2396934838644402884563603525984,43756622177,2456369260485004345150573810018,309522645232970145708020067,299849763242818164593693030,307102580146612414583345511,307102580236684406865367401,107651502442,109798986091,106581102956,4630261197396971885,4630124879161528686,3218789187409045389453518180721,296221362254303218649108851,302264220284744124678639989,36159437885608362152310,2377115704328638459393968705912,34535655962376089702778,2535573241531253212182560936315,2515794008852941277122877493632,2456363213199142577479645958533,309522645683363097551507847,394140366551951794520953226,3605016810178294709234698719629,508027794559374,275666376225461615896695185,2515777082415457099769112367508,278084523048611640372302229,292587500344869952759075222,299849320304737034035728791,307103760882348322218250648,307103760882348313628316057,2535592585820268684139981967770,4449963300269658523,21907369524886172688575244324540830,292586910049059594053423519,307104351286267064898032033,20122368962019108707374782502834597,137583211379384560937506628108309107112,2367224269879125369826830520746,2446450015427320305485302993324,52347146669,503607466267055,292488347259312,3693393733822321073,301301890159027,503605318783412,43756360117,516799457464758,516799994335672,3152761648361836987,3116728452759491006,34535403723392623645120,243014161403552267396878788,200701758545680574599107015,4053690518358987208,4341920894510698953,265993936614647516295762380,265993934939246879039721936,265993936614647516293927379,3693393737043939796,4558146454257275349,4125748104881639894,3693398125158339032,3981632899356561882,4341973672143491547,3693189210432475614,4341920879478313439,4341964876049551840,4053690503326601697,3729431345188311522,3729431330155925987,4053694917479240164,4341925293630951909,290172600617121614513312230,290175256984305821800731111,290176733120148493290574312,37192959956887650308585,304684728507378757650485738,290176733156181688892985835,323269840998892,3260738085034004973,3368828876822745584,3296894428623999475,3368824476091617780,3873355187907400182,4485844744746570232,4593931134191997435,534394328125948,534394330288638,508003902231039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19161428766622380636423878029594149633458583397602480401880987262995383542220760495670674133107307008179068619408269304159731049526272500706959137937213904934627027610163848904024203758990700824917549669298955469310689472280709616016076129842423018214118215005783283703400724615655494347346055033727331371580419232421687780914880796814906946060213872518684010587262254032583234595329617780955448420179445482818290343802240249911156872044682675543184261591212916651143079439963644487304956919570233530158307241594390366823074469279073893340870153388544940518298136896160767448062145794485127759615869723311261550198634839976099018538630259847620086621290866157226560804607618584650345064159744820150490090731949252620321447716631293149501185378447801258357215605031214387734138923610647053285530204392021954673006372129575159617516329149996162384660921432193836115628494820226944996141001692273323540713456579548692960209630128115240023306510276130035181701435180474263272524483150497955724208745183795199069570458940889160321258291689424828698382859193243159601588082345789531769317318642784123303055009888180454738766713299500503316039598647781548834334595093886303785141561376000131459364213417201380733338531252412441612860860429974313566583983725193333303441404723019235308607626467946844005516399265908703811421694864144506567928922859845448689681012247740089503607219671301970031064083691584470609151500097827896466258520276629788490693814843829951094893065824916681915064719155696080191951222422148486727062981847396629830726834110003241148442079166030738623981592566573801668649061450495961935742204103826098367709832435716547608424154440263288195243161593600086344006969165336094730604082771938825697025727038718917201852034907100340785597581107712302994231901524579099912235013012933539213459042456403722485293014802443211711057984892178617025837967528979366670899695953097889630152630252157377925458937064808466805181913614166853530211231841834808427158046473416113506682493684266659827313888814771482874198236620919827181712994529581725545276624899718208799156913808178083218375085109148955837521956597299388199011059896940753437648728430251949452102545323689589010010651784036385208509665671282034136210069631226377677120058541888792582218765838069522972782378110789364615582462430449867154038602087077862717516611355964225550966157044240157183611713890999310550447433530888099731424574423540002937589016639655029840874538349637307404301539201570287791402096753631625051143080669529288640558164453076678517608164221500661692834604944164922022959400778770209913601244422389483488543472049040136750290485341426833906205546912559209568205399634481895362601002162041207993856209996726524974973947902921131332294107932001766258691994908947919234339638750747939892114800494651211265876954323956746622704865553597393967817814095323723597886139806418415104260962619959606924464190771903884091834254626576975385703036911740798553244142003454872921279383191081435993080019886229420428028690182178849896883904137206034975793198460658255477208839029895194112618108483763715658608472249653568812147901422975546902381021452458657881699149090069440469727408254024779293188602008332873682103469721443308854828120654503654775520028314554722831158405724410978880858676846745772970855593460815339298100853795427734403033202137909927685446288210047949417145455634580129465270354272621736549955892055720391721031834440203750078984592339307324182789770006371749857470028810234588516558808366159629082911192841229023675728675029493134121171380906669903775228021886087198509242860526569734309321393684383955172041515142733753759853700079445070543345531004620994378155716903639273599977771292251772365092650621625410301167498333012876624353671073127574161025866856779091390285794611235843165748004743890891566325356785689122987785748645635638961963874663517802330161982456519910079171976607241683295726990065690385243512301686423500213471673386425630040050847799492686942286983249469079413726446920279787282569330276024339534093446011629959457472012173581771207716254714993116141961595351358962874899937774523048383510883621597235220078709894315344560295538855266436900716198596481618788203612667628454663389912840415748888645710381058)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [508006049714688,508006051025410,275666376153390811076235779,256322382447936026869633540,275665195561770093664932357,299845187909774555545866758,299846663649300452309996039,290175256984297025707708936,270830968239023455352918537,31289281083818247852556,278084523048624850617963021,280500454965218425595662864,280500454965218422911308307,280504587540355674968068630,280500454965200830725263897,280500454965218425595728412,18823918379759699298742624736317983,299846663685355637608026656,4053433200155824675,4053521161086046758,2828392515974599208,2864634648582951465,3260861233020670508,4558040888254534189,3333061760885854767,4377901307648348720,3260861233021653555,3260861230336315958,3260968982475838008,3188928996194521658,3188928983309029948,4341920886995423805,304683842955524043387048510,304684728507378749060551231,304677644092840166538744384,304685908990877893190619713,304685023547162355132142146,256315298033415040828838467,217629671805746907238240836,31288920883831537013319,3477168173807964745,3188867416026255947,4341859297431917133,3477168155553436239,258740529235070465108808272,307104351286267056308097617,4594074088151913042,3369094989507138131,3297002195795907157,3333066177186959958,4594219225836098135,4486119640639672920,4594144459045409369,278084522940525249315410522,37488251999247996228189,25680966524044458660446,282916093679888522831794783,307101694630786497338872416,307102580146612405993411169,292587500380898749778039394,3729422531378221667,3729222405498016358,3873550931310350951,3873550913593610856,268412083401720378660721259,4017666094958580333,4161781300484051566,4341925285578871407,4161781307462062704,4594126864711619185,3729426922713846386,4341978070726939251,4594201640092242548,4594179649859687029,4341912083385291382,3729422534062903927,25828054087867130352249,291372523200387456384275068,212792344925436560028373631,175314315360912277386990211,21399682364354142311049,212792344925436564860277388,212792344925331006912107151,3477128595951850128,4053584950208762513,265993936614585940421546644,265993936614647513072702103,247859604923169672389890715,4053730070444380829,4053730081182061215,4053730081181799073,4017666094958908067,4594162033782887077,4594162036467241639,4017683689292108457,4053521163235103404,4341751545292395182,4557924326868652719,3477060403951702705,4341751545293312692,4485866735515996854,4593953126572036793,4485866734979125948,4557924329017709247,4485866735516914370,3477060403413914309,4053521163233530567,4558128841400128201,4593953126573609676,290175256984305836833116877,290175256948268228688745166,270827720603154610675258063,270827720639183407694222032,4053664115045962449,3476915267879047892,4558067276533600981,4558067284586664662,4053664118804058839,4558067282976051928,4486115245277844185,233349839963717759759586012,3477190176120115933,4558067280828568286,16592908769187009267184220161200627958537655007,516799996498657,552017923085026,516824961061603,4594188445952709348,4594188437362774757,4233838894521979622,305895129814099977800422121,3621087635929436908,52347212525,3621087635929502448,278083342348904531904107249,301302427095794,367273124762355,3621070041059037942,3621087633245082359,26287993595374815492394086643667705,3621195388069024507,3621195390216508157,3621195385384604415,508019203052288,3873537719454077697,4341711962336924419,4594201647608435460,4341986866819961605,4341986858230027014,3729426922714174216,4593953124424553225,3188933394777314059,4341859297432834829,512434430743310,275666376225448405114163983,33650680691549230732048,503620620915473,512433893806866,4341973663553557267,503607467578133,4558190441165099798,4341982442734228248,4341925292557210393,291385362854944276962906908,4558172842536342301,4341982442735145759,534393791255329,534419294851874,2317701835113008633792989369125,4341964874975810342,4197796880008614696,3621195390216835882,3621195390216442668,4053681707233579821,4053694916405498670,4197796875176383280,4197796877860803378,301301888586547,4486097632957829941,3152887005572305719,192241932842404528985183035,268404998987265353118618430,256318839880334787100676927,256318839808277193062748992,299849320268703838433317697,232141209364160486941004610,340888065282883,340888066265924,4558054086689035077,4558194806729085767,4557897938589586250,4558023296068490059,4558128836031419213,4557924329016136528,4558054082394067793,4558194812097794899,2828601430700462934,212796772684406630702879577,362874539742042,4485992079841563484,292586909724699240042206047,4486058072819372896,4486080063051928417,4594219241942225762,4486058067988517731,4486115253867778916,4558190440091751269,4594219237110715238,301056769555976500584158057,4053712508591805290,4486080066810024811,4594219234426033004,3873559705123820398,4594179641269752687,4594201631502308208,340885918520177,446439034786674,4594223606434042740,4594228033203737461,232137076861098428086621047,4053725672397869945,4053725683135550331,268404997347889115373736831,268404998987199379736597378,268404998987265350434263941,272041073154819615009837961,272041074794217842450404236,272041074794217842451977103,272041074794217840302920594,4053589348255273875,4053589351476499348,272040778006914435657012120,26859576395983512802202,282919045158821555146265501,256315298033415040828838814,27452034061706705114017,304683990241052712797606820,2828392515974599590,299849318250862474737357738,2456365629278525252783559021486,307101104046552218368283569,2456365631641384044424922272690,272041074524001864809747381,302264220284744116085527478,308309291834298509080171449,307102580074499844158723002,2505838488345778483785787413439,291381378322215349620380612,26860585202300043793352,17414843430244222374860,18012958756416059789075201860965328,2396934838644402884563599299537,302264220284744116084544466,282922587906628354806715348,282922587906628354269844438,2515777082415402885044937167831,2466248599331271896995387708377,37635519722441945355229,31289353141412285780960,37488252045436074529763,21906735620992155272814413369283557,31584537112783328842730,2297837972314625583589189293036,26123688377415978259441,17363644304575729477540725461390322,256320905050845758934520822,11062481896833549585119038337677940299769713663]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 568286065168772605970279608084087487028003225166570750344455424485264937526338235934198756164080625487593985642959244064993140213848177053582073363548292432381429638377521632054530293628283807297621920252672221876609338006030199965759691342856541704654189036359988159416766116487303815114205192832869915501194809525786918995001210745597982857563156700595059508539442741009257518560812304366315318364872692814794147898208107812094337060824757162431245875413069102706609153936261818675059713360161701174576427647397551909800424421201260398937738101850037961465215436076523425671623048382547184209528934344693806294101517146819287764677950789515450728662013430847870828215548930568175969547491638730073247456970806799404943223088210123538637764490595389832365566750851228735212794266847801963638302288467409462285205319766173270318245451911042426818818544857800991332514712254610194967365306140837542514854198693001634882468739154801775140986457947347066716779628869709211283920768589682074325046488361744649334780619718721171080058260102403804194285552009813320110016522044144707368055624110001447094463076142120461158197726939671462416554787384543115134960908532163051228844794550392685863135531568572213905222726872136853851826008775255435858262497072072689320597092623664027929087254184493599166265729234775650112512954765494782666012750147238213614055974090741527074753392725817701269696485350146707022548930256167433081558895889174111658393095116352135814825054808102709097337618953811366260304550610535594182767313830075961943470508879289507796880405978839324019541377374221081634587527591189117049389552514735765908095329246666278067218213664108829925537248249609370903107272714062317994843843981066040394180344785776065324407463062830336136013805890036463976874429808101065987288284182010640756132371692559456288707591494359076158862055289285850098554447009817059736263642482246154756371026604141120366895603966639927133105992573805945032918349858846988588450521719595949666197246407129931701357205272296107017740012255058039604140000758924629582217669024228641949700666846231618736991499070524354803686856735397490582866123592009200002427781024694439226981002876457127781885471513014564162631600457153486563824308690527809736011921671603617813635288624599171699323655745745219029182142467937646785394805252501543213595966732950173787002905061074502160453453658749079610930210649467813520562731820862946266885093742043383729014323326318920349622481624622525050388388036001970324609758808149079194345566286300146508044718614740682473641340690467583775714581945782524704501546824548403838498028607509635300673042413845944518098487518506783571236618494071735142173169063566602994209404895731602439005453452728076797286358945603106081786745918363850386869933759026072557843209337163554028846301255909985580013828774548783578996760883932635330431534700278439001746180249159497456362281567025809782609464701773696308525091962324898212620416067181261758112231258702570907035113928513780630857066613089274603608892151057055643346920447373378808110954713161273993834300788833597061058207923192300858794291965125541455681830548367685789207809875626806241156211268539646125582010306035197653353800190017687960126217590136031381221823776897665520532010966590667605729197686893310586970272520581833429277938767452070773421891678880337756017010209028277982176809809749521564558440540905044326083786804661012897985168628746495093164446613743704681574920656644739235037329569596379767366378116083849786302160573098269922170483361754532049155642073691744612247674843908206092736642057221041400513160730935465740883018697647173649098554170249195938313026474067652240383429849900578573502170344214364657858495464349173195076911062962001782903967023647656497766587059233997268563981391276130018255182378313318587628698644824107082634599345717774334)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [307103760666140329962509319,370281114184524630831043679168581542784565176577344879879783060541,18661936437775030487178290827400254,16795865605627152950091580467188799,77468151201252196471566634821453424362532857418837,9590365897122530890171883113584002784400479321,17201503903854231480705789155742841,2495977291504579616255553967243,37488107866465586582671,2218637618635626939054375310582,88065822311212802699703118262223626470429325399349,5198799623296270282730922214295000002599079217011116905833,1121703619749585810274587669723806037415277,15578594079030976483306558835823983,444903593119983967995958668,44998973580431531257190654375412247071172904775491563024717229,5493098642308758786384844084752734273041881685345972950480,2858095007343829033201859788892272144956130470970773544633397768787454,18012830000980419438271218313565695]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 672006451144874974095966575763713305171690556168524635721088811734976636134735075505379076945994626990437022618177261961652590099567622626724047914319714467479793320641408905440616225753879379791048996236839163412615416042907218393141039985549220824952820958633733389862424457067277814763360012983290032239008209474299019972536645627203716394685600911545956908332395654836774949498949435018403858857572748414366290634404660669094625983820393280997944444276369800811561811290064844020771068536432146859151192700401247793508399398937803664092837251746585255114302032442307314102551089671679513426515266178769625013659262595978998719595705837361352412666683448557441377359106865029050423679842326906763006361571085676610229170327496771126197813331987852956288019509589280521800933084901492211903314483462077710755778202678201821732340545609853677205630651081056046094134300773805289020329781306576539533694694500396852257039186124781206774545206677796563170147277606743440364149094958895536689992773651257732027440321866489802365960378836080175283631236012727500951198188162300440429196638361248192252400734403140761529089900175568697090373850500541430525101737581315061577047966125851061691695719246267643264712853677179081422161449621111506806429725878423873496289090240657531637355540224306214684699356439542971379550481015666261349594801312429944044887087067748631856920368461632828253927428605728529621983222983965509257824354777218718295871118715431808849540769081164794142417322749123265613826803596902511585545281158153874511331328548547021029283389269968969390906274021979761906029831376354278021509831799693026438468406299582136043211804241976127854902666666174331575036573164931976523556138265978399318596145209911418542295793348416492268935157505208153916783719864781126359023393653784368306297566327674798407754713803726230298752309854825374593153014109124976580893645531069685467891150532297814436185982980078042773709541576828633585110377270426113077341185868396476395251047743676968984047743827193017373861092771750880842416241346956979614401759614210559962289428140889392004087993051201899538984089900571775020364857015885946794562127297962545592666830264086548793831721168801681869823875314361777250704469317046783160547297328327648844535049783314252590863149181120856318884726780839817181142584937282075951747215699450375858345437044986020290011847650708476717524659036090751872755245954012916449934044348346116622705753904930795962950894723427862087439463572078873159387887143626810310249950164630230796551365804978140358139491151358017995449728610651407836794503880909082647940027297794185377087105616494770228186682614789360550079095398239964484059370391413095092911163366755275567583322851464263715005872439130632957428569526457076052776185637363025730591139688383884769483405285764352417272258482330770786135094456992967637260778572934531805329215580176949882933809119876718027562117719278570)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [291384920655607424170366507,29663967930132247778996,275666376153390793894794959,42588566514043045397862802612691792691025039746856628890539877,3228670945582637651057015756646,2525690273841113098646178961322,42588934372843269300943495577046450566483953739493452380805077,37488107917051711395799,2505892905652355643640957573080,2858083486200163004390097031716453465339687467273673572666438314268642,28051730496242442562152379782269688988687203838065450391143323259994806270,16552347920438369073381675868002303]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 32543249703324938542861682909936349042583268219404440956906939481515260372600314522129685840986442143485834914461500497848581483669923711006759004445967100715443467771858925023320869433949650873285447025388067678178918748750246980979009440653441358024562468647611023911390197348047258584471312305025434756433750821262348024921166636546909639561834128656883985625258494466763693938001732364751363074934293421078857389979170223124391801434299449597489273025321933776002593615787555753333553859276762704753176504330046518223787273525442227177393710589955507682859103585995925864454064799839636696640433736501077966608239239968163632506925224818758864822926713994439016270723764697183844983183615761038185677906886375214479896488107763619119332320801930833165525794298734164465883453731670649899035812890630964513455374232870061569940854400564124287072958367274673148024552368323545445687914341681605677761403271381572830666222218811100451025835557376865045419254154413498123284135384226392799928521860768813760490032081865978053956457716135846531364754230480634962034452012658897375492029756114991362831980385394977753661868600818476452676490343706620516212521267200822859046933807673379203920254598833758950137741678769011705864456816211017452290435615584928004068969894870982452433608703066260668307342649517132027970459136518775483203713964732629063298640631394996881150293265926180036224903011966944882572438603909660353505393628975352651818053582575093819474256347348150992010779634135301930502470355765914571645863660793639844473580197284696184176997581830346017671198850577319794612090522882577708746643623832033224315384976062369726761434156336813309537597992949969888916806322936117182883713016914838897163084445173989720951499831682642051971982877553291119110914891486858595468637012070974016443582736249047267597347071673016759756375623442503216903609051071696312903195998656392123600905472224877224679340674669599918344067886613903862280860894172652801199105037703884479959851349594641231452329356479837471649515505676473169102133853521333020996163582920115903870156044479356282363262334467413724105259117942611712624369534782814299158460349309688410271241586314073702816186937001156837603302488054394461429297676309661879683412021787178501585687528414025809051276528246425936700601824751810428064149512633482408151055602428460935658802658008836404759500177032348513122541052127278049138599117686510822117808183124732248803929747167975631575621902582220415284935313931778533975431102287775190712113165469626526128953051736845294779510137591775610991352707868775163686648529744728845419851482466383392994933825210031011551159248067137716546592800803343433189803203366898861895139169338803610607165321093649836471107316028793202102192794969234313834514921040202495975792932639412291289794015777446664415700762060800802450899479402053179383993104127195205772453281135782855532407050035296911225403260131746852343408749156482296680)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2218620686590602460386940295267,51025481704846237518647465229599726254460208955982889454311561,394122952681431024628635788,304684728507325957470034063,2258258954037486131456525342864,391706724409723447711013012,87251327125,66467972062519014142640450392861907098,250271111422829937855797412,106579531941,66467972062519014143234943136397957289,2218572328376938024126389033142,2674044790368285033117981546697,2674044790368339082910579988737,272038860914713019663554824,292593994463545386056620298,1350401287029431150539848283861710100928779,634624576565241194599059036714627801051306423111555379,34535655966783263021364,2377127797719679873138743449910,3278875628845799738,299844891248475158744799550,268409131148009856605591871,305891440501314025391954243,183776205424139342164138309,20284608451156115743831484286376262,34535655966774136215879,104431851849,256314707088897192938314058,35716752074232295921996,33650680691566412175693,29665553214793268238671,3931835397958480483879245388112,105507101009,258729016989354676777982290,360275538129065881878468947,304680594346789697866570071,29665553197201082194264,299849025048558531883604314,2050276550936630888902439639400,2297839181092871245626539841900,33945864629959084153199,35716247600687834798448,33945720501559152023921,33650680682753137711474,33945864629941367413107,33650536567582243297653,33650680682770319153526,33650680691584665786743,31289353326147420690808,35716175543093796870521,35716247605085881309562,34536448472746414381435,36600466183173072034172,394122509959573255598840189,394124871286929878497302910,360275537912893099764685183,360275538129070279924980096,391709233311052451495188865,391706724319651455163308418,391706724463766643239164291,2377122958768657448376967076228,391709233311041457186052485,440065528586136245032622470,256315298033415023648971143,394124871286943072637393288,234555518111511727819856265,360275980941026429780859274,360275538219168660751620491,19635571297892552369090491870321036,5640224203098434222964520054699385292466007081551548291470,640612711963224205802994786247496749047111915892283791,3852549196378036650225617213841,105505790354,3931777358892300987819161164180,360287492537995155902798231,634624576565241194599546210685928012463169124862171567,327634540783298112047618480,243011505450723412666816948,2396930000578139533629127924150,42588934399774358455545800051249189681648015264299710308030908,2377127798014863833506080299453,147560859503678466589756906418345515456,2674044785940706134471613815234,5263400587105113069183563031273378853870344657,863806212079274437908462292459754198851121108598070395223113997568019237956785978197672139263]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 207863279739642383828222136399812350084018619762689431947481473856551613409076833580975182866761077495660555949832396280553567106151151783445751441043079913042851153961500825444627263978026406627167985968225015119167708198357437576470828701541526082640168171671924581038453660646914094544372410274283703923062434197865279612812416783084671817120481843717368346670151480702932115370772420069530195600124957549962721324719674366818137779775998741498946471407632743776678411483162031215231555345798887580842590420791026765455935140463791210981277340690899581816928226930906661834757486237760340339010769202264903902432594920278017832535978693002079819200555320710432807323290649758606064506669240758790382413356050284649672246835119383618490724966513828274365872556027831618560009544217524622076556585252922301550593713044990915675446057241324718891729898419127123121108397058013724722675277928127176742027065807242720058145388254952698733621236131162377563748764468148548046963993764376226454717122455241447898775961309350237780944277977366840716114604213348784811079246954091816686348709314288629913991765235529148251571653305353661437478659392654000541237503895022456714451513079284981848813114630902013124861026595149343119062259817484787517595890734589910661624294838201161219036992194172635240437720303107473873435916250755198474677486373394397938987611464869957069938798935531703407835065289824709811532025188402942210486484628870282881126092958722176862964876989508089408656379605844390829194474634118266539700540937024190469622875313607594543712203898830718107696980440069153981608927715410545996783152363616259004391701352032548361479203563462776286246805505363440544323039275851148796083869822314241735169663831648015250233752160901669636287118393652411077521307389359132263026388552149744844360034101491059671902119208378992127786500897500924734390782911599832138630022481943142004172097795031830877840679037983299970913041870327056564494819236949435183705872444100621755200556834299162872177854921837288784917194339548470955029428141067709619973894381833278361256165452973243592305171766230972287722625079963702507927091575282387013959169678964356752171653204641566876620756752996457153658736471757069263087719412886220045053349633067152510304522904597203929150129117101541179554142452749187708232015683743261333431435365865452453453770576899681859213589291455563741903760371774270774450671258491149916852685521036864121076725953801947290638703770221807978968627548443207992329407514389299841209741148044595786219186538952624085777619218743745775164123294217883298877143188731019488331363902233040497074839115980089336282992736300734331057140895132623064283738827439339197559422441787307833297609354231334556372414963759114355846858888626724238991063676601890768812633380787570084597328278572398952583526144051510956262212194652626016636741917625601010108440864849162811243592610625300159186094100962956196902851669202954703935975985542138391605168116064857687068137701634969626107530107466344076763518481236445809536549712268976197526235283254478746316147939474453181857486308922547955265325056593893681678062104064385478034909578555237310469067215864592390034152822032384844526826818421)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [634624576565241194599059026811107486768264223918561811,160855411348933461091472473920758159892,307101694630786498144180761,2317701836883283575318172408346,30402540335996830358047,30403837372683606235681,3332923222420757030,2297835554463022383109604252200,23465393441438588967466,990449964898686698221354785326,21905626349337586080967449326590517,31289281066226061810230,275663718344878794726775351,25800502722299418767114894823889465,25800502722299418695039708599917115,360287492537995155902732977,21905457973776207596241087218522899,168830942078132069325498482979521403676,17120560321751810644781,35713977500574698576714,77468775774564254330599138240118627912342821051231,3931780985669759838304828857189,1121687667552946309010906335707267584138086,391709233311030461262338919,2684006339269843879658399931240,30402360174406662429546,394122952825566003913530221,2674026653972053442684881410927,308309292104514486720830320,8844180452230593774499382180322162,31584645370707864918899,31289353326143125724020,17415708226930626599799,2040335554512758104694913440633,211366886148364258593139290690909313917,2683933799292637670720843946879,282914321603260824419638144,2674048419359407176060294601601,307102580074502018217417602,282914322143798335504718723,20122527442527377129736926604434308,640612711963224205802994786247496749047111915892284293,299832494712180861107575688,8843903137945463046453233015004045,360275538219137874426043278,19473331854706387846865544234867601,250271111566945123247299475,299849320016436271959710612,88431108642789973425233595070168229144878744017815,256309393940243802602740633,1197930193171867273683174385377368403778460,409771013431824690111843542750192887956202702079871460833684265934,6228756368320721247760926096369249568411326861305119906775,11330085398020060621704316820428838145458871264,15421779786578656236062651310531157428974490277761701310873426420069155236434684582909,20203399492688529821521935562447871]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 400105240845379457473862865856844147428033947592766802327237474132477575480443559702252675686414710780944220811052819745640578674653695260872276092885996823331583384862784115652976897257731708429017656303513200350459862467434304872982203922675165888782945880654272535104896972013259798027708763535042941205084496186449890716555036019346233268318814458818513354469708072817695868642444532483134556996216238202614047928736365721190166960647474533572656026835283811532932061334971475143104624903936946310278653160711246765419232368380062805270543896175865329304376177954537161874015642921231278288870177767151604153778532575162635053209261890806113219503502007324640882965140274322886452007037257885683107920614250085357051893272038928493808156221021868090579908681480443594367142125465715942116962345865476126026279950690674967973093013579293037913422029842423169032805673663685451738313633661549779899361305596925134755767811378673413104893123976310913513470411855355986998063741215224707749992882170127560997839524654260620614437122132150343156661717437156709012059469680337522677174859344147753963228772326906322426506381212018675102272159767213926869629913500460205315428254873936768119587145051158103969744547683109994926313488194566368025792641883899581607367455524843765678246467105230047202061805424508577402693604927971479172594045089234061776359189472267262315937084114254159502969354982483865225604491393844607240639139163490080927680902872532907354943699674103275373681673108923999421127388643376627793166471267731265118764404872222127730491194736897903373859267095294601976135357034401215349126814822962642273244593361906577353159563628199655335047620573831488746158165452538933350538010022857106291379264304156045764060536492860515249073181956535097068869885614774889682902280416368421692594971178762771169611912003760319229190509120707633037717902737329994195480431723499990790193898447100461446091474620927387619780868949424093762344719411974013148730520528322550510669594476594223246335458271220514850543295720543989519356756485722221924750936322198362516835031454042527713374687531153251030005032609767948276429593774993986115931289336714457137891298380432063359574114029680033909323823073069770396810303999470363772546098923983094237875178499981679128314937763608902826413593837942003586210375806285190715105971989463233878860570117556983441675767677317356361509666696765303692786309470580543961985480243262786920578210077080204758038284572719666180301302313813617821075572798817420868073416722091522180928500343758189556307069320371219162568173858598565236643016402396455670193944238665989019006048314657821476378024554627095112077068759631416132920907484002849514311555418549097641450497055581818200713776334221796787516050229233218162997814613144817822256733696418970074784246328407449067784682190336817966114601289768052591465691853710254700286152232469412670820891501478187474948690657323159128304799268031746827810909654442523149650683080315856506399852931945609657270556705408449580980345350190440149736894583073268858431930634887844)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20690524055205548216562161987296273,280500455127348012181003479,9736715437699587233622285082598734,6106096857191828338749516772854101651202314994423068794192,3621322933834128722,30254624028460604366164,19635670337933909090837194722647388,304684728507325955321240925,37488252032241934998879,673537420848982119637063166329802346046366899946036655,258739642169810556803325364,37488107917043121462710,272025725121474512859766210,5517618551594415465605378652442987885104221925388384116215,1981945413581990918590348068314617439460860,73123675145121287594616224677547062580779860786108229111455231]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 53842778777054622891545615984201509308180838639536271713952824578548912024578527634106784267126158573539440962540724652355781604192656708779196959787274828260875511154522608616070339269130762468446486087422772796715191090200180292593210692958956910499169871431743936972559995345112830767521781313053903111684048140255895985468838863278083046785606021296475248770806252884329200811337867490958143371539573817477058769371813394032907763894834452285890807914505224537627496069000516755503856840405599203790359588322765552424763871725762213240455926092294486372688636790996991043744439643410649609936690816255971145691277498302928858973286485713961103672981030036629471128407183228646062826324094173873252724167558149030031901373296423847064291568904103533257366012027566075437770052042130169180340027893471425312875444928784135959598093859794861337160588438287628098372688757963049171310173874334539417505584615040878379846871934822335913770236042815984102174991241671623230339650077214619590222911527888875234362930301602210684592130251725345923693940985412837379302748462096250863126503094444105643582559721516811298738961800137612328143946597093149705540049193733856384187693583407141259999607627634068025289047215542843863782030273691922100124038903700237767953575431953283699294476603912355152029575164307062282097131704151532475518425354743062324938120791770821919795702890781530645584446069173428460284505095204886095562097658219814127267356233994808564550205634682385992847342444424377373955935484687332609344239304841629229020085164815504339185034210536814029824259173553156040449713090500899607283820694022488358523287546736639993689623761316570994105893032730480565344408618043663524399028379068006753329801121959796799606940169338610940454853523227151839025069768445791040840744611580430065568122378973993680381698179391669555821072243948546460132792723530406675122337779604090484646319607199694941843846904577629430662154368419533641718978512595020806479006501555950866764871782509420539288468566230478680288308451360099130182321961760746084051829379131403793118424065013853047240667797637979245078940062442330592859016515366462207343696120040787214552734495305041911870853973946166359195143607132232876475376083676738008100610547476693733997430162389362362715949643981071082160625719487771023365297644168644033197619221825072815296624548341532172381422550527683715689786944194142719830427188739112656088977018178175770711213918930284294481334546741571529502382345083745688577921453664860782083876879287861581179909380166489544796703634934481068433428848305020175082935841421007804814599372640996512382158491861533489702048805338121154607248770118428686814937431918676768667315261432317217207229869884974688366955509157598874388199891139425446528544067398860243083494309668371528065768276303627900451605954196880018999030707791283875848299431591753352248827786629603330130944397011957013794483334793077470064324008137747982766892207942059090488690536016117807575400484171615834640)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [307101104046552232865046031,233349839945703361250106931,17414807390452087135819,82218923443472615861774744101587075784245634309778,268409131148009853921238675,168830617401085817800975175901425245847,304684727966682880918494872,256315298033349050803822233,634604477929242919154528409373482789225927231096135322,3350933222883729056,634604477215575496718702298648774850157713891889946274,1852090082311834597737806339748,20365579567950121176492484917173927,124293608927390095938800409516607708841,27451998094500591902378,2297841599091579984717774724781,282914321963676354066390703,281713364957339984230620851,634604478063047390345712148222697098861817400132017844,97933470382513486427496127,17414807379454823374528,26287993586909383095893700479721158,23413473773019262223547576058235261085732830531253130467491129556239556298,376863132560955958013147832311522088583823614705956606650131848920,686051792120218739563560702804630717013721,304682957223410988914187995,10794715051468742083948718160133958038452608735,3711405942435421921,18986385628099578112956569034923748,32617572680949893144294,2050220936216677781874330279657,20609305280264143441695914628456171,2515797635629499359295162523377,2376977869223001172812656778996,2674026653971873300899346849525,35421766215062684901111,2515764985334400138399881633544,217136010478153165561563980825904621613282843496387839841164136962976494558987,290176732111148645531655948,45200331339316785457181065258377629943553043290153214011678477,2377058880978968320255535881999,213996105152261222170959633,2377115703148857491006456012568,42588198721099548781704144750382831622909918034798741660540796,290176732111131045829681024,9902728796344086733709243884720802904635056003,1383067062754017478240490764263775656910731,299849025048697070887608209,748374346418790440901773831857129970890903880790450068,20528195453734134457544023907639189,6204242431824026337227144568960707433857946403753990037402,51226667779326275861614407523244369654336235335852850573385627,191800195904204535530295092422702029979872501982390695760103059122108789858253,2377115703148317059052781182930,307102580146559614402895827,230706941765063279241511494034081050029224539628992689417314137383504030638079]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1841921278447426918565464674883077036138205994133088620809981077842201329902244317635270207937721478315012661219764641289144700366495189745155763699309040449708350927723832921566599336685100733494373566753566147023568323585935617425693318864560095825273605897503901335844827254446221961740626023547479196760120985427527284264857734591957227169603038510056674806009351893442206971009733711907357585689475189103445305251390562534882975821165016949023883840909916627688568170998251807236224635751287078513331754525335029163601346991283282523439694119029223116305174325848363900756741531321208609079882993480849429852632021730942127686098803734827045442464968946030384984821740066214838899840402474880483916233112760150977521496256793293221583121477815697482072053941124281494540739449603047140054321904144436020758167972522708924892973459819711901490765454718186827799066133105436107830149796185953251752823971124109236257900790637644291785130394861372757682562836881050085712503543156185689239642643357208168650399915644516620059596841348317447711983660970105162252258390304769357213888331491614926118196393741630435570939720806871637223670204386430599846579634544849216242127373229377365736423914076299664260490574417311919035585186314071703045966058510577435022777073380580796083414216243266735001918604635053353029600044259447446208828077187364707561389305247986585388005543224495257593205572753285753883650928081090656377726886312090459942907653973927278773440526650005950841652970541540485239616283033392669619452154404612034442610649424984063848060410784061671149945029137461242759809357030007877168704549826875585581586669238796687543832482385855482064972320596188932193908042977864304549470660222177536830859808972715746705563464325270083561961972138966538875576672766003083225952131804509962798238918480432996590449768378181391046430311548052391866823381224918218387406949887303360210679435985172239581364988467326727623525523907907100639209141456936676078160272017850334233609219448646713601966759662575063708442216089468530881587978814130167513972026785756757589470462780277945597712973821115732121952122235996780423340915461033843005717121543912517166066379140544114671592764469547755779839949334939574472990669265496630181894933760050361760537052994201533132695072573904690979899428889834127055233669074388497413377753534326887631213138454835447657187988625967219061866621415691446589881720301812066855577654626374057837719389182736574873441277697821823397747761559600458959711793600737709576960305434780400189704740502405278710144944663238570630174096561921260030841349399677811416438659780313534445837709137657079978364486392688240212921202896029469760497031347951182917612287691545766070814373609567036046653656721026505986295051509102520894452308708176926053788333996409936637482035818007619428977401500766803204115291691288296333982226831644086038155840610355688764016702657621421573659532239066720839308146939263296784478071685653939211650631636204960333008416075982056956180380456516927971849580772030679045344478345323844)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5198754718657437363897507120666441423208066229203886317742,45200576553569100765666848476307706680037160409689512628101295,5517618551594906125557217951912554989477404650645792137394,35716247336779273347320,19473133711751565618542203965448516,159525371799234177678823987391312077127,15578594058479089975905275336958342,1753133474105413019931912446410,6253216420345943905061516015239790154480827907800075510267,183766760691173602873713148,198731918154454708985938714133480776191]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5950581657385239114068919125005552372197273547608742349575522001340634364319961858635631388928871892015903092370838524277093889244891252499765113690198556263641400390279148199520982503340624147779458488923139877840831216543063503035358027588489269344936160764727093929307656531782698057218804904900080512652911902635380283298509181044344350723434026044155142738057838522215092911660270449799471968586838300112882999195457415345321188515278364634466785029056596607343778957991370693515647215549423687335939789555764388942051519381538332876733087487028618918532219073774375620857449231033530370847134784137476858681799396577173236528142974259720763718603023712468547655004627960423115830517656824693855593369199950415067147321611383885911379476360171057772565554955161830043871555370596419852811124240247509931401470745213011104946566679463548256808021708042185040814773362532700660480763528094997793953161720333970504329572159029833699761943640058204883409278531394481253799125061904150854391575291174629235819353466479808209734800883576760780543991248362986691941317368605058681105832494909892678112138240899664931183379157922562050345596379113851478023641620275428969322922538713215578617494358971267203340589608756510642859008083200627130815831259914476864816673191138256734113382294477141918808606769214086131151695397408817254521671089009737486080879292066019357288261732414690260151614813445294837647946714915449026376274265464308580977772461166134093401209607264892111509605546513470954867985986226827741554202587068408151972734888856037936595842819457324192262735620201663930210257236325529912778986608188534725918810263103096575803370981940097575187577689364339595858491827251338459946347432168788049620170721176070331764795896310639969959668954086796054370234902267086380451634001056039535031223446103263583359686105377882041827882416544709395838061640377241763220449989662873826368465548272009552912701534676898606936238820869375471800009403054854999718200362412266857189436361642334869258671368368202339305768581209921525875535196868310038662795564154750343800571703256614086019201241961719567334610810701160073827860757407132658168335031738047221794288335628468379261564804064979266529475904244211334023191520088779397747030000043027782458070873354367191207473285761937719108048801421035652959815310405330242438147834579106802165137104654971753641397152711092429636654756526851135765065746864823595280732781587788181609655209714235912926932402690416562717750959951968847174741339414331299089333984863047090664701874427750825300132036936613274228174430286710000644780214996060315548564734572203044631069047437089783196952459893805121773298753479660520479957043730257127420342309590957907736393461180149068514430685947597643012479433583038307253802560576875375786310008671092700861567965177121372400848758211534862693905615682)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [634613613117362959460144466528685316372289290978632362,50021145469081235230971905732308402532417259653116482749375150,28051932717240233303006806867584792946792900264680946313649243528811160253,394963682666981268443697602601256249667645275865135048180667687804,1778758294194323694180906388888801893920998224088664416801299420988422073348432895]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 915418170440572809764598414829671447036781450936332535836597521946476152939183906564651564695766351915664582613468575094902567931126457305152705501079208869725823667241177927885980613621150237528365908513273040616571450465351210744157561025736827764578543956502274318824842814550776023750226092795608273744156962051207773591151397915663760504686710757534385589503573225835661394338663005938839808200205956755005088002452907248847227173288391030659894692809500288397668412874175107016868647691534481007200267706319421726776660766805417705212939637393097887748257421137486230712916028065817330313713211201625501465588957257405933881371857334797390109903955107890591417763510029816101809776440779150745380081348942311084043653972512841113871833519929043092040627110925726286480967106062002988498984299795186336304851262756715759166805107378840115343632580356781018852670805450928798609721025606966613903989552710879095566755709772739924720407468885645821749186227810469664968013784185267844205776939373198098858122163985576870843609043617517567837173156168558745618044466877237469902608579055604056696730327102672670651106430613236789012071350822250783984507729370185265778393128846343221321851570465038168818436897888836533156639210839602589536436509533221650646202961904092428278483463557126179798763997037260223849245179060693883032636666289191449418647261502246254388183253316434933635545511037724236366102553768589486014139793769843114050653172509753494633063749504636947815433931521001813888333106924041312245687511700665962859375839790643498453968707389513077987976022451129471370478569879224966536196454079026229384700941958731500782925085239503428190705745193053790965383524573338104595602848788276207079595791439601754831878519761079501138149469500655479276360688031082361387654164072341803345546591681946956656942466656853010424492820091818082988780903927254123181005339686914019102700260863551556741057051782727452220591861537914040642727921284339319316835185021759057428697154817627908733527364296099619856074877804953485844948028647233225397848556778691558253080374736004678829138822431988437465517777891636573789705302100859446358409092222039278084601427572730807603836454559012471518464722752833810691645369333157000382220155073696506627383812852957237847101823565896009607918544157447090400637567962984528408501796429280226441788558601709238397779156330742193591929293070632506238586838179055843246814801638363226456353886105556426412697633087904140524971451572865810390482900404704396178358182413785325996309067515236934377129163817485987304426518298730531869058935130703730378388693656758556457719848320498997717495937491827565180925586606553835553664739383792839651006336165717460606086718013320909495889811890801994490596435212675570137517741145193177029829762198598322750275212782994282255917885742072517160234987734336693027249412817537738720022024)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25976168533979910612032,270825359545890798372889679,37044791258640185533813,5885417481402719451563221238458351846255704506883681723873,10750233355750472756160622497892364978177484261,42588934253101342511700372395062514382520763710939095798031860,275652502580362382996481526,230705396043520567382919128733312678803130194638662940104318005600269946562047]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 15867245288606529365451585394465581248804054503557577400127098934012426463663614075426286491188771703099741238723472841134085462479157536542342103514317008889140192862928522050586604330859817033656064810469666977136819319832769185075318964605446886098289602379556564634954178925823628293554392207872561527280222868463755574839271574877896090835051468358586140756526683914706996378819021380066200443066175573868378156455217074943480566596872374962515467348617588305159746548762538420775033965287291994406513794334468365194765241379033530213466774100945281079538483423323451791076790903746476164311313931667667644392256301550363015980631535012360772269177450168234437185769293618481464382645945933346422030258154829205511092578695630438179272165405652024211159556563818156660671235673173102525844372531794134516317687224132181662895012861781728138982291044452298987483145138559768984919889853282722703285643974820828983124664077360244413789074059949447987344965109089060151691518300664817664760207651162800676875714977613865997979760697438722987918344629553826246406938734301173234094172238901773689811549054511495174857265598646869489463386731201557367957046204130266962164869794781401886962456349525799310045352965402621058809407912174620145434301862660025718967604014180166975132463494803852772463540148931913886131562528646214187800650686846248024264317344222905166306790357572345510448388654715833215410074108794723563542968985122936776539236620630748932794815429640118314835941910215064008664821619894436027312976848446938517187960933137334527749012398694667577558067668303456202955705639310711021841428416007588656624964718954804341733434522029523305446560488109506636196365237747430446229405936601591801919890769477434283678423239303826645367515677337142444958072810534531026308676436099594290719988654839159472560759015724697231772202425935952107382790576586924029345704591094516143742521228575871330342216013582571228771330745837548843850475116062403068799131934854823984324802392048011480078753967671305962273169045417251316258801498907158491753707459064371464908633178273825092684439426690831249032621338262148494364000482443493285268368172539101550149493902496450023193533676091120275034935169426067973391991485510254049854829409061406655514164156102285579408968870195554932800099192917215831981575930638283844518500527398922974911228204186190835243064804060813644718055606570121977885895078130579822146983762993472940532910043926340354102482107138267836802444600582750881442861844074003358251279042254083028255283611624225330349215826546979387219351096271658723171791813790680290917768425231113236519364629644384544445681871038114027767105166697355610564315185500120449247639166437808614033428984722668788275270191904130994817999811627136516678104305403313354204676769165294579541648881248097619868439284620412315202022097673854487156136604090167247333066790118124798543129484056)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [198064545748845274089932646303849228141,77466366907499446675682841546687506577112609236952,634624209004173713490377456059399881790278287271307228,2515794006490028611648628860894,634604477215608183767429522257158910166362232073922529,17414807379454823376866,11374534390070115691897591514272036905478957029,6179740455522411664358139493834437474911166337791950235625,2674006100314478466338023221226,634604477215575515327326252928442608856800558458513388,21905804633258376436186083699795949,5198844531222455866155493170259083477924850485122677778422,42588762613596746313442600800041033626537453840183941522696186,9735222863800375052653261147486668268044962624379216635903]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 421976040505780399903329781937938010355486999318723019975505962157355704924319737230176512970716845692238583683824167503407743441606433502531618287921729415343589533459748265565235623232277126721766271789303333200118858944348145467116360955993974545913347507569855793275588239503331903422859136967786631635000385404618237856666264474093800415599475586359016914789348596080389919945228805421874674503371821458770180125606017865663377998428566056438664480054185786707078532386258592640019158646253411383033916911529206472931541813158812296650397759236374266477474580024604889503146398491992056549865759261882686224500484069566101341589462041343611694566697994475398754098676042817262506610660634715885193140797892567233292195883572877712121937784047564445321514917484800910731352029016617775757859881414948678596380639580275562870069462808805284900654347602885757991837934691300428866151264392373383578642527301820092012897307289118548294923021456084880618730619693077187258950296837747768718939935043823329984335012299771472291407669680797756638605077786807522954808018604623159296068957442621301936885874430804724151980074419560596356539462601317837413557683718641802664141370334549987900556655288836422444132112896419054722398416690077779456844089181239621589323568885459082607450896424677851074050859610500388966761566806450799365210588088231505973677056047526243463601288989109643466133344458095652631401710735302207561297835349528891249975883274098890685543619806617451265459870191194107407645215664723320450512307972637053993141859283110353956353202296299790779625228974177817504260583388300658231820976566970750398261179024906094567118538459876014097418539047069497268027643142969156983890316251051236432166347484246305161189359140904234515855953754157679800713762867628125033703651043212085041399679536348305093284127199681303745205204336892866932638362484635985394212193728057581072579457243999600408609889254854839069568877488922906154986524130375955159208195800120832503274909464602144436148125853393755140685711216723046097985865737122321741739512451797876460799401170096022670502386240661250727780782232717926701103941878367710838504001983227596561947192912228700759024891777898195524722021594290248121083208026248337005502456977475312858281746237806380299872843048588745538435963877100559709497868634934277242233009507605690826695786305249934938916038667141501185014651915642047182640013340110451591425203371265650969896472369787830418886280457075972158676365334896281610098346027584238135009091106789747954132440042532220886679765577028361942707289230309973532079725530185962465367215782172556867558058010468844729126341147572479322631552840692068156232776920416188042572340403675961716140951775467302563416087633223814910999594308893914029636393561865774003363302711459446146910178932692190868768132338753209485733284616161494323007924050528419738995599119421813838878681)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1154338819497889714375195221372537428944998]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 103 s12 10240 (Replay.Compact.unpack 103 10240 1604643979461940984881011688009972274558711239457769405146286986263527828035163961034276679226581240701725268492471425588939698385545214781573596713980504702533971346146544438598944741216981257827839433943388065659639254489279449526628934136762213439422432145051806103640389877083129590023463145330240534157134768613132462169687273272516403521988492071671779009105631825802617742827237722344623486348183807988916589527863705874584081220093577234331827207524198170422104149801245571416280452436429958217131322881273953096686332422350833008260023937485880558917)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112256.Roots f) : Sat f 6582018229284824174328867501386846617324950016619431792600981504 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10342
  rw [show get s13 10342 = 6582018229284824174328867501386846617324950016619431792600981504 by decide +kernel] at h
  exact h
end Packed112256
open Q7.Orbit112256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed112256.last (assign z) (Cert112256.linkRoots (h.model cut))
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
  have bit5 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 55 = false := by
    have eq : assign z 55 = true ↔ Seen z 54 0 := cell (x:=54) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 7 = true := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 11 = true := by
    have eq : assign z 11 = true ↔ Seen z 10 0 := cell (x:=10) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 59 = false := by
    have eq : assign z 59 = true ↔ Seen z 58 0 := cell (x:=58) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (6582018229284824174328867501386846617324950016619431792600981504 : Nat).testBit i → i=13 ∨ i=15 ∨ i=20 ∨ i=23 ∨ i=50 ∨ i=60 ∨ i=110 ∨ i=118 ∨ i=152 ∨ i=212 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (6582018229284824174328867501386846617324950016619431792600981504 : Nat) < 2^k := lt_of_lt_of_le (show (6582018229284824174328867501386846617324950016619431792600981504 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (6582018229284824174328867501386846617324950016619431792600981504 : Nat).testBit i.val → i.val=13 ∨ i.val=15 ∨ i.val=20 ∨ i.val=23 ∨ i.val=50 ∨ i.val=60 ∨ i.val=110 ∨ i.val=118 ∨ i.val=152 ∨ i.val=212 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
