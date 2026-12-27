import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 13087367299) (leaf 58638879653990817760051331)) (.fork (leaf 37933755179011) (.fork (leaf 37934023614467) (leaf 81922811273347)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))))))
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 4] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 4] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), ⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 8247209713667)))) (.fork (.fork (leaf 23640372502531) (.fork (leaf 85221748859011) (leaf 94017841881219))) (.fork (leaf 111610027925635) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 81000834017453136398098436) (leaf 1171471)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044590043146) (.fork (leaf 81605370723245044590043142) (leaf 87420906365067))))))
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨⟨⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 4 0 [5, 6, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 20] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩⟩, ⟨(m.upC 4 1 [6, 0, 36] (by decide)), ⟨(m.upC 4 1 [0, 20, 36] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [7, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 4, 14] (by decide))⟩⟩⟩⟩⟩
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkLLLLL m, linkLLLLR m⟩
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574581174410) (leaf 7600842271574581174406)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 44531361898509))) (.fork (leaf 44532435656719) (.fork (leaf 44532435656717) (leaf 97317584773263))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 83023128322179) (.fork (leaf 98416291111043) (leaf 98416425328771))) (.fork (leaf 7822122132367603810436) (.fork (leaf 7822230218758660702340) (leaf 118209782210711))))))
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩, ⟨(m.upC 7 0 [6, 15, 39] (by decide)), ⟨(m.upC 7 0 [5, 15, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)), ⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)) (.fork (leaf 7896026205551489900690) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)))) (.fork (.fork (leaf 7896026205551422750854) (.fork (leaf 84628054252200188107194376) (leaf 50029859676187))) (.fork (leaf 120407060603019) (.fork (leaf 120409073885339) (leaf 120409073901723))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 33537319477261) (leaf 88521223397525))) (.fork (leaf 121506840682645) (.fork (leaf 8117414157133615939724) (leaf 1302559)))) (.fork (.fork (leaf 34636831121423) (.fork (leaf 86441664234464075638292494) (leaf 88521357582479))) (.fork (leaf 105014166282391) (.fork (leaf 105014166282383) (leaf 105014031999119))))))
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 12 0 [13, 14, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 4, 44] (by decide)), ⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [15, 5, 29] (by decide)), (m.upC 13 1 [12, 15, 9] (by decide))⟩⟩, ⟨(m.upC 13 1 [15, 9, 45] (by decide)), ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)), (m.upC 14 1 [15, 10, 6] (by decide))⟩⟩, ⟨(m.upC 14 1 [15, 10, 30] (by decide)), ⟨(m.upC 14 1 [15, 6, 30] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩⟩⟩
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
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 18143888220177) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 106113677910161))) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 8264866511433774596240))))) (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671624741008)) (.fork (leaf 54428711542787) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 127005875314855))) (.fork (leaf 40) (.fork (leaf 168) (leaf 7046766601))))))
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)), ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 7, 47] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩, ⟨(m.pinC 19 0 (by decide)), ⟨(m.pinC 19 1 (by decide)), (m.upC 19 0 [3, 51] (by decide))⟩⟩⟩⟩⟩
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11879653543) (leaf 12416524455)) (.fork (leaf 15637749927) (.fork (leaf 11879653541) (leaf 11342749833)))) (.fork (.fork (leaf 15637749925) (.fork (leaf 12416589993) (leaf 11879653513))) (.fork (leaf 15637815465) (.fork (leaf 12416524425) (leaf 15637881001))))) (.fork (.fork (.fork (leaf 15637749897) (.fork (leaf 70124486732194071539122312) (leaf 1400875))) (.fork (leaf 90067113590792198824411146) (.fork (leaf 90068884532267570048622626) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 8633913991695816810658))) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695749628042) (leaf 1417261))))))
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 23] (by decide)), (m.upC 19 1 [18, 27] (by decide))⟩, ⟨(m.upC 19 1 [18, 51] (by decide)), ⟨(m.upC 19 1 [17, 23] (by decide)), (m.upC 19 1 [17, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 51] (by decide)), ⟨(m.upC 19 1 [23, 27] (by decide)), (m.upC 19 1 [23, 3] (by decide))⟩⟩, ⟨(m.upC 19 1 [23, 51] (by decide)), ⟨(m.upC 19 1 [27, 3] (by decide)), (m.upC 19 1 [27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), ⟨(m.lowC 20 0 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩⟩⟩
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkLLRLL m, linkLLRLR m⟩
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 130304007577771)))) (.fork (.fork (leaf 6936768500368374268044) (.fork (leaf 8707655931444491223180) (leaf 8707709974640019669132))) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585039) (.fork (leaf 97318524510351) (leaf 131403519221931)))) (.fork (.fork (leaf 131403519221903) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131403384971407) (.fork (leaf 131404458745999) (leaf 7010555477762724118670))))))
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨⟨⟨⟨(m.upC 21 0 [20, 29, 5] (by decide)), (m.upC 21 0 [20, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 5, 53] (by decide)), ⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩, ⟨(m.upC 22 0 [30, 6, 54] (by decide)), ⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 35737416572945)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783081) (leaf 97318524493969)))) (.fork (.fork (leaf 132503030849705) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (leaf 132503030833321) (.fork (leaf 106114751733905) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132503030800529) (.fork (leaf 102816619602099) (leaf 8929043885775664726162))) (.fork (leaf 8929061900174174208146) (.fork (leaf 101716973740181) (leaf 134702591025331)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322573461))) (.fork (leaf 1499191) (.fork (leaf 101717107957911) (leaf 105015642841239))))))
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 19] (by decide)), ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), ⟨(m.upC 23 1 [21, 19, 31] (by decide)), (m.upC 23 1 [21, 19, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 19, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)), ⟨(m.upC 24 1 [25, 26, 28] (by decide)), (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.upC 25 1 [24, 27, 9] (by decide)), (m.upC 25 1 [24, 27, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 1 [27, 24, 10] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩⟩⟩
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
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524279021593)) (.fork (leaf 106115288719529) (.fork (leaf 136901614297257) (leaf 106115288703145)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 1531963))) (.fork (leaf 34638710399019) (.fork (leaf 105015911276715) (leaf 138001260109995))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 1548349)) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 1564735)))) (.fork (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 96114251527134608588390430))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 140200686117047))))))
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 19, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 30, 20] (by decide)), ⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [24, 20, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [25, 21, 61] (by decide)), ⟨(m.upC 29 0 [25, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), ⟨(m.upC 30 0 [26, 22, 14] (by decide)), (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩, ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015642808479)) (.fork (leaf 140200551833759) (.fork (leaf 9371810785588751548574) (leaf 35738356260897)))) (.fork (.fork (leaf 70922862583869) (.fork (leaf 70922862583841) (leaf 96718788228421268019740704))) (.fork (leaf 141300197744817) (.fork (leaf 141300197744801) (leaf 7121298999747529801888))))) (.fork (.fork (.fork (leaf 9445602264933595545776) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))) (.fork (leaf 9445602264933327044768) (.fork (leaf 54430456635395) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 97926681115943860034904130))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900))))))
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [26, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.upC 31 0 [30, 29, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 29, 63] (by decide)), ⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 23, 63] (by decide)), ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkLRLLL m, linkLRLLR m⟩
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 8486466157489772093634) (.fork (leaf 7896134315035445444742) (leaf 8486430125394151096454)))) (.fork (.fork (leaf 8486466157489704943750) (.fork (leaf 1646665) (leaf 48933703852101))) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 120410282221707)) (.fork (leaf 8634004080183119200394) (.fork (leaf 1679437) (leaf 59928820162629)))) (.fork (.fork (leaf 44535388872717) (.fork (leaf 59928820162573) (leaf 59928551661581))) (.fork (leaf 8117504253868195217548) (.fork (leaf 8707800064226900869260) (leaf 8707854109071898132620))))))
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩⟩, ⟨(m.upC 35 1 [34, 43, 51] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [37, 38, 44] (by decide)), (m.upC 36 1 [37, 44, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 53, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 61028331806735)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 53331750395977))) (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62128917192721) (leaf 101553901350691461298487368))) (.fork (leaf 101553310987325458780586000) (.fork (leaf 101553901350691461298487312) (leaf 101553901350691461298454544))))))
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), (m.upC 38 0 [39, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 47] (by decide)), ⟨(m.upC 39 0 [38, 37, 55] (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 35, 47] (by decide)), ⟨(m.upC 39 0 [38, 35, 55] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), ⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 0 [37, 35, 47] (by decide))⟩⟩, ⟨(m.upC 39 0 [37, 35, 55] (by decide)), ⟨(m.upC 39 0 [37, 47, 55] (by decide)), (m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)), ⟨(m.upC 39 0 [47, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩, ⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩⟩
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
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101553901350691461164236816) (leaf 50033618231379)) (.fork (leaf 64327403610181) (.fork (leaf 102762974726248130400632852) (leaf 1761367)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (leaf 1777753) (.fork (leaf 53332287348761) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509769) (.fork (leaf 136903762043081) (leaf 136904298930377)))) (.fork (.fork (leaf 90) (.fork (leaf 218) (leaf 14967087323))) (.fork (leaf 14832853195) (.fork (leaf 16846135515) (leaf 14832853147))))))
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨⟨⟨⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), (m.upC 40 0 [41, 42, 44] (by decide))⟩, ⟨(m.upC 41 0 [43, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), ⟨(m.upC 42 1 [40, 34, 10] (by decide)), (m.upC 42 1 [46, 34, 10] (by decide))⟩⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 44 0 (by decide)), ⟨(m.pinC 44 1 (by decide)), (m.upC 44 1 [45, 46] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 36] (by decide)), ⟨(m.upC 44 1 [45, 60] (by decide)), (m.upC 44 1 [45, 12] (by decide))⟩⟩⟩⟩⟩
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14967070923) (leaf 16846151899)) (.fork (leaf 14967070875) (.fork (leaf 75566055071195379099320474) (leaf 53332555817045)))) (.fork (.fork (leaf 68725718605909) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (leaf 123709890977949) (.fork (leaf 121510733389981) (leaf 53332690034767))))) (.fork (.fork (.fork (leaf 52232909873183) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (leaf 123710025195679) (.fork (leaf 140202699612375) (leaf 140202699612319)))) (.fork (.fork (leaf 1843297) (.fork (leaf 70925010280529) (leaf 53332287299617))) (.fork (leaf 70925010214945) (.fork (leaf 106390194929471084095537184) (leaf 141302345490649))))))
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36] (by decide)), (m.upC 44 1 [46, 60] (by decide))⟩, ⟨(m.upC 44 1 [46, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide)), (m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)), ⟨(m.upC 45 1 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), ⟨(m.upC 45 1 [44, 37, 13] (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [44, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 62] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 44, 14] (by decide)), ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 47 (by decide)), ⟨(m.upC 47 0 [43, 39, 63] (by decide)), (m.upC 47 0 [43, 39, 15] (by decide))⟩⟩, ⟨(m.upC 47 0 [39, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩⟩
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkLRRLL m, linkLRRLR m⟩
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))) (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 16309379299) (leaf 73148646198864834995962018))) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))))))
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩⟩⟩⟩⟩
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 134706081079523)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 128108608643271)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (leaf 66528037642281) (.fork (leaf 66527500509225) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 61030211084387) (.fork (leaf 59930565173291) (leaf 61030076801067))) (.fork (leaf 131407546245347) (.fork (leaf 138004616012003) (leaf 130307900334283))))))
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨⟨⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩, ⟨(m.upC 51 0 [55, 59, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 54, 48] (by decide)), ⟨(m.upC 52 0 [53, 48, 20] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [53, 54, 48] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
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
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900334251) (leaf 138004750229731)) (.fork (leaf 131407411962027) (.fork (leaf 1941613) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 110016824881924623227781164) (leaf 132507057873101))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 132507057627309)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))) (.fork (.fork (leaf 8855504637150434525356) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 69826572574799))))))
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 20] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 20] (by decide)), ⟨(m.sepC 53 (by decide)), (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 55, 37] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨(m.upC 54 0 [55, 52, 38] (by decide)), ⟨(m.upC 54 0 [55, 52, 22] (by decide)), (m.upC 54 0 [55, 62, 38] (by decide))⟩⟩⟩⟩⟩
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 9372026984762366017742))) (.fork (leaf 9372026984762366017710) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))))) (.fork (.fork (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 62129856946257))) (.fork (leaf 70926084202577) (.fork (leaf 70926084186193) (leaf 132507192107241)))) (.fork (.fork (leaf 141303419363565) (.fork (leaf 132507192107185) (leaf 141303419363505))) (.fork (leaf 9445818464107210014928) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))))
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨⟨⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 0 [54, 53, 39] (by decide))⟩⟩, ⟨(m.upC 55 0 [54, 63, 39] (by decide)), ⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)), ⟨(m.upC 55 1 [54, 53, 23] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRLLLL m, linkRLLLR m⟩
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 65428794531939) (.fork (leaf 138005152948451) (leaf 134706483716307)))) (.fork (.fork (leaf 134706483716275) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 9298276040563618513108)))) (.fork (.fork (leaf 9298276040563618513076) (.fork (leaf 9150688575524852891828) (leaf 9298262528114529304756))) (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 69827109511255))))))
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.upC 56 0 [57, 58, 48] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [57, 48, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 48, 24] (by decide)), ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩⟩⟩⟩
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213253971785714155574)))) (.fork (.fork (leaf 2039929) (.fork (leaf 70926621139061) (leaf 66528440393817))) (.fork (leaf 70926621139033) (.fork (leaf 113643749955257345633878072) (leaf 141303956283609))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 69827377979483)))) (.fork (.fork (leaf 140204713140443) (.fork (leaf 139105067032763) (leaf 140204578857179))) (.fork (leaf 140204578791643) (.fork (leaf 140204578660539) (leaf 138005018534075))))))
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), ⟨(m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 63] (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩⟩, ⟨(m.upC 59 0 [58, 63, 43] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.upC 60 0 [61, 62, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 62, 44] (by decide)), ⟨(m.upC 60 1 [61, 44, 28] (by decide)), (m.upC 60 1 [62, 56, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [62, 52, 44] (by decide)), ⟨(m.upC 60 1 [62, 44, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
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
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889558077) (leaf 70926889492541)) (.fork (leaf 68727329366077) (.fork (leaf 114852675792889672658419804) (leaf 141304224719085)))) (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 2089087) (leaf 70927023792239))) (.fork (leaf 70927023792191) (.fork (leaf 70927023726655) (leaf 69826975227967))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926889525313))))))
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨⟨⟨⟨(m.upC 61 0 [63, 57, 29] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩, ⟨(m.upC 61 0 [57, 53, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 58, 54] (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 58, 30] (by decide)), ⟨(m.upC 62 0 [63, 54, 30] (by decide)), (m.upC 62 0 [58, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 59, 55] (by decide))⟩⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), ⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926084087873) (.fork (leaf 141304359002337) (leaf 141304358969585)))) (.fork (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751841) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 9482770506747171569856) (.fork (leaf 3219847) (leaf 3350935))) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3244301))))))
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), ⟨(m.upC 63 1 [62, 61, 47] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), ⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 47] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 55, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), ⟨(m.conC 1 (by decide)), (m.conC 5 (by decide))⟩⟩, ⟨(m.bitC 5 0 (by decide)), ⟨(m.bitC 5 1 (by decide)), (m.bitC 5 2 (by decide))⟩⟩⟩⟩⟩
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRLRLL m, linkRLRLR m⟩
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260685) (leaf 3293453)) (.fork (leaf 3326221) (.fork (leaf 3162383) (leaf 3424537)))) (.fork (.fork (leaf 3522847) (.fork (leaf 3162411) (leaf 3244331))) (.fork (leaf 3326251) (.fork (leaf 3162431) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3260741)))) (.fork (.fork (leaf 3293509) (.fork (leaf 3342661) (leaf 3539279))) (.fork (leaf 3178833) (.fork (leaf 3211601) (leaf 3244369))))))
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨⟨⟨⟨(m.bitC 5 3 (by decide)), (m.bitC 5 4 (by decide))⟩, ⟨(m.bitC 5 5 (by decide)), ⟨(m.bitC 6 0 (by decide)), (m.bitC 11 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 5 (by decide)), ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 2 (by decide))⟩⟩, ⟨(m.bitC 20 5 (by decide)), ⟨(m.bitC 30 0 (by decide)), (m.bitC 31 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 11 (by decide)), (m.bitC 33 0 (by decide))⟩, ⟨(m.bitC 33 1 (by decide)), ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 4 (by decide)), ⟨(m.bitC 33 5 (by decide)), (m.bitC 38 5 (by decide))⟩⟩, ⟨(m.bitC 39 0 (by decide)), ⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩⟩⟩⟩⟩
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342673) (leaf 3490133)) (.fork (leaf 3318163) (.fork (leaf 3440993) (leaf 3514795)))) (.fork (.fork (leaf 3162467) (.fork (leaf 3195235) (leaf 3309923))) (.fork (leaf 3178861) (.fork (leaf 3244397) (leaf 3309933))))) (.fork (.fork (.fork (leaf 3162479) (.fork (leaf 3285391) (leaf 3342703))) (.fork (leaf 3277173) (.fork (leaf 3162487) (leaf 3211639)))) (.fork (.fork (leaf 3228023) (.fork (leaf 3252619) (leaf 3277175))) (.fork (leaf 3342711) (.fork (leaf 3424633) (leaf 3449251))))))
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 39 5 (by decide)), (m.bitC 41 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 47 2 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 (by decide)), ⟨(m.bitC 48 1 (by decide)), (m.bitC 48 4 (by decide))⟩⟩, ⟨(m.bitC 53 0 (by decide)), ⟨(m.bitC 53 2 (by decide)), (m.bitC 53 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 54 5 (by decide))⟩⟩, ⟨(m.bitC 57 3 (by decide)), ⟨(m.bitC 58 0 (by decide)), (m.bitC 58 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 58 3 (by decide))⟩⟩, ⟨(m.bitC 58 5 (by decide)), ⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩⟩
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
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3441021) (leaf 3539325)))) (.fork (.fork (leaf 1008895936393117712) (.fork (leaf 1008913528579162128) (leaf 864785690750451747))) (.fork (leaf 864785697394393132) (.fork (leaf 864785690951942188) (leaf 878307491996762156))))) (.fork (.fork (.fork (leaf 1008901984982138926) (leaf 1135012670153392192)) (.fork (leaf 1135014321366990912) (.fork (leaf 1144030862041055267) (leaf 1008923970718318627)))) (.fork (.fork (leaf 1008923970718318659) (.fork (leaf 1117015863829921888) (leaf 7895891089861657165840))) (.fork (leaf 8264825971336519286800) (.fork (leaf 7526974222785304559632) (leaf 8264843985735028801552))))))
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨⟨⟨⟨(m.bitC 59 4 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 61 2 (by decide)), (m.bitC 61 5 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 47] [16] 1 0 (by decide)), ⟨(m.poolC true [7, 47] [32] 0 1 (by decide)), (m.poolC true [21, 31] [16] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [21, 31] [16] 1 0 (by decide)), ⟨(m.poolC true [21, 31] [32] 0 0 (by decide)), (m.poolC true [21, 31] [32] 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [22, 47] [16] 1 0 (by decide)), (m.poolC true [31, 61] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [31, 61] [32] 0 1 (by decide)), ⟨(m.poolC true [41, 62] [16] 0 0 (by decide)), (m.poolC true [42, 47] [16] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [42, 47] [32] 0 0 (by decide)), ⟨(m.poolC true [47, 59] [16] 1 0 (by decide)), (m.poolC true [7, 11, 42] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 11, 47] [] 0 0 (by decide)), ⟨(m.poolC true [7, 13, 37] [] 0 0 (by decide)), (m.poolC true [7, 13, 47] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150287701274697891856) (leaf 8264852992934283558928)) (.fork (leaf 6420241635954756255760) (.fork (leaf 6862963493724590800912) (leaf 7084324422609508073488)))) (.fork (.fork (leaf 7527046280379342618640) (.fork (leaf 8855211853688846254096) (leaf 7084333429808762830864))) (.fork (leaf 7527055287578597376016) (.fork (leaf 8264925050528321617936) (leaf 7527136352371890192400))))) (.fork (.fork (.fork (leaf 7600923328666862616592) (.fork (leaf 7896071233846752313360) (leaf 8265006115321614434320))) (.fork (leaf 8855301925681393827856) (.fork (leaf 9298023783451228373008) (leaf 9371810759746200797200)))) (.fork (.fork (leaf 8265060158517142978576) (.fork (leaf 7896134284241535614992) (leaf 8265069165716397735952))) (.fork (leaf 8855364976076177129488) (.fork (leaf 9150512881256066826256) (leaf 9150539902853831098384))))))
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [7, 13, 59] [] 0 0 (by decide)), (m.poolC true [7, 14, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 21, 22] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 28] [] 0 0 (by decide)), (m.poolC true [7, 21, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 21, 37] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 55] [] 0 0 (by decide)), (m.poolC true [7, 22, 31] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 22, 37] [] 0 0 (by decide)), ⟨(m.poolC true [7, 22, 47] [] 0 0 (by decide)), (m.poolC true [7, 31, 37] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 31, 38] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 42] [] 0 0 (by decide)), (m.poolC true [7, 31, 47] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 31, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 61] [] 0 0 (by decide)), (m.poolC true [7, 31, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 37, 47] [] 0 0 (by decide)), ⟨(m.poolC true [7, 38, 42] [] 0 0 (by decide)), (m.poolC true [7, 38, 47] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 38, 55] [] 0 0 (by decide)), ⟨(m.poolC true [7, 38, 59] [] 0 0 (by decide)), (m.poolC true [7, 41, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRRLLL m, linkRRLLR m⟩
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265105194513416765456) (leaf 8855401004873196158992)) (.fork (leaf 9371909838938003128336) (.fork (leaf 8855446040869469945872) (leaf 9150593946049359642640)))) (.fork (.fork (leaf 9298167898639304491024) (.fork (leaf 9298239956233342550032) (leaf 9372026932528314974224))) (.fork (leaf 9372062961325334003728) (.fork (leaf 9372080975723843518480) (leaf 7084324427007554584600))))) (.fork (.fork (.fork (leaf 7896134288639582126104) (leaf 8265105198911463276568)) (.fork (leaf 8855401009271242670104) (.fork (leaf 7084324429206577840156) (leaf 9372062967922403770396)))) (.fork (.fork (leaf 7084324430306089467934) (.fork (leaf 9150503881753393463326) (leaf 9298239963929923944478))) (.fork (leaf 9372062969021915398174) (.fork (leaf 7084333445201925619756) (leaf 7527055302971760164908))))))
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 42, 47] [] 0 0 (by decide)), (m.poolC true [7, 42, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 42, 62] [] 0 0 (by decide)), ⟨(m.poolC true [7, 47, 55] [] 0 0 (by decide)), (m.poolC true [7, 47, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 47, 61] [] 0 0 (by decide)), ⟨(m.poolC true [7, 55, 61] [] 0 0 (by decide)), (m.poolC true [7, 55, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [7, 59, 62] [] 0 0 (by decide)), ⟨(m.poolC true [7, 61, 62] [] 0 0 (by decide)), (m.poolC true [11, 21, 31] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [11, 38, 42] [] 0 0 (by decide)), (m.poolC true [11, 42, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [13, 21, 31] [] 0 0 (by decide)), (m.poolC true [13, 59, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [14, 21, 31] [] 0 0 (by decide)), ⟨(m.poolC true [14, 37, 59] [] 0 0 (by decide)), (m.poolC true [14, 55, 61] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [14, 59, 62] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 31] [] 0 0 (by decide)), (m.poolC true [21, 22, 37] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7379562415175108132908) (leaf 7527136367765052981292)) (.fork (leaf 7600923344060025405484) (.fork (leaf 7822284272944942678060) (leaf 7896071249239915102252)))) (.fork (.fork (leaf 8265006130714777223212) (.fork (leaf 8855301941074556616748) (leaf 9150449846254446313516))) (.fork (leaf 9298023798844391161900) (.fork (leaf 9371810775139363586092) (leaf 7600977387255553949740))))) (.fork (.fork (.fork (leaf 8265060173910305767468) (.fork (leaf 8855355984270085161004) (leaf 8265069181109560524844))) (.fork (leaf 8855364991469339918380) (.fork (leaf 8855446056262632734764) (leaf 7084387489496965791790)))) (.fork (.fork (leaf 8855274920576303972398) (.fork (leaf 9298023799943902789678) (leaf 9371810776238875213870))) (.fork (leaf 8855355985369596788782) (.fork (leaf 9150503890549486485550) (leaf 9150512897748741242926))))))
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [21, 31, 35] [] 0 0 (by decide)), (m.poolC true [21, 31, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 38] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 41] [] 0 0 (by decide)), (m.poolC true [21, 31, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [21, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 55] [] 0 0 (by decide)), (m.poolC true [21, 31, 59] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [21, 31, 61] [] 0 0 (by decide)), ⟨(m.poolC true [21, 31, 62] [] 0 0 (by decide)), (m.poolC true [21, 37, 38] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 37, 47] [] 0 0 (by decide)), ⟨(m.poolC true [21, 37, 55] [] 0 0 (by decide)), (m.poolC true [21, 38, 47] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [21, 38, 55] [] 0 0 (by decide)), ⟨(m.poolC true [21, 47, 55] [] 0 0 (by decide)), (m.poolC true [22, 28, 31] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 28, 55] [] 0 0 (by decide)), ⟨(m.poolC true [22, 31, 61] [] 0 0 (by decide)), (m.poolC true [22, 31, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [22, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [22, 37, 59] [] 0 0 (by decide)), (m.poolC true [22, 38, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371873826633658515502) (leaf 9150539919346505515054)) (.fork (leaf 8265105211006091182126) (.fork (leaf 9150593962542034059310) (leaf 9298239972726016966702)))) (.fork (.fork (leaf 9372026949020989390894) (.fork (leaf 7896071253637961613364) (leaf 9371810779537410097204))) (.fork (leaf 7896134304032744914996) (.fork (leaf 8855401024664405458996) (leaf 9372080995515052818484))))) (.fork (.fork (.fork (leaf 9371810780636921724982) (leaf 8855401025763917086774)) (.fork (leaf 9298239977124063477814) (.fork (leaf 7822284280641524072506) (leaf 7896071256936496496698)))) (.fork (.fork (leaf 8855301948771138011194) (.fork (leaf 9150449853951027707962) (leaf 9298023806540972556346))) (.fork (leaf 9371810782835944980538) (.fork (leaf 7600977398250670227520) (leaf 8855355995265201438784))))))
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 38, 62] [] 0 0 (by decide)), (m.poolC true [22, 41, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 42, 47] [] 0 0 (by decide)), ⟨(m.poolC true [22, 47, 59] [] 0 0 (by decide)), (m.poolC true [22, 55, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [25, 31, 42] [] 0 0 (by decide)), (m.poolC true [25, 31, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [25, 38, 42] [] 0 0 (by decide)), ⟨(m.poolC true [25, 42, 55] [] 0 0 (by decide)), (m.poolC true [25, 61, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 31, 62] [] 0 0 (by decide)), (m.poolC true [26, 42, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [28, 31, 41] [] 0 0 (by decide)), (m.poolC true [28, 31, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [28, 31, 55] [] 0 0 (by decide)), ⟨(m.poolC true [28, 31, 59] [] 0 0 (by decide)), (m.poolC true [28, 31, 61] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [28, 31, 62] [] 0 0 (by decide)), ⟨(m.poolC true [31, 37, 38] [] 0 0 (by decide)), (m.poolC true [31, 37, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896134310629814681664) (leaf 8265069192104676802624)) (.fork (leaf 8855365002464456196160) (.fork (leaf 9371873836529263165504) (leaf 7896161332227578953792)))) (.fork (.fork (leaf 9371900858127027437632) (.fork (leaf 8265105220901695832128) (leaf 8855401031261475225664))) (.fork (leaf 9371909865326282195008) (.fork (leaf 8855446067257749012544) (leaf 9298239982621621616704))))) (.fork (.fork (.fork (leaf 9372026958916594040896) (.fork (leaf 9372062987713613070400) (leaf 9372081002112122585152))) (.fork (leaf 8855355999663247949896) (.fork (leaf 8265069196502723313736) (leaf 8855365006862502707272)))) (.fork (.fork (leaf 9372062992111659581512) (.fork (leaf 8265069198701746569292) (leaf 8855365009061525962828))) (.fork (leaf 9150512914241415659596) (.fork (leaf 9150539935839179931724) (leaf 9298113888429124780108))))))
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [31, 38, 42] [] 0 0 (by decide)), (m.poolC true [31, 38, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 38, 55] [] 0 0 (by decide)), ⟨(m.poolC true [31, 38, 62] [] 0 0 (by decide)), (m.poolC true [31, 41, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [31, 41, 62] [] 0 0 (by decide)), ⟨(m.poolC true [31, 42, 47] [] 0 0 (by decide)), (m.poolC true [31, 42, 55] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [31, 42, 62] [] 0 0 (by decide)), ⟨(m.poolC true [31, 47, 55] [] 0 0 (by decide)), (m.poolC true [31, 55, 61] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [31, 59, 62] [] 0 0 (by decide)), (m.poolC true [31, 61, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [35, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [35, 38, 47] [] 0 0 (by decide)), (m.poolC true [35, 38, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 59, 62] [] 0 0 (by decide)), ⟨(m.poolC true [37, 38, 47] [] 0 0 (by decide)), (m.poolC true [37, 38, 55] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [37, 38, 59] [] 0 0 (by decide)), ⟨(m.poolC true [37, 41, 59] [] 0 0 (by decide)), (m.poolC true [37, 41, 61] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRRRLL m, linkRRRLR m⟩
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855401037858544992332) (leaf 9150666036628746534988)) (.fork (leaf 9298239989218691383372) (.fork (leaf 9298276018015710412876) (leaf 9372062994310682837068)))) (.fork (.fork (leaf 7896161339924160348238) (.fork (leaf 9371900865823608832078) (leaf 8265105228598277226574))) (.fork (leaf 8855401038958056620110) (.fork (leaf 9298122896727891165262) (leaf 9371909873022863589454))))) (.fork (.fork (.fork (leaf 8855446074954330406990) (.fork (leaf 9150593980134220103758) (leaf 9298239990318203011150))) (.fork (leaf 9372026966613175435342) (.fork (leaf 9372062995410194464846) (leaf 9372081009808703979598)))) (.fork (.fork (leaf 8855401042256591503444) (.fork (leaf 9150666041026793046100) (leaf 9298239993616737894484))) (.fork (leaf 9372026969911710318676) (.fork (leaf 8855446079352376918102) (leaf 9150593984532266614870))))))
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [37, 42, 55] [] 0 0 (by decide)), (m.poolC true [37, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 55, 61] [] 0 0 (by decide)), ⟨(m.poolC true [37, 59, 61] [] 0 0 (by decide)), (m.poolC true [37, 59, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [38, 41, 42] [] 0 0 (by decide)), ⟨(m.poolC true [38, 41, 62] [] 0 0 (by decide)), (m.poolC true [38, 42, 47] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [38, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [38, 42, 61] [] 0 0 (by decide)), (m.poolC true [38, 42, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [38, 47, 55] [] 0 0 (by decide)), ⟨(m.poolC true [38, 47, 59] [] 0 0 (by decide)), (m.poolC true [38, 55, 61] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [38, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [38, 59, 62] [] 0 0 (by decide)), (m.poolC true [38, 61, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [41, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [41, 55, 59] [] 0 0 (by decide)), (m.poolC true [41, 55, 61] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [41, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [42, 47, 55] [] 0 0 (by decide)), (m.poolC true [42, 47, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954913417183887446) (leaf 9298239994716249522262)) (.fork (leaf 9372026971011221946454) (.fork (leaf 9150666047623862812768) (leaf 9372026976508780085344)))) (.fork (.fork (leaf 9298276029010826690656) (.fork (leaf 9372063005305799114848) (leaf 9372063014101892137072))) (.fork (leaf 9372081028500401651824) (.fork (leaf 9372081032898448162936) (leaf 1163278))))) (.fork (.fork (.fork (leaf 1212436) (.fork (leaf 1228822) (leaf 1310752))) (.fork (leaf 1392682) (.fork (leaf 1458226) (leaf 1556542)))) (.fork (.fork (leaf 1622086) (.fork (leaf 1769560) (leaf 1933420))) (.fork (leaf 1949806) (.fork (leaf 1998964) (leaf 2097280))))))
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [42, 47, 62] [] 0 0 (by decide)), (m.poolC true [42, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [42, 55, 62] [] 0 0 (by decide)), ⟨(m.poolC true [47, 55, 59] [] 0 0 (by decide)), (m.poolC true [47, 55, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [47, 59, 61] [] 0 0 (by decide)), ⟨(m.poolC true [47, 59, 62] [] 0 0 (by decide)), (m.poolC true [55, 59, 62] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC true [55, 61, 62] [] 0 0 (by decide)), ⟨(m.poolC true [59, 61, 62] [] 0 0 (by decide)), (m.poolC false [6] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [9] [] 0 0 (by decide)), ⟨(m.poolC false [10] [] 0 0 (by decide)), (m.poolC false [15] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC false [20] [] 0 0 (by decide)), ⟨(m.poolC false [24] [] 0 0 (by decide)), (m.poolC false [30] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [34] [] 0 0 (by decide)), ⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [53] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC false [54] [] 0 0 (by decide)), ⟨(m.poolC false [57] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128, 2952957953, 9395474435, 36243148804, 37316890629, 37316956166, 39464439815, 43759538184, 52349472777, 234555518615963271040208906, 151735020720139, 151736094461964, 327691245096973, 362878838411278, 437642407940111, 437650461003795, 32988838858772, 94561490014229, 340886995439638, 446440111706136, 446447627898905, 332092513292314, 393665701318684, 28186021921, 47518552098, 49666035747, 62550937636, 47518486565, 44296343590, 62550872103, 49666363432, 47517569065, 62551265322, 49665052715, 62551527468, 62549954605, 280497946928769688548937774, 142949665509423, 389274098110512, 424459007135793, 389274097193010, 530012123402291, 424459007070260, 389273560322101, 530012123336758, 424459006152759, 530016418435128, 530012122419257, 142951813255226, 266097115566139, 424461154881596, 547606457192509, 424461154816062, 547606457126975, 547608604741696, 59868352580, 59330891845, 67384545350, 59329318983, 67384610889, 59866189898, 302264220284761723038928971, 213330223075404, 274902874230861, 494839563456590, 556413288878159, 494839561883728, 486039173894225, 213330759749714, 208928416698451, 494840100655188, 560811335454805, 494840098820182, 560810798321751, 560810796486744, 27652165721, 28725907546, 3505984024444309669313946652764, 62016098397, 63089840222, 65237323871, 63089905760, 65237389409, 65237520482, 292594584795459331124432995, 257314983678052, 239720649101413, 257312835145830, 538824324321383, 261713567125608, 508027796164716, 266112150573165, 266110002040942, 530027157622895, 512434433724528, 530027157557361, 512433896853618, 547621491216499, 530027156639860, 547619342684277, 244120844341366, 239722258862199, 244120305373304, 261715178131583, 552020611797120, 538825934344321, 538825933295746, 552020072829059, 279309511921796, 560818852565125, 556420267085958, 560818315432071, 560818315169928, 560818313597065, 552020073091210, 326421482892980178360176780, 2674044790368339082910848487565, 324003336069812545592397967, 282914027590374904840032405, 360276276088938206203383963, 3208882039284141689260636278944, 296222541981125046874837156, 47815924366840888201385, 30403837427663214153902, 318895152140463, 442040454451376, 442040454385841, 442042602000562, 68177506439347, 345288263176372, 411259498238133, 411260035109046, 11543875767, 44834066616, 398069653999803, 508023501197500, 18524246205, 53425049790, 54498791615, 173743509180608, 450854264344769, 191337842970818, 452156853015887138560610503, 109798920398, 282916093679866526156787924, 304685909243114665285390552, 282914322756406653020868825, 18986058809511799206424135215845595, 296874045542623, 296886930706657, 34978467907539690819811, 3892221316701348315082473410789, 104430276838, 234558027427200491067674855, 2377133842644538224448683610347, 4305826111223566573, 108725178606, 97987760367, 441269140572431575538897136, 291386101247223754811314421, 3704068939758537492895560831230, 309518217960349259887186175, 33945864629958818107649, 34535439789593975918851, 37783273856428839276805, 2535586540157918755685749100808, 249062038119499665408200970, 37783417989211248922892, 43756622094, 2426655065237541977100422648081, 309522645232970145708019986, 109799903507, 307102580146612414583345428, 296221362254303218649108758, 20447125249741073805923780265382167, 30401801646691154596120, 31584104822205955379484, 304685909297157852225966365, 37783526042610782114081, 3605016810178294709234698719524, 3909566517009912101, 35272750967625133494569, 308310030028489985223790891, 258736986595411631301923116, 278084523048611640372302125, 292587500344869952759075118, 2951380835130802579240790331695, 2377091525811669604890753372465, 2535592585820268684139981967666, 3624840777244165084301975032115, 292586910049059594053423412, 43756359989, 305675507274039, 516799457464632, 516799994335546, 3152656089875943740, 34533421908654306038080, 3368828874138128707, 308308847743324469002735943, 209168370885259143651168587, 212796477500573814232617294, 265993934939246879039721810, 265993936614647516293927253, 290176733120148493290574166, 304684728507378757650485591, 290176733156181688892985688, 258733444496105565395292507, 323269840998748, 3333066158932431198, 508003902230879, 512434429432160, 280500454965218425595662691, 301056769555954510351602022, 258733444820549479068012903, 220047818592881345477415272, 3333061760885854570, 2297835554463022383127321973100, 3260861230336315759, 3260968982475837809, 3188928996193931635, 209165567466592672504254838, 4558093669109207415, 304683842955524043387048312, 304684728507378749060551033, 304685908990877893190619514, 304685023547162355132141947, 304685909243114656695456124, 307104351286231871936008573, 256315298033415040828838270, 3188933376522785152, 3188867403140764034, 3188933394776396164, 3477168173808030086, 212796477500468256284512649, 258740529235070465108808074, 296886930444684, 3152761648360919439, 2864425711039877522, 30403837355086586515861, 3477181380564029846, 3297019798988198295, 3296771280099545498, 4594082886392418715, 3369094991117357468, 4594074083856945565, 282916093679888522831794590, 30403369086298320474527, 307102580074502035397349792, 307101694630786497338872225, 307102580146559629435277730, 307102580146612405993410979, 249064399302741100230807972, 302259054007147488467063207, 265986852200126517369803178, 307095495732091415657648555, 2864608258692682156, 212792344925436560028373423, 21399682364354142310835, 212792344925436564860211638, 212792344925436564860277177, 3477128595951849914, 3152869422780584379, 265993936614585940421546430, 305895129814099975651365313, 247859604923169672389890501, 4053730081182060999, 4017683676405633481, 249064399554942679363555786, 3477060403950784972, 4341751545293312463, 4485866734979125714, 4557924329017709013, 4053521163233530327, 4594219241405682136, 270822703088766561677218265, 270827720639183407694221786, 270827720639192205934727643, 4558190431501816284, 4558137654943683037, 4341964872829899230, 233348658525275176330891746, 233349839116895893742195174, 233349839963572623687848425, 4594219228520780266, 4594166451962647019, 4594096080531952108, 4053664118804058605, 233349839963717759760503280, 4486080060905755121, 4486115245277843954, 233349839963717759759585781, 516799996498423, 552017923084792, 552017923019257, 516824960995834, 212796477500573809400779261, 291385954159664306829431295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 69123845156918519945873519431908453420465558570049523748701916327335531773002598398069499160130986854534188037639687743703086531404794372377032180331104214811015678415145935939795939739397528831945125795120103161444157196288613738256629020224160027874651219774928050760928416865635702264909244987494785065557697646731007194454792191882162970149291372331466102418004663254282994213890407449505955798310374516242670891412368848698760651629077017235749646720412109818944112397454285575392984554402394431960533988628501023760044787130070826303703327300354442837942681977563113842992457126107052909339913561428729060628382001965134556129568055278654398504482027559156393301288162229613362717331317877384907533265463994145564545750261054759609827223852891252521318945993575833668372966996076420607607829812322457232522815674406424737496520463605050443043601839397589986769053398496921463858339649389331359058058623748072283503617919008169892276110300419456783576222579950092356631414401807271295570198753537456905040043548106532912784378455234906332058233506886036017436881041248973010084352954875558684592895684209499956751607738446571745503237951343433197363441215929063687260325978232661849316981193777722794574421164154859410233358319942445141522744824065647573621886659528126428617300413033663164478408513802986077511784941014340608101187084023580303035139525537619380114023674004691156683568675476281795559276147073720309779928146149841438221403546573202175388182184200866395170749700050110385575892622362362979765103123591422113543203206788577404353595253351957425048731102214586362175413011023183978098045510821133563426571249363638228195553774553435803206515784439433563462853409104655413592730258374810006860071355163423350995962097508000368691498922040657468845332806755471110345472132414531993966985685789673845396301516625538296770701782401157193069366544753034815036434306141950132349522033181137107716459335019915421317695175750851322042561704966955755851113726171652303239624620334815923173168691013834912595648279697897119898762148165359145815559085840848086835155123753686600553307162817450728836083200250942511298240880674235805383004530655682603256373381744610403253168044521940291107356741089692518490586296180005210301578383732695147613352988789526357168610915113706464890927370694059634137433065522647425029943521358451073262162021973508069119301467915720437405969013586449938058141608121329305596197825500420386001289873853598194009016271229326716230684944482606249051281214077618144810875884325026851098685252124267769824293296655830553042281484862389742681847083600682077332544603844334748671979161244350883903511271239837445268585926597028624224395045552705812052657052692051185710430537981907251717185009076309896367060185746290571734087767366449076654256839264362462728347217677538696254483631198247476853185302174660515799678139405294454523142599075320130305454599967799429814339225494440099778254901968691751510413733062292333832500123375909722236472890506425475293887904157931654099154314371798471333480663849990124873365467327140441398947778192828023366340148361661026005784840037244783734213377753925623334911490224258839371914658562214749889094331480811565055455779275290424604941392202269499051156592701347116539597234232023626049736064220311610693809502804745245877815943430511443257967548712531337117382232574430290140395288451772496591274686448228720213051246643890632658522396156613482057108236601137304982433375771910618996107030230885643935527859686392919169134280569227490312374946876748554889049816128636246147965348508103918718016608216372960829189935293039809311212327815481461531086067035052612870684867843227872231371913853330544626814842469374395753713404253184370701750998779976805994624803364650231131738293496580373135718818097435573585237231258192863416007152898227587212051141903918739372633639002203534813917339063158182327168644578244316302881366904942693696671580311093979505573744057427503699545675667864774881846129508553026631222163648810279027411182375529155628334689157355764173601689123898055268520882621536653322445974389837792877581573374370748256741826544427083495112758739352460441016451727362)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [291385362854904694544306688, 30403837339693423727105, 282914026509405436859716098, 52347212291, 278083342348904531904107012, 301302427095557, 367273124762118, 3621195390216507912, 3873289212376322571, 508019203052044, 3873537719454077453, 4161798899648107022, 3152761642992210449, 3188933394777313811, 4341859297432834581, 4341859302264738327, 4341973663553557016, 503607467577882, 4558172848978792987, 291385362854944276962906654, 35567646675640582181410, 4558172842536342051, 4341982442735145509, 4594201646534693414, 534393791255080, 552020068602409, 4197796880008286763, 301301888586284, 3152887005572305454, 256318839808277193062748719, 299849320268703838433317424, 323269841064498, 323262324806196, 4558172847905706549, 2828601423183876663, 3981527325837234745, 291385362854944277499777596, 212796772684406630702879295, 212796772684512189188772418, 362874539741763, 534419294786116, 292586909724699240042205768, 4486058072819372617, 4486080063051928138, 36748238313952327275086, 4486115253867778639, 4558190440091750992, 4594219237110714961, 301056769555976501121028692, 301056769555976501121946199, 3873559692236755545, 4053712508591805018, 3873498143476355675, 4594201631502307932, 4522025256651919966, 340885917602399, 446439033868896, 446439034786401, 308312981489358031556678244, 308312981489336041324122727, 308312979813996979942298219, 4594228033203737196, 272041074794129879372698224, 308312981489358033704161907, 272041073154819615009837687, 272041074794217842450403962, 272041074794217842451976829, 2864359737657856643, 2864425708355523206, 2864425711040139913, 4053589348255273610, 272040778006914435657011854, 15939103882355078009491, 2377122958768657448376967074452, 234551976624915120000733846, 272041074524001864809747097, 308309291834298509080171164, 2228539919545709143039842620065, 33945864629924185707171, 2396847779158969285203496407720, 291381378322215349620380330, 282922587906628354269844140, 16235098453261743985326, 304685908990807507264410288, 308310030028489985219564211, 20447125243694673370006793206764213, 37635519722441945354935, 3621195390216508088, 220046933040951855833354938, 108727014124, 37488107866465586582306, 348888349515076529739589116625270204618897023143922474791905694578, 2406823850372786739740524811185, 291384920655607424170365874, 75276255666082669090106685594432827295690744599491, 353826068733951132006757795570294397656192954608948065753855824882, 539839732961441156351532793054592549511386250734216327488371753031595429311414912149043920317170009412607]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 75033350998629042587907526699908923594930846123817639404065950058880210444390261057911777588828432433474463471962005408411729807710802922926214478627375131896610459598895082461499598861221999843489560191501512884865890103396864182055016587004513014988914766552249520394277980813538834369637863207163785168677718679279348106197242998683171292475439996897521281573384822071888934515733064421913589033333572067438741461590730541020130671756207373581516017114067917927190414346287276525641876172848406004791641870905351345851388312566744832345205895545059746540033257912290107073391725856316646150364962265691408991322192561996756893221214206665405108519756592857903858505673869482080857316489467664721304740537941132378230164254784046325008007670753110863405600529721317981969571007171423936854759385552440354314105915976184442699857569349733346281352315282617852846299364521719520393016541491240299399397872059303870587676724240765378441200827443485129709469356482240723711796065632347164872656488689381598619154468665264195476627518049130437418691540878723981085406838897722893093360818099832766826160943748336655365226591284039419254534185420153026330724626502341761077281457161933915380649279117629385991441125725773584023242559590015905318620881189722167116138739697722312490623380223160395696581310419865064753178299945311698079929226801572851411032872758551916475215222707805682176624293244511729310081858026460175481023021668373439482984040182316860676361610682820170383675696826109681419407109944425722274040551629096760234075749979303411971149131659271426058085179982011719840562051510633437511876573152242085634442706144637102483553556769841781344969806359797381363938153103366040116453347440539348706116943732061579117954103538899510133083705472808464052828908085851014308882914888410302831847437582704123323500174881537395003935438990494665417034830140409013737567998923065617083453109619984818225488865293968229430495464990249252603608294435538244696981815061128892374165651097483454301952952264168415451366468099768489550782531701916784786700335180534060239544512506944933677314441864711027950408261794626753033921196858697259234531919680408881740235532056373183066749905278509544766581862358297211095764361388423083565313626638092218261758034443898337575428902781329909894193627514323868705914385588873353970776691824028171231431981606293398244967662733657340374538491767084367626899728446156489923000804479941905521018289294313848895320716379919222835083274703970049457503591721032887971900090678078420708917414007362498339096056619392272821026257730491040109080123746271496584339724379657732837829300233931651798744749983243656459986726082735944025576107355408254051680333720044205184757486232842562102020621558575438993395018482018635470563901887584659402212171517435307928263466808188346984647986350321155829909026796607887930291720549417559173589712753900127267848603739770032610753078466318669987007262808572400094545845907182771624974899163826046155505746177237534277249151986322584861509277762452153292493389853463500060616040393789505472859376904197874170496611390665914689013414476206708123389110044751089787521932435556701976469880266087887317985523522483061922727428)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [258733444820523068240368664, 5198841534779616143399314830083701083345666848428829086798, 304685909044956281681089615, 293801739547441713743795280, 3852607235444216146285701436499, 258736986595385212958020692, 304684728507325957470032981, 107653272662, 291385362296497923705836632, 220046931996077146979832921, 292593993850884312383427676, 291385363161189052160971869, 391706724409723447711011935, 280500454911175230067217504, 9087509970536210232593884373226597, 106579530854, 116243076199, 2218620686590602464784986608744, 87250408553, 291385362836929878990296170, 104433423468, 292593994463545386056619118, 34535655966783263020143, 2466219569909628286595089208434, 301052194745409831873320052, 2674048419359713489010045719670, 3278875628845798520, 20122250083499888066106164563645562, 105503954043, 34535655966774136214652, 209165567466592677336093821, 104431850624, 104433685635, 211583419105821930853667977, 258733444820523060724110474, 31581942856855409071244, 107651437712, 301052194763446221152228500, 2119596364665736589927902811285, 2297839181092871245626539840663, 31584537062195054711960, 3188786041964663961, 35716247600687834797210, 33945720501559152022683, 34536016320732474971292, 33945864629941367411870, 35716175543093796869279, 360268454363168795296863393, 360275537912893099764683938, 391709233311052451495187620, 391706724463775440139621541, 391706724319651455163307175, 290176142427711271539807400, 290172305396932324815770793, 440065528586136245032621226, 308303092899627419288704171, 2495986968224159184870197040301, 18986613474358100869604169046496431, 33945864629924185969840, 116241962162, 3218781935330101445537349833909, 27450700873069553456311, 258736986595160912585757880, 2297835554463022383109604250814, 3882332305563242260259498824901, 183778271495504391968330952, 16681610829743709939114404557956194726161618129, 32912360258573954290910, 79098559016295365395393277477484139771, 17120560321751810643199, 634624211145230372138529477899664484294383743265052037, 2119564931708658450109307688327, 1802624475472306247728739587464, 308309292104514486720828809, 258732557214833410386105739, 30403837407873883903373, 30403837355086586779022, 20609156698448013754808762699814287, 28484096845770111620497, 73780997946521109563252825722102125974, 34534304642769916171671, 272041073659222773275334040, 37633682029488774288796, 724411928717854246621735497181678657805173969184527774, 168827533999396633696207965519353320866, 3852607236182085909234083796388, 282904876023585360170096038, 249054952732073586443359656, 2396927582432289169905761916329, 2040335549789526728368686798251, 609858453048824120306032950860796936721837, 307102580074502018217416110, 2386991408870995388507252495792, 31584537114982352098737, 164843095772043097373062963086248940979, 30402648404789525943732, 154207811294008939155955881637486990774, 409777241224163171350214514327099742715234804310306855501235656183, 1263270390120689611168203856149245415888380, 93181434902795462906462125530224733766179349009919]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22338678817773483064235302739460043598907985526706471659515739381910413335320829059915265357839338167204397800672319692837157726477595783641450904306364115339510656968973435211358998611078582368152045866327512346448995975582377655597269921485877518018226375311529545785477745922658805262402416412124761435940197295626933278744768523820628263045602189259192464076903575267027917567178920858031142425892945434895458901443492754664162638217675472977095871180548256324865882003455032655055423209872009506316474328614344755660991816560809267315217603842283821099728508943210876911293344076913564266021945090375917533798738488370990205741341940260734479472176839138760692975200884564931165280245088266720258192898575660507507018230272230142394544784541729979298174081223936334569309938720727015425314892420602948824641993363039672800086475286467113303669122464870638042311059341649562255150826724844570341993402815614031065873420723372119421423165085044756813937241582252399289903213942776487098657597843764857168438480114596713075431074596603034798436532435371348149915326024982353743683868927505741905589093925415703764280477696873690956202060172464047290097097996491444229809750577158424231283974987416297655703093220897996781195526392701456248905804079955240041944419802011376096938301925583856198959695979110576831334127925483717431107725418695967394203227919615331055575822744863152514818406235518527481881750165662330487233335520854195196581266849366542712450184170736932713474165108701584496384384742879270577107609488157818089037400603000630513817350788983566415085641025001365088210705981260866533246372593423605113903652392079686370654648864595231743422331136174481381030866893522084728968610218158265274854209955727720518182876744873544916666122866393586736140127891942727679372253994621960830369978047548453563229510164651756738466484590923821399831915032351513109159242378059313820618249935182174047568590232569136020676172562694896736635264202832357854984825955728207779953554189377955028381037183567901709802405038297885758460516910746201059253375437065866468444415808347684758117291830732958730747451580084874974279962214569390447186354646381288477879786286941245143535619458963200142321544308941366394522463476947208785099916833041667964149057673793741291481511695386344601498161910926592828219415287424714284072934140675720869146448646561261590452557726029297700851336944953428915394976560939071605494733183196853023358457589882593909113596579899558561408730476695181127148144222570361531064602325734780784236035136711319403376422302863689923007477563471072645509651951853894390385744907937336720541905061614245899617177291683863217245392383224391432099747759630204699565598514130170602131177003251068759606078360891112243049540442166480965146076596006477616293643154973816512587712797795368827578315918468876510691990836228608964598465301249956018574929805540507715754321415218426426656777125852147796227262573277820276669727958752947523809584191098421192398498047179751511457514914326072444680212381708145323947390001809707244768417619474598714696845146486736091775494506515513317031535706486204664112707713278767195714153233599901615797753631591741706031392845707512714241559295318274493362509647190020209129353443236216709934754967673137767164770817804902963709450968678103826685552646436854092854897721574526095264318061)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10259584288960772361185136465610933783543322368, 30254624028460604364556, 50021145469099139428861465007293616374210787259885775223166775, 33945720255251365959482, 258733444820338342770448202, 327633655970148101451585355, 30402216010842221778865, 370281114307004531808194617092343549285540618029936276949183141860, 1099422539754488966100686378983, 10036489662207380104647003542557593510584162285, 470289707238377656168060913, 183769712350327597370578932, 195837943910365640820664228432954940394389717039065757632470063103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 19614505342103458920086774351124796479302571821270501442928261843718533315922335124653426059229491776005280798419052471031598451440128580319686687219997331884766322221479185870617981361556436722624324808707467441307220653956915736802044540441790972443815736666662216921406162382974510173315932209076363714636898119884501730529762554095439411953209529109526129876965456462563944836687612454219623107134027542210051199699140316080924532407183704672276250016924946781263193510651549546329076850589518821430451362741270194408756763838158239562069713127875839414393587695459569645756636887615571128210321941244688075655457898789730089418723419673377260738224143260682628653056483245078019201980763666342550584728883480999552113107723284810233326563932397376959045045060384937607491763401257021408026066613138906570423991647657919401136743889617722283211549472361148180434825242640780466129081898518410822317203389731827028815350502608485714470068976495377988904837855872487875167637928796815749073580450981152350348441853638021227079880684804685903461938854139543714593581194717857842447507903095524216814864176823605633846395320698634249345169012294427736658726418076095806401733183019374654430457165275787552712216902064739083883405958337022134550966811183390978602825395478540489800798446877515053333841695149979356597190825298961458396489897895037507877724284355448233396834134397088849846277483213216488720796177102606677146920546369945456004394376558816546111215430408980964271784685923061456584049804788528731030043248559645628882964218646171655567212615604369327169232024899079890181201373212861755146423939273624798280262727794890485900381123336384794711397434909141331234251652226224951163553419042680692683487623779629341640752900288210049611071230388151143070188124069155461906924693831978088675476620351061944609835540158356988699729323148247103473150948702466376798739652841025785763999371774380206699983133997217310938222935533180305698403889469311070479374817314904722103553228728214227781733151393439945265017224725320265039061278144021832891926396582059475491975651724891793551563542913357762184420279470041197835707976257056714921986183261005295320756866172675895318575384195387506963333025586472038928129295555393134182933202293703054202687757199876246500110956224282880513463580434044025800167577441123556434333455514456846953569759656795487323463518231781500736451942885799431723499874247331243109989714791536400212271802780171181944468136831136686571079484577736273767700198854500112351476892465531480109567867378080553876426955238068552005609120334434994636768189820499986152110720255555239645634055527886684821582889709591852437598487511126719395828054153657844724404546712508731171680080290108357494123329727973914322280410519472042539267908856300567672243043818858126646446288770457279575930365547959272339787123614522242647068275687103505649461838625925066629814397371595743413737452615672267389)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2396934838643790280640909678620, 26287092325456124880535464565970980, 16234233762133288851494, 243020065370462160782006311, 10466802967356610402755009189419071, 5517618571326204069233436119207250391865779247491697776776, 291380788062413997530978441, 3350933222883727500, 31584537062195054975119, 368635609749829999147358908109369154918012618834324093552822753492, 42588909879845704645811216522641801879784932402204162734332138, 370283123323018474521947316083581497497378258503791398587896076523, 183769564091808072587483386, 5198841520162235667867362561879293358265060643630548949247, 3711405942435420417, 370283123323018474521947370554016429203381568246859257988885420290, 23413500774109570158579025789731828035715143471923927738198586974789867889, 1121688328515942145607639565470190017091986, 419648862448243864379621068928868536383454388673974427784084625811, 370283123126841085993618665216363393297996366878844363336313117093, 2858093356214007631225458361133630032702339033780542864895629326719483, 45200331336304264181343992713151043518756663051868158818687486, 2525623768309483317307534318079]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1444428847560230849482349685804246907709857661503532817998874758229061513792623905626906407952233865681269974965726856105842670330199257171980326185107683037667091065153939114426534430845190923908214554921819516440351383657542705949097071062065315137380374475461555693756957431998323489298233208134647112480827631058078693771755978426747549260444784530023445153204480738263013179728710957913579629012187853519222731142912781116308444700128674396100298210337199538964533470778663622206626966895648047548214447219674075297327610519703269680921624815174336324065548289929167297322390055183275690374995086902431092421649100105514679698461551227688225520535484970275613665069365816940386839750727313123910475954774089505098208406190240331811555017808532737272036959320467150767973093042729211085928893067282364045347381843057654602912204084916622692432308419837238965210303693284336235738621593644413867432059216092796169270153062088846050854492131604699437242795964438093286994563106340198132671521143227513447199304057979595947284270016029100545798218744121589892599117839736378270806568787060336241965999465459621213010358238164847854129532526298976827605472035909779709339328798904427206743727324260151453150670258843445743529910125872945993186903056273859631704650462456568632995315081139712119019733898145486163341703669121067538755748704001871923312965244777319614886581395111141458470575696594340942156514232588930454285557185125064941865891418837840674532184227226355132608459556479797332130291912518170858937512237866097446851850822039068655119291849260826587057007581409829192182379336380120318496244385277010975433037526179582631471366338592645507826086751499967362313256531830964023373632025586591337682822671261318621728454244895094699978556808902400175301657834326557265919629272693781772966384703200189516023120915424604073518175659228706692798727739601543445768274471780655569292845866767262720837845036146900950605986224896409419739610589765988341053174035931957537213783741586231395534209126902779496510482336222429372244939475022599596770074374959556205762804173138583829704193491708986731137991323861670234961153694471050377406487003823854443046462763671559210791381384681075423648346516373545913104033393481327689701505743589872571772148391632199645142318182934361773682788117320805914112700823582955783712350183614888451712453316246305966844423507573424059848966583235144276277133668610174803663611202701353226008256720084387980742125734240835094021348361442358572222644734558787372582056404126355521996248566694591104476228031086492365015925749494810899219789648230051189195602522174937939476295875285852458835112383442512494558447320241206240437545817255886802079660620453752282952289135386321361669162858571339607311806574083907713076151085361948044316399660390772422439633202985066438196723658567929962057380915653923727176816076424643579221358829448905459691205621152311032468529038648572864141251658398081599068251294243726049617684404435781187195473768303801315740368976)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [42588909808009976613900915793828798277710449943562764694231685, 50021145469081235230977350250179137558714629823238699198356105, 2525669707490772845584223017827, 1383072381694380165897003770013390520392594, 42588909733172688701922230729484904359355274687527133540424651, 348888348534150665846503785954795498535017459267198488153220881375, 348888348534150665847485062301667653827045727992500477916235602931, 1838069175391282373043769759587780753854450090473369574163114433896334420429151221, 169496935458162696437331054761919552507, 763345238173147928801277801450486362316245710950800382, 308308996704365941692505087]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 27882515428112644641926330972972500828889421315472954498519512261442195042783167826896907845731496434268423718716598999140372167933539949990572466815682149861457717484979872205680073782823422540741419272687308156829816391279287342022149140475713107691838060254019245382755828155896362672391909949975792453478594777999329598889185195179580596030420456609097269957677895661336597457389427790501918850350351611583933129479851971272359978872223624138120189116399434413328938244444362960790901074993699379975832457834990695081388710601873068307375631577033892044065365645282041219168175335784526164071948890919403853843389986999512219242794299487034197350503012529932762018260778535318789539090161345312865257939106160915385903669199664287365812345924659920429467591302835262069982869506556102473865076310260549550312930158802944285796456384427615663001571862069813152710362544921878480612353546180962386201805160628982901824518309339079382849944708447605167756525432019968381234547212034645760082617569320565014796736818556395120027609878873259963836827059981623507954029892689571398858002539926997420209282260124409353331304176475503525621434698211060588896309076074413864436008793076378918405693874021304635966994370916490506003635082389564743185788302720943404063333474999570608939436745078306643105592117430313941792882562851383068222877817457408623303699603171179811139394300845017237004535481698843521117397455862674390181793361393676988683787900840869126648859846980213823848305821824674022054061246017026235180120659560655428806330119942254729703325576205485208771689384288326677900824219894861134390131859993498279167812529047879414619389342119058685886223962193328538937757919655067182769889132277084978403047413666860969124320443196647533522958666260555380663526041227822198505771893787642483991425012185952167302866033155002949214028823332964459095601579254058028761912672936749363227684921737034295921132198690128564596198521522700982243394044739198860315637521773549493524574531941015795221015176318562275761726933374609347992858042792278799492375853894367391551827706981800042664303699265526370769832877499537043352601986135451313317289104186948760525895159879340227281678452884774925952183280766222599331023967453163695769173832670825207640505162538714219587681821999296290662102705196683265190072115231466464804292843056068935430482179412989846916400152301850893622026712536872859942859125461485481989498879008488422376223156754461526276074569021188103123921346917390121032840330518539112119820366189017760116575315014203058110006676095192687317550543616308812515357897234306578119330434688739956621170078952542931301675868243664012737884645095631742214951883229297770503694805051001555175322613037982568697787701625387788790490662959959137851162063116780405329838462206989344924075303001075453659627895812048829731040983155594017584217210023222529460513964278163037921119354010156449541338775607907488080631921749568470436185016836755974981749968621)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [77468775513205461271195195917281648559397456485732]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 357 s6 7168 (Replay.Compact.unpack 357 7168 23602298444901681206259722981690772318563213061890554757494725839297793345758895298075254335637194698754412799155626072928746951411911746158099795497368890738097054568668887653253110270845666601074495359975196526166683556200790166453872750175809753651101946677076072733813300522683387892203831061414937889057849079013544081619884529203562545652254435720819877824313237180993749338826356406902427021189942629080652912047357499426006153470192373148325434478349604813598299833481231950365340235995687998316222891606796803360858913883232427095835022551224266438218845503970374626299653735858610830391984769194557935207844844774173202393111722803019834892190769195751333163899400265510636017612767425750891826508103768476785253272445047828845014942507938483994205685058907305707583189859620473800717045194960750688042672009451149984274855211914103133995537920850073628723651700161804073734143277713777927528881410257252164326332212551322989009889695918240347811309186969725932603826819688621448988705262873226581870296834356648444224306956875143026682710448304465827074745455197174315946229802357750077136818715133384464309298369508643041216219030910254112154066947031728575128868048358622055940361280923167524122550079617825968667431637002896294606246001996354221095551621534245396320406535297366949561039454906913165487653905039083196345577018541630266500493871273525418711116118778434924344463606865891245040392607105274828182842420829453374990052311889774433873799653932843761988808372119767980523230893030222156528232797469965477970179847837434421550421188452362121522202664329940946539220381238448689994037011240547698732022114260489329815772619494587451407948523395035117088575919702104681076347873524598707705445222081079654427591239342640861354602718648585874206180866902369223787190553044791398416439710334568669852964769318555528624617607679546679793181142739387259241132898631280399595148946647513401577616796773723257064286315613272116651082262347941628948157561190418383045220441288697)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112256.Roots f) : Sat f 6684862264117399551963553075627689948620385893219931514117038080 := by
  have h := (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 7524
  rw [show get s7 7524 = 6684862264117399551963553075627689948620385893219931514117038080 by decide +kernel] at h
  exact h
end Public112256
open Q7.Orbit112256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit9 : assign z 35 = false := by
    have eq : assign z 35 = true ↔ Seen z 34 0 := cell (x:=34) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 103 = false := by
    have eq : assign z 103 = true ↔ Seen z 38 1 := cell (x:=38) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 40 = true := by
    have eq : assign z 40 = true ↔ Seen z 39 0 := cell (x:=39) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (6684862264117399551963553075627689948620385893219931514117038080 : Nat).testBit i → i=13 ∨ i=20 ∨ i=22 ∨ i=50 ∨ i=61 ∨ i=69 ∨ i=70 ∨ i=81 ∨ i=119 ∨ i=152 ∨ i=206 ∨ i=212 := by
    intro k hk
    have bound : k < 214 := by
      by_contra! e
      have lt : (6684862264117399551963553075627689948620385893219931514117038080 : Nat) < 2^k := lt_of_lt_of_le (show (6684862264117399551963553075627689948620385893219931514117038080 : Nat)<2^214 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 214, (6684862264117399551963553075627689948620385893219931514117038080 : Nat).testBit i.val → i.val=13 ∨ i.val=20 ∨ i.val=22 ∨ i.val=50 ∨ i.val=61 ∨ i.val=69 ∨ i.val=70 ∨ i.val=81 ∨ i.val=119 ∨ i.val=152 ∨ i.val=206 ∨ i.val=212 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit4,bit3,bit8,bit2,bit5,bit7,bit9,bit11,bit6,bit0,bit10,bit1] at ok
