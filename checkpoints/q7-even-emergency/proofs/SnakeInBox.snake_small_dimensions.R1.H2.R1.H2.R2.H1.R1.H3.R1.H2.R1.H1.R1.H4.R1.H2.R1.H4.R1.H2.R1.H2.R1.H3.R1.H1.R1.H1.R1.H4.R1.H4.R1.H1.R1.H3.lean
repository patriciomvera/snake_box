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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 9866141827) (leaf 37934023614467))) (.fork (.fork (leaf 81922811273347) (leaf 90719709601923)) (.fork (leaf 83022322917507) (leaf 83022725570691))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 40134926082057)) (.fork (leaf 7379382255801213173892) (leaf 8247209713667))) (.fork (.fork (leaf 23640506720259) (leaf 94017841881219)) (.fork (leaf 94018647187587) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 42333143965709)) (.fork (leaf 42334217707533) (leaf 80999653353768227677749252))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)) (.fork (leaf 1171471) (leaf 25840603766799))))))
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.upC 4 0 [5, 6, 0] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 20] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩, ⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)) (.fork (leaf 81605370723245044590043142) (leaf 1187857))) (.fork (.fork (leaf 18143082831885) (leaf 114910844559503)) (.fork (leaf 114910844690577) (leaf 98416291111043)))) (.fork (.fork (.fork (leaf 98416425328771) (leaf 7822122132367603810436)) (.fork (leaf 7822230220957885309074) (leaf 7822230218758660702340))) (.fork (.fork (leaf 7822230220957885309060) (leaf 118209782210711)) (.fork (leaf 6715326495144419672198) (leaf 7896026205551489900690))))) (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (leaf 120407194837147))) (.fork (.fork (leaf 120407060603019) (leaf 120409073885339)) (.fork (leaf 120409073901723) (leaf 1286173)))) (.fork (.fork (.fork (leaf 33537319477261) (leaf 121506840682645)) (.fork (leaf 8117414157133615939724) (leaf 1302559))) (.fork (.fork (leaf 34636831121423) (leaf 105014166282391)) (.fork (leaf 105014166282383) (leaf 105014031999119))))))
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 2, 14, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 5, 15] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.upC 12 1 [13, 14, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 4, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 9, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 1 [15, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [15, 6, 30] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩⟩⟩
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkLLLL m, linkLLLR m⟩
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 1318945)) (.fork (leaf 18143888220177) (leaf 53328528744465))) (.fork (.fork (leaf 87046201075363972919820304) (leaf 88521357631633)) (.fork (leaf 8264866511433774596240) (leaf 8265006124671624741008)))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 127005338443943))) (.fork (.fork (leaf 40) (leaf 168)) (.fork (leaf 12416524455) (leaf 11879653541))))) (.fork (.fork (.fork (.fork (leaf 12416524453) (leaf 15637749925)) (.fork (leaf 12416589993) (leaf 11879653513))) (.fork (.fork (leaf 15637815465) (leaf 15637881001)) (.fork (leaf 70124486732194071539122312) (leaf 1400875)))) (.fork (.fork (.fork (leaf 90067113590792198824411146) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532267569981440010) (leaf 129205167038635))) (.fork (.fork (leaf 8633913991695816810658) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))))
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 7] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩, ⟨⟨(m.pinC 19 0 (by decide)), (m.pinC 19 1 (by decide))⟩, ⟨(m.upC 19 1 [18, 27] (by decide)), (m.upC 19 1 [17, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 1 [17, 27] (by decide)), (m.upC 19 1 [17, 51] (by decide))⟩, ⟨(m.upC 19 1 [23, 27] (by decide)), (m.upC 19 1 [23, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [23, 51] (by decide)), (m.upC 19 1 [27, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 59927477723149) (leaf 130304007577771))) (.fork (.fork (leaf 130303739125925) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61026049810447) (leaf 61027123585039))) (.fork (.fork (leaf 97318524510351) (leaf 131403519221931)) (.fork (leaf 131403384971431) (leaf 8781505959783715618958)))))
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [20, 30, 6] (by decide)), (m.upC 22 0 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 6, 54] (by decide)), (m.upC 22 0 [30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 20, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695639569) (leaf 97318524526761)) (.fork (leaf 106114751783081) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132503030800529) (leaf 8855301943827497320592))) (.fork (.fork (leaf 6863008549520194945170) (leaf 8929061901273753084066)) (.fork (leaf 8929043885775664726162) (.fork (leaf 8929061900174174208146) (leaf 8929061901273685835922))))))
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 19] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩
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
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 101716973740181)) (.fork (leaf 134702591025331) (leaf 134702322573461))) (.fork (.fork (leaf 1499191) (leaf 101717107957911)) (.fork (leaf 105015642841239) (leaf 100617327796375)))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288703145)) (.fork (leaf 136902151184553) (leaf 1531963))) (.fork (.fork (leaf 34638710399019) (leaf 105015911276715)) (.fork (leaf 105015911211163) (leaf 138001528610987))))) (.fork (.fork (.fork (.fork (leaf 102816351084699) (leaf 138001260109995)) (.fork (leaf 9224227824150619963546) (leaf 1548349))) (.fork (.fork (leaf 33539064504365) (leaf 33538661785629)) (.fork (leaf 95509714830349899919622172) (leaf 1564735)))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117023)) (.fork (leaf 140200551866527) (leaf 140200551768223))))))
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨⟨⟨⟨⟨(m.sepC 25 (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩, ⟨⟨(m.sepC 26 (by decide)), (m.upC 26 1 [27, 24, 10] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 30, 20] (by decide)), (m.upC 28 1 [30, 24, 20] (by decide))⟩, ⟨(m.upC 28 1 [30, 20, 12] (by decide)), (m.upC 28 1 [30, 20, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [24, 20, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371806279240076607646) (leaf 1581121)) (.fork (leaf 70922862583869) (leaf 70922862583841))) (.fork (.fork (leaf 70922862567457) (leaf 141300197695649)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)))) (.fork (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 54430456635395))) (.fork (.fork (leaf 124807926014083) (leaf 46734412161093)) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 127007486189767)) (.fork (leaf 127008023109831) (leaf 118211393151111))) (.fork (.fork (leaf 8486466154191170060422) (leaf 1646665)) (.fork (leaf 99135754527527676485877768) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668971721) (leaf 1679437))) (.fork (.fork (leaf 59928551661581) (leaf 1695823)) (.fork (leaf 114912858300615) (leaf 122609573945543))))))
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 63] (by decide)), (m.upC 31 0 [30, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 34] (by decide)), (m.upC 38 1 [39, 34, 46] (by decide))⟩⟩⟩⟩⟩
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkLRLL m, linkLRLR m⟩
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 131406606508239) (leaf 131405666967695))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 114912858316945)))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556881) (leaf 8855446076609772716176))))) (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 1761367)) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (.fork (leaf 1777753) (leaf 53332287332377)) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 136904298930391) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187708924056)) (.fork (leaf 90) (leaf 218))))))
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [39, 34, 54] (by decide)), (m.upC 38 1 [39, 34, 6] (by decide))⟩, ⟨(m.upC 38 1 [39, 46, 54] (by decide)), (m.upC 38 1 [39, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 37, 47] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 55] (by decide)), (m.upC 39 1 [38, 37, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [43, 33, 57] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩, ⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩, ⟨(m.pinC 44 0 (by decide)), (m.pinC 44 1 (by decide))⟩⟩⟩⟩⟩
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6376104027) (leaf 14967087323)) (.fork (leaf 16846135515) (leaf 14832853147))) (.fork (.fork (leaf 16846151899) (leaf 14967070875)) (.fork (leaf 16846119067) (leaf 75566055071195379099320474)))) (.fork (.fork (.fork (leaf 53332555817037) (leaf 139103053766861)) (.fork (leaf 139103053766813) (leaf 69825498701915))) (.fork (.fork (leaf 140202833862875) (leaf 122610245099727)) (.fork (leaf 140202699612375) (leaf 140202699612367)))))
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨⟨⟨⟨(m.upC 44 0 [45, 46] (by decide)), (m.upC 44 1 [45, 46] (by decide))⟩, ⟨(m.upC 44 1 [45, 60] (by decide)), (m.upC 44 1 [45, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 60] (by decide)), (m.upC 44 1 [46, 12] (by decide))⟩, ⟨(m.upC 44 1 [60, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 46 0 [47, 44, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [44, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 38, 62] (by decide))⟩⟩⟩⟩
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 1843297)) (.fork (leaf 70925010280481) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025179345) (leaf 123709890961617)))) (.fork (.fork (.fork (leaf 141302345474257) (leaf 123709890896033)) (.fork (leaf 141302345441489) (leaf 123709622460577))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.sepC 47 (by decide))⟩, ⟨(m.upC 47 0 [43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩, ⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩⟩⟩⟩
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
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 16309346531)) (.fork (leaf 16309379299) (leaf 73148646198864834995962018))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (leaf 64328209031237)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 134706081079523) (leaf 130307497681061))) (.fork (.fork (leaf 65428391780451) (leaf 131407143526599)) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 9150666052579048063176)) (.fork (leaf 61030211084387) (leaf 61030076801067))) (.fork (.fork (leaf 131407546245347) (leaf 130307900334251)) (.fork (leaf 131407411962027) (leaf 1941613)))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))))
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 33] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.upC 52 0 [53, 54, 48] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 54, 48] (by decide)), (m.upC 52 1 [53, 48, 20] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 110621361578709332567834702))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735759)) (.fork (leaf 140203773485263) (leaf 140203773452495)))) (.fork (.fork (.fork (leaf 9372026984762366017710) (leaf 1974385)) (.fork (leaf 70926084202605) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107185) (leaf 141303419363537)) (.fork (leaf 132507057856721) (leaf 141303419347153))))) (.fork (.fork (.fork (.fork (leaf 132507057660081) (leaf 1990771)) (.fork (leaf 65428794531939) (leaf 138005152948451))) (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028083) (leaf 139104933028069))) (.fork (.fork (leaf 9298276040563618513076) (leaf 9150688575524852891828)) (.fork (leaf 2023543) (leaf 66528440377399))))))
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [52, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)), (m.upC 55 1 [54, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 58, 48] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 48, 40] (by decide)), (m.upC 56 1 [57, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 61] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRLLL m, linkRLLR m⟩
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246))) (.fork (.fork (leaf 70926621139061) (leaf 66528440393817)) (.fork (leaf 70926621139033) (leaf 70926621122649)))) (.fork (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 136905641238745) (leaf 136905641107641))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 140204713140443) (leaf 139105067229403))) (.fork (.fork (leaf 139105067163867) (leaf 139105067032763)) (.fork (leaf 140204578791643) (leaf 140204578660539)))) (.fork (.fork (.fork (leaf 2072701) (leaf 70926889558125)) (.fork (leaf 70926889558077) (leaf 70926889492541))) (.fork (.fork (leaf 68727329366077) (leaf 141304224719085)) (.fork (leaf 141304224653533) (leaf 9445872513900345131228))))))
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)), (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 57, 63] (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 63, 43] (by decide)), (m.upC 59 0 [57, 63, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 60 1 [61, 62, 44] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 52, 44] (by decide)), (m.upC 60 1 [61, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 52, 44] (by decide)), (m.upC 60 1 [62, 44, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 61 (by decide)), (m.upC 61 0 [63, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [63, 57, 29] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [57, 53, 29] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))) (.fork (.fork (leaf 70927023792239) (leaf 70927023792191)) (.fork (leaf 70927023726655) (leaf 69826975227967)))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841393)))))
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 58, 54] (by decide)), (m.upC 62 0 [63, 58, 30] (by decide))⟩, ⟨(m.upC 62 0 [63, 54, 30] (by decide)), (m.upC 62 0 [58, 54, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩, ⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 70926084087873) (leaf 116061638510497148659564608)))) (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304224751857) (leaf 141304224751841))) (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506746634698944)) (.fork (leaf 3187075) (.fork (leaf 3252619) (leaf 3285391))))))
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 55] (by decide)), (m.upC 63 0 [61, 59, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)), (m.upC 63 1 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩⟩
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
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3178765)) (.fork (leaf 3260685) (leaf 3293453))) (.fork (.fork (leaf 3326221) (leaf 3211535)) (.fork (leaf 3260687) (leaf 3178785)))) (.fork (.fork (.fork (leaf 3277089) (leaf 3162411)) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3326251) (leaf 3178813)) (.fork (leaf 3309885) (leaf 3178821))))) (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (leaf 3293509))) (.fork (.fork (leaf 3424585) (leaf 3318163)) (.fork (leaf 3440993) (leaf 3473761)))) (.fork (.fork (.fork (leaf 3162467) (leaf 3228003)) (.fork (leaf 3309933) (leaf 3162479))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3342703))))))
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)), (m.bitC 5 0 (by decide))⟩, ⟨(m.bitC 5 3 (by decide)), (m.bitC 5 4 (by decide))⟩⟩, ⟨⟨(m.bitC 5 5 (by decide)), (m.bitC 6 1 (by decide))⟩, ⟨(m.bitC 6 3 (by decide)), (m.bitC 15 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 15 3 (by decide)), (m.bitC 20 0 (by decide))⟩, ⟨(m.bitC 20 1 (by decide)), (m.bitC 20 2 (by decide))⟩⟩, ⟨⟨(m.bitC 20 5 (by decide)), (m.bitC 29 0 (by decide))⟩, ⟨(m.bitC 29 4 (by decide)), (m.bitC 33 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 1 (by decide)), (m.bitC 33 2 (by decide))⟩, ⟨(m.bitC 33 3 (by decide)), (m.bitC 33 4 (by decide))⟩⟩, ⟨⟨(m.bitC 35 2 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 47 2 (by decide)), (m.bitC 47 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 53 4 (by decide)), (m.bitC 54 0 (by decide))⟩⟩, ⟨⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩, ⟨(m.conC 3 (by decide)), (m.bitC 54 5 (by decide))⟩⟩⟩⟩⟩
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3178869) (leaf 3195253))) (.fork (.fork (leaf 3277173) (leaf 3342709)) (.fork (leaf 3211639) (leaf 3228023)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3277175)) (.fork (leaf 3449251) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3244417)) (.fork (leaf 864785690750451747) (leaf 864785697394393132)))))
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨⟨⟨⟨(m.bitC 55 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 57 0 (by decide)), (m.bitC 57 1 (by decide))⟩⟩, ⟨⟨(m.bitC 57 3 (by decide)), (m.bitC 57 5 (by decide))⟩, ⟨(m.bitC 58 1 (by decide)), (m.bitC 58 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 2 (by decide)), (m.bitC 58 3 (by decide))⟩, ⟨(m.conC 8 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 63 2 (by decide))⟩, ⟨(m.poolC true [21, 31] [16] 0 0 (by decide)), (m.poolC true [21, 31] [16] 1 0 (by decide))⟩⟩⟩⟩
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 864785690951942188) (leaf 878307491996762156)) (.fork (leaf 1144021520621748288) (leaf 9297861653864642740240))) (.fork (.fork (leaf 7084324422609508073488) (leaf 9371720687753653223440)) (.fork (leaf 7084333429808762830864) (leaf 8855220860888101011472)))) (.fork (.fork (.fork (leaf 9150368766067990708240) (leaf 9297942718657935556624)) (.fork (leaf 9371729694952907980816) (leaf 7379562399781945344016))) (.fork (.fork (leaf 7527136352371890192400) (leaf 7822284257551779889168)) (.fork (leaf 8265006115321614434320) (.fork (leaf 9371810759746200797200) (leaf 8855355968876922372112))))))
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [21, 31] [32] 0 0 (by decide)), (m.poolC true [21, 31] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [31, 62] [32] 0 1 (by decide)), (m.poolC true [7, 13, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 21, 31] [] 0 0 (by decide)), (m.poolC true [7, 21, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 31] [] 0 0 (by decide)), (m.poolC true [7, 22, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 22, 59] [] 0 0 (by decide)), (m.poolC true [7, 22, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 22, 62] [] 0 0 (by decide)), (m.poolC true [7, 31, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 31, 37] [] 0 0 (by decide)), (m.poolC true [7, 31, 41] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 31, 47] [] 0 0 (by decide)), ⟨(m.poolC true [7, 31, 62] [] 0 0 (by decide)), (m.poolC true [7, 37, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371954874934276915216) (leaf 9298239956233342550032)) (.fork (leaf 9372026932528314974224) (leaf 9372062961325334003728))) (.fork (.fork (leaf 7084324427007554584600) (leaf 9371810764144247308312)) (.fork (leaf 7084324429206577840156) (leaf 8265006121918684200988)))) (.fork (.fork (.fork (leaf 9371810766343270563868) (leaf 9371729702649489375262)) (.fork (leaf 8265006123018195828766) (leaf 9371810767442782191646))) (.fork (.fork (leaf 9298239963929923944478) (leaf 6862972516317008347180)) (.fork (leaf 7084333445201925619756) (leaf 9371729710346070769708))))) (.fork (.fork (.fork (.fork (leaf 7084369473998944649260) (leaf 7379562415175108132908)) (.fork (leaf 7527136367765052981292) (leaf 7822284272944942678060))) (.fork (.fork (leaf 8265006130714777223212) (leaf 8855301941074556616748)) (.fork (leaf 9150449846254446313516) (leaf 9298023798844391161900)))) (.fork (.fork (.fork (leaf 9371810775139363586092) (leaf 8855355984270085161004)) (.fork (leaf 9372026947921477763116) (leaf 7084387489496965791790))) (.fork (.fork (leaf 7527136368864564609070) (leaf 8265006131814288850990)) (.fork (leaf 8855301942174068244526) (leaf 9150449847353957941294))))))
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨⟨⟨⟨⟨(m.poolC true [7, 47, 62] [] 0 0 (by decide)), (m.poolC true [7, 55, 61] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 55, 62] [] 0 0 (by decide)), (m.poolC true [7, 59, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 21, 31] [] 0 0 (by decide)), (m.poolC true [11, 31, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 21, 31] [] 0 0 (by decide)), (m.poolC true [13, 31, 47] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 31, 62] [] 0 0 (by decide)), (m.poolC true [14, 22, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14, 31, 47] [] 0 0 (by decide)), (m.poolC true [14, 31, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [14, 55, 61] [] 0 0 (by decide)), (m.poolC true [21, 22, 28] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 31] [] 0 0 (by decide)), (m.poolC true [21, 22, 62] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.poolC true [21, 26, 31] [] 0 0 (by decide)), (m.poolC true [21, 31, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 37] [] 0 0 (by decide)), (m.poolC true [21, 31, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 31, 47] [] 0 0 (by decide)), (m.poolC true [21, 31, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 59] [] 0 0 (by decide)), (m.poolC true [21, 31, 61] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 31, 62] [] 0 0 (by decide)), (m.poolC true [21, 37, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 55, 62] [] 0 0 (by decide)), (m.poolC true [22, 28, 31] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 31, 37] [] 0 0 (by decide)), (m.poolC true [22, 31, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 31, 55] [] 0 0 (by decide)), (m.poolC true [22, 31, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298023799943902789678) (leaf 9371810776238875213870)) (.fork (leaf 9371954891426951331886) (leaf 9298239972726016966702))) (.fork (.fork (leaf 9372026949020989390894) (leaf 9372062977818008420398)) (.fork (leaf 9371810779537410097204) (leaf 9371810782835944980538)))) (.fork (.fork (.fork (leaf 8855355995265201438784) (leaf 9371864829330008408128)) (.fork (leaf 9371954901322555981888) (leaf 9372026958916594040896))) (.fork (.fork (leaf 9372062987713613070400) (leaf 9372081002112122585152)) (.fork (leaf 9372026965513663807564) (leaf 9372063005305799114848)))))
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 31, 61] [] 0 0 (by decide)), (m.poolC true [22, 31, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 47, 62] [] 0 0 (by decide)), (m.poolC true [22, 55, 61] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 55, 62] [] 0 0 (by decide)), (m.poolC true [22, 59, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 31, 62] [] 0 0 (by decide)), (m.poolC true [28, 31, 62] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC true [31, 37, 55] [] 0 0 (by decide)), (m.poolC true [31, 37, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 47, 62] [] 0 0 (by decide)), (m.poolC true [31, 55, 62] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 59, 62] [] 0 0 (by decide)), (m.poolC true [31, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37, 55, 62] [] 0 0 (by decide)), (m.poolC true [47, 59, 62] [] 0 0 (by decide))⟩⟩⟩⟩
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372063014101892137072) (leaf 9372081028500401651824)) (.fork (leaf 9372081032898448162936) (leaf 1163278))) (.fork (.fork (leaf 1212436) (leaf 1228822)) (.fork (leaf 1310752) (leaf 1392682)))) (.fork (.fork (.fork (leaf 1458226) (leaf 1556542)) (.fork (leaf 1622086) (leaf 1704016))) (.fork (.fork (leaf 1769560) (leaf 1933420)) (.fork (leaf 1949806) (.fork (leaf 1998964) (leaf 2097280))))))
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [55, 59, 62] [] 0 0 (by decide)), (m.poolC true [55, 61, 62] [] 0 0 (by decide))⟩, ⟨(m.poolC true [59, 61, 62] [] 0 0 (by decide)), (m.poolC false [6] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [9] [] 0 0 (by decide)), (m.poolC false [10] [] 0 0 (by decide))⟩, ⟨(m.poolC false [15] [] 0 0 (by decide)), (m.poolC false [20] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC false [24] [] 0 0 (by decide)), (m.poolC false [30] [] 0 0 (by decide))⟩, ⟨(m.poolC false [34] [] 0 0 (by decide)), (m.poolC false [39] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [53] [] 0 0 (by decide))⟩, ⟨(m.poolC false [54] [] 0 0 (by decide)), ⟨(m.poolC false [57] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128, 39464570888, 151736094461961, 32988838858767, 94562026885136, 49666035737, 47518486554, 49665970203, 62550872092, 49666363421, 47517569054, 62551265311, 280497946928769688548937761, 248502781775906, 389274098110499, 424459007135780, 389274097192997, 530012123402278, 424459007070247, 389273560322088, 530012123336745, 424459006152746, 530016418435115, 530012122419244, 424461154881581, 424461154816046, 547608604741679, 25504419890, 59868352563, 67384545332, 59329318965, 67384610870, 59866189879, 67382382648, 302264220284761723038928953, 213330222813242, 556412214612027, 556412213039164, 279301994811453, 560811335454782, 490439906398271, 560810798059585, 3505984024444309669313946652739, 62016098372, 63089840197, 65237323846, 65237389383, 65237520456, 292594584795459331124432969, 257314983678026, 257312835145804, 261713567125585, 266112150573139, 248517815996500, 547619343667285, 244120844341334, 244120305373271, 261715178131547, 560818852565088, 556420268920929, 556420268658786, 556420267085923, 560818315169892, 560818313597029, 326421482892980178360176743, 3624840776063411265823424483437, 47815924366840888201340, 160535408840829, 349686847082622, 411259498238080, 411260035108993, 11543875714, 508021353713797, 18524246150, 109798920335, 282916093679866526156787856, 282914322756406653020868753, 224887064150640360269877394, 296874045542548, 296886930706582, 80271085721, 104431194267, 80271020188, 4341925277524824221, 307104351142116683860152479, 108725178528, 3704060476982382040746234155172, 34535439789593975918758, 43756621995, 98525614253, 109799903406, 107651502255, 241807597884221333812056241, 3477190172362084530, 309513494981306462778691763, 20609424144278321525923135557996726, 31584104822205955379385, 282914322738392259615363259, 2396930002645363971935742300349, 37635375521498139431103, 282914027590487080262537413, 1932877624378492359522824680661378485555404, 2297837972757563675721844658382, 258736986595411631301923023, 3505990070254161492763817119952, 292587500344869952759075025, 292586910049059594053423314, 307104351286267064898031827, 35273363595746747781335, 3624832313582673963419201540312, 43756359897, 305675507273947, 516799457464540, 3368828874138128607, 308308847743324469002735843, 212796477500573814232617190, 4558146454257275111, 4053690503326601448, 3729431345188311273, 3729431330155925738, 4053694917479239915, 4341925293630951660, 290176733120148493290574061, 37192959956887650308334, 304684728507378757650485487, 258733444496105565395292402, 323269840998643, 3333066158932431093, 508003902230774, 299846663685355650492928247, 299846663649300452309995768, 270830968239023455352918265, 301056769555954510351601916, 220047818592881345477415165, 4053433200155824384, 4053725670248812802, 2864634648582951171, 3333061760885854469, 3260861230336315656, 3188928996193931530, 3116853809969959179, 4558093669109207308, 304684728507378749060550925, 304685909243114656695456014, 256315298033415040828838159, 31288920883831537013008, 3188933376522785042, 3188867416025665812, 3188867416026255638, 4341859296895045912, 212796477500468256284512539, 3729222405496181022, 2864425711039877409, 3477181380564029730, 3296771280099545381, 278084522940525249315410214, 282916093679888522831794471, 307102580146612405993410856, 292587500380938336491606313, 292587500380898749778039082, 4017666086905516332, 3729156432114159919, 3729426914660782385, 3729222405498016052, 3873550913593610549, 4161781307462062390, 4594201640092242231, 4161798901258719544, 4594179649859686713, 302259054007147488467063100, 265986852200126517369803071, 307094610216300691375198528, 3729422534062903617, 4053694901373112642, 305895129814099975651365189, 305890700956185632717050185, 4053730070444380491, 4017666094958907725, 4053521163235103056, 4341751545292394834, 4341751544755523924, 4485866734979125591, 4557924329017708890, 4558190444386718043, 4558128841401700701, 290175256948268228688744798, 270822703088766561677218143, 270827720639183407694221664, 3477185765993091426, 3477163784083018083, 233348658525275176330891623, 233349839116895893742195051, 4594096080531951980, 233349839963717759760503151, 4594096074089501040, 233349839963717759759585651, 3477181376269062516, 233349839963717759222714743, 516799996498297, 4594188445952708986, 305895128174763323009438078, 305895129814099977800421761, 3729156432114160004, 282914026509405436859715973, 52347212166, 3621087635929502089, 215351243533310488513692364398598951307, 3621195388069024141, 3873289212376322448, 3188933394777313682, 4341859297432834452, 503620620915093, 512433893806486, 503607467577752, 512433894068633, 4558190441165099418, 4341982442197356956, 4341964876586422685, 4341925292557210014, 534393791254944, 552020068602273, 4197796880008614307, 4053694916405498276, 4197796877860802982, 301301888586151, 4486097632420958633, 4486097635643101611, 3152887005572305325, 3297002177541378479, 268404998987265353118618034, 256318839808277193062748595, 299849320268703838433317300, 323269841064374, 282914026815766776129262010, 4558190444923195835, 305895129814099977798848958, 4594228037498704319, 4594228039646187968, 3981527325837234626, 212796772684512189187854789, 362874539741638, 4485992079304692168, 3333061778603577802, 534419294785995, 552020070765004, 292586909724699240042205647, 36748238313952327274963, 4558190440091750868, 301056769555976501121028567, 301056769555976501121946074, 301056769555976500584157661, 3873559692236755423, 4486080066810024416, 3873498143476355553, 4594056491670901218, 3369033386522120676, 4522025259873145318, 3369033383300895208, 4522025256651919850, 340885918519787, 446439034786284, 4594082879949967853, 308312981489358033705734640, 308312981489358031556678131, 308312981489336041324122614, 308312979813996979942298106, 4053725672397869564, 4053725683135287806, 309522645683396082896179711]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 741569582065007105115998551018845959820453402077888405407959155387831432661754273387272176909393756824725887362112290063319075284523154969261613071021975268299494214588406859827259966711252290009276227669879419498642898606378150846677925168487118379594163493653143974912554239462624594812175010181224434855409948175007994993586720479117190180250638766686338855163932797791743414729581323180242661322471662046139826690223287583750088453413306332503991168459837031815115102629735598772470107726716353640406862725566075914151748798019328517989457225096275089254258479653422982784883006243099234385651059256973676707050893894938542991147824474716279815205048847356346856315211765838606298291705687115334612483680282618716332335188179387565474591772818809106674227747895180576652257164593429055162269405452103566277325275404701979443624304338858863563677480374089434515971688051821554063587517627426470853141652235043471504574381037608653098700694233124936477871259209888959052529046978668256145108534180790246029062795762987697879270592839770558636777966228174339854459939351198454022163702595227856230728958065925369218660897696734164674713542083090094763849315705846910546107832962299148853080137850950893852520288112529692646382921812367706347758774712532896279287571659378100524937589240535872406961806329440251000923777637992885075583536379052801022140931557637021663944616480714856751087558746072564371407257212395941155538705771920529025326989227450903804747110776777880247531503204822601028571777110214989053714137215231867850485376109065713143577279104925265168460554726214308811874811608570352374380158162362749859077710103500882019158812077904787867647686162217329968747931486552333742943704681474257737146675415291258443767775700278730219128605795541950642419864904287612808947690541189883202322785695031680793972753540763961207797255701367201044806240156758366188256549403811717917177015668503523134793650683763495659367984126459728097038393703649730103374168861552291321201544041199752957944652681259281615320584114876692411135844464053126081145168101850390759474363028792808191717855696668544068481882630263691595126405505567941687086938778528476333735270127432502690388642436259082469665608154832465824779714897508597192122718056149885110130357029242066379326006998013424137225820511447606127602009734895126828926831559482107310774285907785437683066988878126309614415223677343366164029276404573888918023975920171079971114703018808118136556743844200515435084466703945487378319314182858285410590237488040413349720196326028923895022743895165708008124136161125703821986460617527255990563518800157016771536669134349150882713553707876799446677253126017134295450284783240613274100246116103765047378254890077808972656870015659969077225660991887562970472704094937799697140912783757562324235693609674202300312049562443757211282075028197923307472652890047868868138021303778527475105298011843600192307375548326676450274309729024800483158672620655156755992479316740641771544657781288977900686977000980312002117684837651436383898894154899449879919093172423824843685727833693251018454636110563720079117566551473165662927020663691174195397766468577306385001670680465830664855956715882367769550478185735284392739796033733676195163193398849540624663302147366880390186266941008956527018429550232241520464710706635771136283747279037430477493686093469975795656935358951179839618541416849580719831307309436572354277853317049092082454944838662965564878525949111080006390319023718471005128743818791564591219083710241051283326094944665670734383443078193054622161332085456944831828231022641943320607777009875451410277743038539982189621841352349704108425139118157681228211854955643919848511947745925952045470358055798318091601727219803222150496609141581905880599275440901813798200515077648101805787983647831371302760249155834411384012265404872866216898234350785751485702380322083012085321757926758929622661380351566887470139144306375418631417699453797132048800433252011348781737171592736472608518415931700430956825695759524922334389671773878413225623932616825417728211844241054051911199485500240337796283236354)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [308312981489358033704161793, 2864425711040139783, 2396930002645363971935738073608, 241807597758094123213656586, 233349839909674563694268941, 37635375521498135204366, 2297837972314625583570934764050, 220046933040951855833354774, 293801739547441713743794723, 5198844527934969397088491230100600071686915701143381644043, 304684728507325957470032652, 2674044790368339082910579987219, 104433423124, 34535655966783263019797, 3278875628845798167, 34535655966774136214296, 9655556106859548166360641834423075, 35714013529371717604162, 9233602939379252532299795434204345073316303746, 31581942856855409070979, 258736986595226885968040836, 107651437445, 305890702001047134546072454, 34535655966778699617161, 2297839181092871245626539840395, 308308848788181574932730764, 3188786041964663693, 35716247600687834796942, 34535439756613190488975, 34535403727816171525008, 35716175543093796869010, 35716247605095008113555, 27452034198071917745044, 34535403626636405871510, 360268454363168795296863127, 391706724463775439332184985, 442484413279082224714879898, 688503930819183870578700887008190971345460275228087195, 84045889992566183702378251669160257365800269550492, 105505788829, 105507361694, 1459290315703071843453439701262126884721571, 70455412344012014124125255304095142821, 3624840776063537419393575621542, 37338534119910838014888, 3713976087883423187483876135850, 2664196880789602537204108628909, 100135244718, 26122985765296036713393, 32912360258573954290611, 31288920875002426430388, 10794573453456077591475953527608597258104804284, 1158843665329896339607646540740, 233349397241859990731264965, 30343762465062439431227437539333062, 2654217195196700223848793117640, 1802624475472306247728739587017, 28484096845770111620043, 308312981543401227085124557, 37633682029488774288335, 35716175543068026147792, 360276276052869819249628116, 9005994030748455536171660785882071, 30343673333380053605705413025567705, 84045577302995228615038247416642984015375198753754, 75638017908186934609079010603382427070553911628763, 37488107917043121460189, 308308848788181572785247199, 159523911218114811906816415646139978735, 2515685189146431450854757733368, 760343678426911207675987681877351839460035551327982591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 166664275640168829099189637578334159802691057295726223764154314445085043376796329276562067255289584263479080565545580447204823892219860624425366410773734013928838841205712578144576109849911759981825065060570289778478624423970949417162073185333929906794742648285728863874773497995089142065988835950860987301646078720412125469062050636759347672701427402322799061438819185414886523107039904286032948959369713056967336743483309359586669926377343182960120875823053562291145831736156555797019143561814991645832974330063565349206229651550788927196453704618122906375895279315258145828575501124176770751242390541954266340635112060614883374322178375287734123933323653274481551395812509851403628610163525589800217090705892893661343187428036426114041180871183526452140516660236688530145939906733737239876688706273648645152202880513349158674358128044194011161104283972103472738200741045749106123798215195679210321419751330945430342080729208227459768697457462427612987923127780134722040867295393020250335017050438164666141340726379017266983024587631540621107226064645839480219282061456583500584703670479181884757841121653290005066090647749085120568751783884950386209254948047825096124733589333204802843770477018834539722870595790792236649278569536801822120675855934191879668043736698121548181060532688790089085391671302006846655718275507858855906639238848727701581487147138770514432564594042445929148432806006566390537158861702067605473367727696971424051741688818093436191001291115361876433613207298748382989900118242600130017404575066762270911784785901554057395364235681399559795577026342365449547661419711661549662224776934811444134528349059446834659311545451519606078909018370441990625815110042251822585264054295999640022580254698146063863437948653684942576277868874600267378166195519908556260348149711057466634656013601986675438975258520407014927064871572212283615524564989320804985021881362050855691909836509257736276567533967335755902356622387569061669639311927142012625797779465384350169813813148833916289945393376249719653069785320665207203923065210225044943569574304905506981803966730852249345716063564889331207020452364101663454079939999495562917126459028333312456435858744102000104040393319135806654925158212433159679712322583232987408168328652703522123981999238538646499330824488921182077032227754085207180527534663278438120866092452600067394740974369447010977403843324457578569552396723548037363586754013469008070887005996947337080139790667431214777691542440837273421241237681555778789062575953456108959054581810411619158016958516094108694640651201246550260637957698209775312163767997000266208572376745894726887675539428696636994481460416319088495173246980861618368231847647989527130477393325748213963845100431476346104310628271365463244078409611724660382637495923686017192756722966613109849757348261356790903696933359890794559637165472019882262282223000237264631053641152503503443316516634341607560797095459395217759760167098335761538515455653148519844212275768104675984638732546854610822625065664011265068211846244664759320474258733763129944003307510924362940363441032827952862188691828682192815364108594623714176213594871465543012735920027393173772621240763348156894967476275885828998116)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5517618571691579478566161767628533185438168306616675767530, 70455412344012014124125255304095110382, 3624832313582800064208766997745, 3350933222883726580, 1377629191996698175912804582995934023652598, 256314707377250719224173816, 37044413173994922513657, 2112613846617579523868676780259128356705532, 308306635178892729786537216, 2858095001718564952431500426747377984714605139748675136041865921861054, 2858095001718564952431500516102811925438846124058472046571962535155196, 2525623768309483317307534317053, 8564433588090696340967447531924325055721739775]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 47857809798077344702199180663628930578503847109706530905448258941841714780776413641001269172606959966322894079656742024242140119316359985483934958781993587707406310110613069389385784488281975069505195559799826749151183817292447755882892338350244171563167874438412542612130541776759415537541393046030013846975949980488782298534624521249698435109886971471759001654672791574772107641607411623650258406437922096102132286715772277356337250513116037055281523937150958851460698043700000409718436494314312979756902924236544749760305951511479032458571311218974693339913567819580004259516027259053328636565893733105139353666475195315555496135803236736117114226447851196914569990816393220072022364147449822623324521644281309110288502472742525446606104832158836835645854128484862214521849151128810760297544355844332758681209153083884816193416696175189558229283588331969743638563283340757115958072874520521608721434034775672314749771704671096030444207495935701079517987599445295050821875456592246477172650712718881494013106819615683571140705482437663437908618910701877321511868175145446922467421992630649539662063598506995136866828722088194185989088338990883275943239222491108913058961431984319191219446469695624297831211534257083858087451336642889780976278532741248117664794067082746409724988170283118954422333288678398915383343648092687301204263118671515513928432645969863629909474676810805659109145087677578535287802931954318664440975728658660306930915026701719438204973917891481668598406293954199993719700479561348025584881425219788890706694386686546881833520992711858047738703164445073108142907474092921684420211387493622402491578150281234670569864741270266815334162068020641524879937142497524440636924551267400843552114675498302117676079363289725368721636636197271584122917431354370590400731806830217859379003151390603974636627418221933026119909646283212601927183652476043823299387439174940174995860787389518251021275316959794690778716409817314515697874456629009491663611808292369530030710224249711756507445360362002041769598846543381659570598369861571740388433693804274396511674326306826322955122702513186770545179883060588060637032908850504709116451868550229173759912924812676660941578345043379756547376771210930007268940197827158787521899228694034520496847003368569726948489391121045300935527383128416283195641153405159486798007129729170434420657739298553731894495780043008633842089584303343592128716787099499232797383861613747554613689730441909279835444188535793799598492626235679050498927966028945351605185772622936462320949454418385299633107577626721055897897572323798274154321772624576136081092890542282286339456483537241139448213681257469577926792774045903299606043937167912383284300491615617431176442307558502348273951807929236186515935374096467757917630449605604377601473133287471990516418524168538861898842311503364473426244020312846009631486200686266807757000446190005717026387886464798421402541246205082412414477363777907827646023369)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [77468820114695858251311840574111512160331463301008]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 401 s3 5632 (Replay.Compact.unpack 401 5632 27871019314361074566364071483433846901315170159282347117315206618827009487177719686859736386381517259431924286408593686016226809882220371377518014285809149687710812175838177803125870680044154914659911065817908766904685337186784573503108555683427170335457281158297488696689138548799602804618819876015733997319202638728044529656414888715143258334809882475625623601702456923790607158461178035499952684043797405509466003521143460310481548343422074764967910679714088347069720434752733855264665104743540912205837278485629007979369770974845700997943233196434251353826137154645605312536807804477928715731458525614663912473353037828889103917598491423272467358583555019214576446175894049470789395487508263695321423915605669616437605116840629507548422357797435922334622348679875036033228828870404075005770568954266988559456842903848260577637637259097342401354453803956545859990273385872076683647747677653620880246821488972076165662550709797640772028578703645424405780675694999985416577763843181117683945109406927760561692837433448585420973748826835984507425680470790067169150093656665400505122983823105500123477409159151559368972776503534300184996509327798270554183064550639364234802539402677514189592559581569391629244544857812291667162098970325374653065945975420564380633519850956285461850187677183551726188352925262867166263923780627331947259855317396550399153145978430793895117166853613205893535781161675802157356947537606634950010401135807319945470991328745799059410877094710286129347198325120531129609514716496829097142150092417419429046913934134214163900929754788626266801540505116664986531122432772935786841850762556605264322407500525946690121690801093325541545856843536528933421430634425309351765008898693278816448573696600769498811256466153204244567148310657616623354389499564553044748809661357180803665263708836010667422169281843319674196640347360838980783224681981256041514210401618265266296847590993748510897005704977052510072288994598414982030461380300609782167645263111257345030673520692748675174802935519667838086786606212295251629370142519184892208820836049449341392475720617354805434558544736690918809802192903766101336346503736761093770321891193046701921106606426388219158575881849412294484315380488213010209316526205122400015093213244854835872564)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112256.Roots f) : Sat f 6787706298949974929598238649537524355180597959002415626401619968 := by
  have h := (step3 (step2 (step1 (step0 (start c))))) 6032
  rw [show get s4 6032 = 6787706298949974929598238649537524355180597959002415626401619968 by decide +kernel] at h
  exact h
end Public112256
open Q7.Orbit112256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have bit10 : assign z 103 = true := by
    have eq : assign z 103 = true ↔ Seen z 38 1 := cell (x:=38) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 40 = false := by
    have eq : assign z 40 = true ↔ Seen z 39 0 := cell (x:=39) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (6787706298949974929598238649537524355180597959002415626401619968 : Nat).testBit i → i=13 ∨ i=20 ∨ i=22 ∨ i=50 ∨ i=61 ∨ i=69 ∨ i=70 ∨ i=80 ∨ i=119 ∨ i=152 ∨ i=207 ∨ i=212 := by
    intro k hk
    have bound : k < 214 := by
      by_contra! e
      have lt : (6787706298949974929598238649537524355180597959002415626401619968 : Nat) < 2^k := lt_of_lt_of_le (show (6787706298949974929598238649537524355180597959002415626401619968 : Nat)<2^214 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 214, (6787706298949974929598238649537524355180597959002415626401619968 : Nat).testBit i.val → i.val=13 ∨ i.val=20 ∨ i.val=22 ∨ i.val=50 ∨ i.val=61 ∨ i.val=69 ∨ i.val=70 ∨ i.val=80 ∨ i.val=119 ∨ i.val=152 ∨ i.val=207 ∨ i.val=212 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit4,bit3,bit8,bit2,bit5,bit7,bit9,bit11,bit6,bit0,bit10,bit1] at ok
