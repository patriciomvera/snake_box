import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit123355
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [29,45,53,57,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15,30,46]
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
    (degree : ∀ p ∈ [0,61,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123355
namespace Q7.Orbit123355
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
    (ports : Ports p a b c d e len = [0,61,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123355
namespace Cert123355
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
end Cert123355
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
namespace Cert123355
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738238467) (leaf 1275109379)) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348965891) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 13087432835))))))
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 39035280089091) (leaf 78624276406403))))))
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 7305658333200028598407) (leaf 1122313))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))))))
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892))) (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 7379454317793767399558) (leaf 7379454317793767399556))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 23640372502531) (leaf 41232558546947))) (.fork (.fork (leaf 41234571812867) (leaf 78624544874627)) (.fork (leaf 85221614641283) (leaf 94017707663491)))) (.fork (.fork (leaf 111609893707907) (.fork (leaf 94017841881219) (leaf 111610027925635))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))))))
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15944059559947) (.fork (leaf 24740152582155) (leaf 42332338626571))) (.fork (.fork (leaf 24740957888523) (leaf 42333143932939)) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (leaf 81000834017453136398098436))))) (.fork (.fork (.fork (leaf 86321394720907) (.fork (leaf 95117487743115) (leaf 112709673787531))) (.fork (.fork (leaf 95118293049483) (leaf 112710479093899)) (.fork (leaf 112711552835723) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 112711552966797) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964))))))
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 7527046286980976582788) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43432789794827)) (.fork (leaf 87420906365067) (leaf 87420906365063)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 96217938911371))) (.fork (.fork (leaf 113810124955787) (leaf 96217938911367)) (.fork (leaf 113810124955783) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 1187857) (leaf 26939175837705))) (.fork (.fork (leaf 44531361882121) (leaf 26940249612301)) (.fork (leaf 44532435656717) (leaf 44533509398541)))) (.fork (.fork (leaf 44533509398537) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 79724190736521) (leaf 114908697059469)) (.fork (leaf 97316511015049) (leaf 114908697059465))))))
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88520417976457) (.fork (leaf 97316510998665) (leaf 114908697043081))) (.fork (.fork (leaf 114909770817677) (leaf 114910844559501)) (.fork (leaf 97317584773257) (leaf 114909770817673)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 1204243))))) (.fork (.fork (.fork (leaf 28038955950083) (.fork (leaf 45631141994499) (leaf 28039090167811))) (.fork (.fork (leaf 45631544647683) (leaf 45633155260419)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 98416425328771))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 116010490421379))))))
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496403) (leaf 29138736029715))) (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46732801122323)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 83418980840616371656237060) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547)))) (.fork (.fork (leaf 117110136283283) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436))))))
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892))) (.fork (.fork (leaf 7822230220957885309060) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 87421443301523)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 100615985488007) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 48929945346057))) (.fork (.fork (leaf 18143619751945) (leaf 31338296188949)) (.fork (leaf 31337759285257) (leaf 48929945329673)))) (.fork (.fork (leaf 48932092846101) (.fork (leaf 31338296188937) (leaf 48930482233353))) (.fork (.fork (leaf 48932092846089) (leaf 84628054252200188107210772)) (.fork (leaf 84122774184073) (leaf 101715094462601))))))
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119307280507017) (.fork (leaf 88520954912905) (leaf 101715631349909))) (.fork (.fork (leaf 119307817394325) (leaf 101715094446217)) (.fork (leaf 119307280490633) (leaf 119309428007061)))) (.fork (.fork (leaf 101715631349897) (.fork (leaf 119307817394313) (leaf 119309428072601))) (.fork (.fork (leaf 119309428007049) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 32437673615371))) (.fork (.fork (leaf 50029859659787) (leaf 87421711769747)) (.fork (leaf 87421711769739) (leaf 102815008792731)))) (.fork (.fork (leaf 120407194837147) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 102815008776331) (leaf 120407194820747)) (.fork (leaf 120409073901723) (leaf 1286173))))))
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18143888187405) (.fork (leaf 85837127663781805736280076) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186381) (leaf 88521223348365)) (.fork (leaf 103914386137229) (leaf 121506572181645)))) (.fork (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 30)) (.fork (leaf 158) (leaf 2080595991))))) (.fork (.fork (.fork (leaf 4228112407) (.fork (leaf 708130114515538858400140148750) (leaf 10805829787))) (.fork (.fork (leaf 10805829783) (leaf 10805829775)) (.fork (leaf 12819112095) (leaf 14966595743)))) (.fork (.fork (leaf 10671579287) (.fork (leaf 10671579279) (leaf 12819095707))) (.fork (.fork (leaf 14966579355) (leaf 10671546511)) (.fork (leaf 12819095703) (leaf 14966579351))))))
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12819095695) (.fork (leaf 14966579343) (leaf 14966841503))) (.fork (.fork (leaf 67102393472023290715488398) (leaf 18144022470673)) (.fork (leaf 53328528793629) (leaf 18144022437905)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 88521357631641) (leaf 88521357631633))) (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 88521357598865) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 1351717))))))
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 55528894308389))) (.fork (.fork (leaf 29140078338053) (leaf 88253503491431971867082756)) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 30239724199943))) (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 100616656707719) (leaf 100617059360903)) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 6715398561535624495238) (leaf 8486322024707362447522))) (.fork (.fork (leaf 8486285992611741450374) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (leaf 1384489))))) (.fork (.fork (.fork (leaf 26940786663461) (.fork (leaf 31338833174565) (leaf 22542605918217))) (.fork (.fork (leaf 57727112241189) (leaf 31339370061863)) (.fork (leaf 26940786663433) (leaf 57727649128487)))) (.fork (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57727112241161))) (.fork (.fork (leaf 31339370061861) (leaf 26940786647049)) (.fork (leaf 57727649128485) (leaf 31338833158153))))))
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 31339370061833))) (.fork (.fork (leaf 57728186064937) (leaf 57727649128457)) (.fork (leaf 57728185999369) (leaf 97318121824421)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 101716705222823) (leaf 97318121824393)) (.fork (leaf 128104984289447) (leaf 101716168335497))))) (.fork (.fork (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 101716705222821))) (.fork (.fork (leaf 97318121808009) (leaf 128104984289445)) (.fork (leaf 101716168319113) (leaf 128105521160357)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 101716705222793) (leaf 128105521225897))) (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))))
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118009301034123400) (leaf 32438747504683))) (.fork (.fork (leaf 25841543503883) (leaf 58827026571307)) (.fork (leaf 32438613270539) (leaf 58827831877675)))) (.fork (.fork (leaf 58826892337163) (.fork (leaf 32438747488267) (leaf 58827831894059))) (.fork (.fork (leaf 58827026554891) (leaf 58827831861259)) (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 102816082665643) (leaf 96218878664843))) (.fork (.fork (leaf 129204361732267) (leaf 129205167038635)) (.fork (leaf 129205167055019) (leaf 129205167022219)))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810658)) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131685) (leaf 26941055131661))))))
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24741897609229) (.fork (leaf 26941055082509) (leaf 33538124849165))) (.fork (.fork (leaf 97318390292645) (leaf 103915728511147)) (.fork (leaf 97318390292621) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 103915728511141) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130303739076749) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (leaf 26941189349415) (.fork (leaf 61026184060971) (leaf 61026184060967))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61027123585063) (leaf 91277957943850287122169870))))))
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524510375) (.fork (leaf 131403519221931) (leaf 105015240155303))) (.fork (.fork (leaf 97318524477583) (leaf 131403519221927)) (.fork (leaf 105015105904807) (leaf 96218744414351)))) (.fork (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 131404458746023))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 35737416572945))))))
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446929) (.fork (leaf 91880723694654925561987088) (leaf 91882494649641645491191848))) (.fork (.fork (leaf 91882494582086001678942224) (leaf 91882494649641645491191824)) (.fork (leaf 91882494649641645491159056) (leaf 91882494649641645356941328)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 132503030849681))))) (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132503030800529)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))) (.fork (.fork (leaf 8855234388183685070992) (leaf 8855301943827497320592)) (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096))))))
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 30240126951443) (leaf 63225610018867))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784723)) (.fork (leaf 32439284424723) (leaf 63225610002451)))) (.fork (.fork (leaf 92484965266054652776169490) (.fork (leaf 92487031319406406334308386) (leaf 92487031301390908245950482))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 102816619602099) (leaf 100617462112403))))) (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 102816485367955) (leaf 133603213631667))) (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 8929061901273753084066) (leaf 8929043885775664726162)))) (.fork (.fork (leaf 8929061900174174208146) (.fork (leaf 8929061901273685835922) (leaf 1482805))) (.fork (.fork (leaf 31339638579237) (leaf 31339638579221)) (.fork (leaf 33538661834789) (leaf 29140480991253))))))
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64324987412517) (.fork (leaf 31339638464533) (leaf 33538661720085))) (.fork (.fork (leaf 64324987297813) (leaf 93091568025198314593337364)) (.fork (leaf 103916265447603) (leaf 101716973740197)))) (.fork (.fork (leaf 101716973740181) (.fork (leaf 103915996995749) (leaf 103915996995733))) (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322573461) (leaf 103916265447589))))) (.fork (.fork (.fork (leaf 103916265447573) (.fork (leaf 101716973625493) (leaf 134702591025317))) (.fork (.fork (leaf 103915996881045) (leaf 134702322458773)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 31339772796967)) (.fork (leaf 65424767508531) (leaf 65424767508519))))))
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 65424633258023) (.fork (leaf 65424633159703) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 105015777091763) (leaf 101717107957927)) (.fork (leaf 135802102669491) (leaf 105015777091751)))) (.fork (.fork (leaf 135802505339063) (.fork (leaf 101717107859607) (leaf 135802102669479))) (.fork (.fork (leaf 135802102669463) (leaf 105015642841255)) (.fork (leaf 135802505322675) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135802505322663))) (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 1515577))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 35737953558553))))))
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339772715033) (.fork (leaf 66524279136281) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)) (.fork (leaf 94300641436780481776877608) (leaf 94300641436780481776877592))))) (.fork (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 94300641436780481776779288) (leaf 94300641436780481642561560))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 106115288703129))))))
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553)))) (.fork (.fork (leaf 7084382990303170461848) (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008))) (.fork (.fork (leaf 9150418326558640242840) (leaf 9150449853405433495704)) (.fork (leaf 9150449853405299277976) (leaf 1531963))))) (.fork (.fork (.fork (leaf 32439015923739) (.fork (leaf 94905178124558541550600218) (leaf 103916399648939))) (.fork (.fork (leaf 105015911276715) (leaf 102816351084699)) (.fork (leaf 138001260109995) (leaf 9224227824150620029082)))) (.fork (.fork (leaf 9224227824150619963546) (.fork (leaf 68723839311931) (leaf 68723839311925))) (.fork (.fork (leaf 68723839311901) (leaf 68723570810925)) (.fork (leaf 139101174472891) (leaf 139100906021045))))))
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139100906021037) (.fork (leaf 139100906021021) (leaf 139101174472885))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 139100905971885) (leaf 139100905971869)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 34638576148511) (leaf 69823216705567))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672799)) (.fork (leaf 106115691405471) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117023) (leaf 105015911309471))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833759)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 1581121) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 106115691389105) (leaf 106115557171377)) (.fork (leaf 106115288670369) (leaf 141300197695665))))))
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7121298999747529801888) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))) (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734412128261) (leaf 97926681115943860034904130)))) (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173))))))
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 8412670170696942895236) (.fork (leaf 8412670172895966150788) (leaf 1630279))) (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 47833655336967) (leaf 98531217821735768226848834))))) (.fork (.fork (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622))) (.fork (.fork (leaf 98531217821735768226848774) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 8486466157489772093634) (leaf 7896134315035445444742))) (.fork (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422)) (.fork (leaf 8486466157489704943750) (leaf 1646665))))))
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 57729259987013))) (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 44535120453641)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953))) (.fork (.fork (leaf 48933703852101) (leaf 57729796874309)) (.fork (leaf 44535120437257) (leaf 57730333745221))))) (.fork (.fork (.fork (leaf 48933166948361) (.fork (leaf 57729259970569) (leaf 57730333810761))) (.fork (.fork (leaf 48933703852041) (leaf 57729796874249)) (.fork (leaf 57730333745161) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271))))))
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 119311039013061)) (.fork (leaf 128107132035269) (leaf 114912455598217)))) (.fork (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128106595131529))) (.fork (.fork (leaf 128107668971721) (leaf 119311039013001)) (.fork (leaf 128107132035209) (leaf 128107668906121))))) (.fork (.fork (.fork (leaf 8560262142083443769540) (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320))) (.fork (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480)) (.fork (leaf 58829174317131) (leaf 43435877294091)))) (.fork (.fork (leaf 58829979623499) (.fork (leaf 58829040082955) (leaf 58829979639883))) (.fork (.fork (leaf 58829174300683) (leaf 58829979607051)) (.fork (leaf 99740291233317385855918146) (leaf 99739700883462732043010058))))))
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99740291179273090748661770) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 113813212455051) (leaf 129207314784459)))) (.fork (.fork (leaf 120410282221707) (.fork (leaf 120410416439435) (leaf 129207314768011))) (.fork (.fork (leaf 8634058124478226456770) (leaf 8043708269824413548682)) (.fork (leaf 8634004080183119200394) (leaf 8634058123378647646346))))) (.fork (.fork (.fork (leaf 8634058124478159274122) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (.fork (leaf 44535388921869) (leaf 42336231399437)) (.fork (leaf 44535388872717) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 114912724082829))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 121509793849485) (leaf 121510062301381))))))
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 121510062301325))) (.fork (.fork (leaf 130306155323533) (leaf 121509793800333)) (.fork (leaf 130305886822541) (leaf 8707854109071898132676)))) (.fork (.fork (leaf 8117504253868195217548) (.fork (leaf 8707800064226900869260) (leaf 8707854109071898132620))) (.fork (.fork (leaf 8707854107422429315212) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))))) (.fork (.fork (.fork (leaf 61028331806795) (.fork (leaf 61028331806791) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 61029271330887)) (.fork (leaf 100949364644900102929465358) (leaf 114912858300615)))) (.fork (.fork (leaf 122609573945547) (.fork (leaf 131405666967755) (leaf 122609573945543))) (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 131406606508239) (leaf 122609439695047))))))
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (.fork (leaf 131405532717199) (leaf 131406606491847)) (.fork (leaf 131405532684431) (leaf 8191291231262545068174)))) (.fork (.fork (leaf 8781587041621250719886) (.fork (leaf 8781650092566125297806) (leaf 8781650092566125265038))) (.fork (.fork (leaf 8781650092016033906830) (leaf 1712209)) (.fork (leaf 53331750412365) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 44535523155985) (.fork (leaf 44535523123217) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 44535388905489)) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62128917192721))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)) (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298487312))))))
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
def trieRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101553901350691461298454544) (.fork (leaf 101553901350691461164236816) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (leaf 8855446076609772716176)))) (.fork (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 50033618214931) (leaf 102158438020456222141603906)) (.fork (leaf 102157552558725185994768402) (leaf 102158438002440724053245970))))))
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 120410953392339))) (.fork (.fork (leaf 133605092925651) (leaf 118211795902611)) (.fork (leaf 133605361361107) (leaf 120410819158163)))) (.fork (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8929206034056162730178))) (.fork (.fork (leaf 8043744303020015894674) (leaf 8929188018558074372242)) (.fork (leaf 8929206032956583854226) (leaf 8929206034056095482002))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 48933972369477) (leaf 48933972369429))) (.fork (.fork (leaf 51132995625029) (leaf 64327135158341)) (.fork (leaf 46734814781461) (leaf 48933972254741)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726248130400518164) (leaf 119311307530437))) (.fork (.fork (leaf 119311307530389) (leaf 121510330785941)) (.fork (leaf 117112149942421) (leaf 121510599237829))))))
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510599237781) (.fork (leaf 134704738771141) (leaf 119311307415701))) (.fork (.fork (leaf 134704738771093) (leaf 121510330671253)) (.fork (leaf 134704470204565) (leaf 9003002018649834406084)))) (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 48934106587207))))) (.fork (.fork (.fork (leaf 65426915254355) (.fork (leaf 65426915254343) (leaf 65426781003847))) (.fork (.fork (leaf 47834326425623) (leaf 122610110882003)) (.fork (leaf 119311441748167) (leaf 135804250415315)))) (.fork (.fork (leaf 119311441748119) (.fork (leaf 122610110881991) (leaf 135804653084887))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 135804250415255) (leaf 122609976631495))))))
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804653068499) (.fork (leaf 135804116164807) (leaf 118211661586583))) (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 9076770979996205891734) (leaf 9076798002144061472918))) (.fork (.fork (leaf 9076798001593970114710) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 48934106505241)) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865689) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344))))))
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048106303450790821912) (leaf 103972048137830297584074776))) (.fork (.fork (leaf 103972048137830297449857048) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150593986187843240136)))) (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 104576584825608357357961242))))))
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 138003676356811) (leaf 138003407855819)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 9224371956933029609626) (.fork (leaf 9224362949183415074970) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 139103053766861) (leaf 139103053766813)) (.fork (leaf 139103322218709) (leaf 139103322218701)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 53332689936415)) (.fork (leaf 69825498701855) (leaf 69825364451359))))))
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 123710025162911))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 122610245099679) (leaf 122610245034143)))) (.fork (.fork (leaf 140202699612319) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (.fork (leaf 140202699514015) (leaf 9371954918371161194702)) (.fork (leaf 1843297) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 123710025179345))) (.fork (.fork (leaf 123709890961617) (leaf 141302345441489)) (.fork (leaf 123709622460577) (leaf 9445746397716005191840)))) (.fork (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 98))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (leaf 7718346851))))))
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (.fork (leaf 16309313699) (leaf 73148646198864834995962018)) (.fork (leaf 1876069) (leaf 57731139264581))))))
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 131407277777123))))))
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (.fork (leaf 62129454243913) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 108807751488355205487820872)) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))))))
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))))) (.fork (.fork (.fork (leaf 1925227) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 58830516477995) (leaf 131407546245347)) (.fork (leaf 130307900334251) (leaf 138004750229731)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 129207851638955)) (.fork (leaf 68727060930667) (leaf 68726792478797))))))
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 139104127639757))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929871) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 61030076637231) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332299202606))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090831) (leaf 132507192090799))))))
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 140203773255855) (leaf 9372026984762366017742)))) (.fork (.fork (leaf 9372026984762366017710) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856913489) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 70926084202545) (.fork (leaf 62129856716849) (leaf 62129454063665))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363561)) (.fork (leaf 132507192074449) (leaf 132507192074417)))) (.fork (.fork (leaf 141303419363505) (.fork (leaf 132507191877809) (leaf 132507057856721))) (.fork (.fork (leaf 132507057856689) (leaf 141303419314385)) (.fork (leaf 141303419314353) (leaf 132506789224625))))))
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419117745) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 1990771)))) (.fork (.fork (leaf 65428660183123) (.fork (leaf 65428660183091) (leaf 67627683438643))) (.fork (.fork (leaf 63228563054643) (leaf 135806129692899)) (.fork (leaf 134706483716307) (leaf 134706483716275))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 135805995344051))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 133605898215603) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 68727329169461) (leaf 139104933028083))) (.fork (.fork (leaf 139104664576213) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 139104664461525))))))
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 9150688575524852891828))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440148023))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660084791) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246))) (.fork (.fork (leaf 113039213253971785714155574) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672243) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (.fork (leaf 136905775308983) (leaf 140204310192311)) (.fork (leaf 9372063017957968363734) (leaf 9372063017957968363702))))))
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150697582724241866934) (.fork (leaf 9372063017957162926262) (leaf 9372058511608756486326))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 70926621139049) (leaf 66528440295513)))) (.fork (.fork (leaf 66528440295481) (.fork (leaf 66528440164409) (leaf 66528306077753))) (.fork (.fork (leaf 70926621024345) (leaf 70926621024313)) (.fork (leaf 66527500640313) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554745))) (.fork (.fork (leaf 141303956300009) (leaf 141303956299993)) (.fork (leaf 141303956299961) (leaf 136905775456473)))) (.fork (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 136905641238745) (leaf 136905641238713))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (leaf 136904835801273))))))
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854496202495295672) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 68727732068443) (.fork (leaf 68727732002875) (leaf 140204713140467))) (.fork (.fork (leaf 140204713140459) (leaf 140204713140443)) (.fork (leaf 140204713140411) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (.fork (leaf 139105067032763) (leaf 9372076526007534436538)) (.fork (leaf 124) (leaf 252)))) (.fork (.fork (leaf 940873120095352198417775034428) (.fork (leaf 17249050875) (leaf 16980598973))) (.fork (.fork (leaf 17249050869) (leaf 17249050861)) (.fork (leaf 17249050845) (leaf 17249050813))))))
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16980549869) (.fork (leaf 16980549853) (leaf 16980484317))) (.fork (.fork (leaf 16980484285) (leaf 16980353213)) (.fork (leaf 77380587633871627315019964) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 141304358953199) (leaf 141304358953151))) (.fork (.fork (leaf 140204578889967) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023841345)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889525345) (leaf 70926889394241))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304359002337) (leaf 141304359002305))))))
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 9482770504547611443392) (leaf 3162371)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3293443) (.fork (leaf 3318163) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3260681) (leaf 3293449))))))
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3244301) (leaf 3293453)) (.fork (leaf 3326221) (leaf 3408145)))) (.fork (.fork (leaf 3522833) (.fork (leaf 3178773) (leaf 3195157))) (.fork (.fork (leaf 3227925) (leaf 3277077)) (.fork (leaf 3293461) (leaf 3326229))))) (.fork (.fork (.fork (leaf 3375385) (.fork (leaf 3408153) (leaf 3490073))) (.fork (.fork (leaf 3490077) (leaf 3440927)) (.fork (leaf 3473695) (leaf 3178789)))) (.fork (.fork (leaf 3195173) (.fork (leaf 3227941) (leaf 3260709))) (.fork (.fork (leaf 3309861) (leaf 3326245)) (.fork (leaf 3162407) (leaf 3211559))))))
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227943) (.fork (leaf 3260711) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3162411)) (.fork (leaf 3195179) (leaf 3244331)))) (.fork (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3359023))) (.fork (.fork (leaf 3457327) (leaf 3178801)) (.fork (leaf 3211569) (leaf 3244337))))) (.fork (.fork (.fork (leaf 3309873) (.fork (leaf 3162419) (leaf 3195187))) (.fork (.fork (leaf 3227955) (leaf 3277107)) (.fork (leaf 3309875) (leaf 3326259)))) (.fork (.fork (leaf 3391797) (.fork (leaf 3424567) (leaf 3178809))) (.fork (.fork (leaf 3211577) (leaf 3277113)) (.fork (leaf 3309881) (leaf 3359035))))))
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408193) (.fork (leaf 3178821) (leaf 3195205))) (.fork (.fork (leaf 3227973) (leaf 3260741)) (.fork (leaf 3293509) (leaf 3342661)))) (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3424585))))) (.fork (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391821) (leaf 3457357)))) (.fork (.fork (leaf 3457359) (.fork (leaf 3178833) (leaf 3211601))) (.fork (.fork (leaf 3244369) (leaf 3293521)) (.fork (leaf 3342673) (leaf 3162451))))))
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195219) (.fork (leaf 3227987) (leaf 3277139))) (.fork (.fork (leaf 3293523) (leaf 3342675)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3178841) (.fork (leaf 3211609) (leaf 3227993))) (.fork (.fork (leaf 3277145) (leaf 3539291)) (.fork (leaf 3318163) (leaf 3408225))))) (.fork (.fork (.fork (leaf 3440993) (.fork (leaf 3514795) (leaf 3162467))) (.fork (.fork (leaf 3195235) (leaf 3228003)) (.fork (leaf 3260771) (leaf 3309923)))) (.fork (.fork (leaf 3342691) (.fork (leaf 3178857) (leaf 3211625))) (.fork (.fork (leaf 3228009) (leaf 3260777)) (.fork (leaf 3309929) (leaf 3342697))))))
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162479) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3482023) (leaf 3162487)))) (.fork (.fork (leaf 3211639) (.fork (leaf 3228023) (leaf 3252619))) (.fork (.fork (leaf 3277175) (leaf 3309943)) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3506553) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3473791))) (.fork (.fork (leaf 107213658325027) (leaf 878294295977984016)) (.fork (leaf 783705504496336912) (leaf 900809545336029200))))))
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 900799095143686160) (.fork (leaf 900827137522073616) (leaf 927820693310300176))) (.fork (.fork (leaf 819744752580083736) (leaf 819738699561877528)) (.fork (leaf 900827138058944536) (leaf 774711505823563816)))) (.fork (.fork (leaf 810740295393411107) (.fork (leaf 810740302842593320) (leaf 819747494782369827))) (.fork (.fork (leaf 819747502097350696) (leaf 878307491728326696)) (.fork (leaf 900812289282998307) (leaf 900812295390167080))))) (.fork (.fork (.fork (leaf 900812289283219496) (.fork (leaf 900827139132686376) (leaf 918841537642201128))) (.fork (.fork (leaf 927848736896958504) (leaf 954870334661230632)) (.fork (leaf 1080956277062172707) (leaf 1080956277062393896)))) (.fork (.fork (leaf 1080971124227833896) (.fork (leaf 1116985074618007587) (leaf 1116985077504344104))) (.fork (.fork (leaf 1116985074618228776) (leaf 1116999921246863400)) (.fork (leaf 810742501865848876) (leaf 900814494413422636))))))
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 900815587817930787) (.fork (leaf 900815593925050414) (leaf 900818892459933748))) (.fork (.fork (leaf 900819985864507427) (leaf 900819991971561526)) (.fork (leaf 927848738507571264) (leaf 918844288233209928)))) (.fork (.fork (leaf 927851479636181059) (.fork (leaf 927851487487967304) (leaf 963880277192015939))) (.fork (.fork (leaf 1008916280780783688) (leaf 1080973869248479299)) (.fork (leaf 1117002669690388552) (leaf 1117002666804314179))))) (.fork (.fork (.fork (leaf 1117002671837872200) (.fork (leaf 963883583041880142) (leaf 1117005970372755534))) (.fork (.fork (leaf 6198790635077291409424) (leaf 7379382255796850196496)) (.fork (leaf 8855121781696298680336) (leaf 6346436645261274316816)))) (.fork (.fork (leaf 6641584550441164013584) (.fork (leaf 7379454313390888255504) (leaf 7527028265980833103888))) (.fork (.fork (leaf 7600815242275805528080) (leaf 7895963147455695224848)) (.fork (leaf 8264898028930557345808) (leaf 8855193839290336739344))))))
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150341744470226436112) (.fork (leaf 7379472327789397770256) (leaf 7527046280379342618640))) (.fork (.fork (leaf 7822194185559232315408) (leaf 6641611572038928285712)) (.fork (leaf 7379508356586416799760) (leaf 8855247882485865283600)))) (.fork (.fork (leaf 9150395787665754980368) (.fork (leaf 7379517363785671557136) (leaf 9150404794865009737744))) (.fork (.fork (leaf 7379562399781945344016) (leaf 7527172381168909221904)) (.fork (leaf 7896107262643771342864) (leaf 8855337954478412857360))))) (.fork (.fork (.fork (leaf 9150485859658302554128) (.fork (leaf 7822347307946563190800) (leaf 8855364976076177129488))) (.fork (.fork (leaf 8855446040869469945872) (leaf 7379454317788934766616)) (.fork (leaf 7527028270378879615000) (leaf 7822176175558769311768)))) (.fork (.fork (leaf 7895963151853741735960) (.fork (leaf 8043537104443686584344) (leaf 8264898033328603856920))) (.fork (.fork (leaf 9150341748868272947224) (leaf 6420241640352802766872)) (.fork (leaf 6715389545532692463640) (leaf 7379472332187444281368))))))
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855220865286147522584) (.fork (leaf 7379508360984463310872) (leaf 7379517368183718068248))) (.fork (.fork (leaf 7379562404179991855128) (leaf 8855301930079440338968)) (.fork (leaf 7527172385566955733016) (leaf 7822320290746845429784)))) (.fork (.fork (leaf 8265042148516679974936) (.fork (leaf 8855337958876459368472) (leaf 9150485864056349065240))) (.fork (.fork (leaf 9371846792941266337816) (leaf 8855392002071987912728)) (.fork (leaf 7379454319987958022172) (leaf 9150341751067296202780))))) (.fork (.fork (.fork (leaf 9371702679952213475356) (.fork (leaf 7379517370382741323804) (leaf 7527172387765978988572))) (.fork (.fork (leaf 7822320292945868685340) (leaf 6641602578033813061672)) (.fork (leaf 6715389554328785485864) (leaf 7379472340983537303592)))) (.fork (.fork (leaf 7895981175048344272936) (.fork (leaf 8855211866882985787432) (leaf 9150359772062875484200))) (.fork (.fork (leaf 6641611585233067819048) (leaf 7084333443002902364200)) (.fork (leaf 7379481348182792060968) (leaf 7527055300772736909352))))))
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822203205952626606120) (.fork (leaf 7895990182247599030312) (leaf 9150368779262130241576))) (.fork (.fork (leaf 7379508369780556333096) (leaf 7896017203845363302440)) (.fork (leaf 8855247895680004816936) (leaf 9150395800859894513704)))) (.fork (.fork (leaf 7084369471799921393704) (.fork (leaf 7379517376979811090472) (leaf 9150404808059149271080))) (.fork (.fork (leaf 7379535391378320605224) (leaf 7379562412976084877352)) (.fork (leaf 7527136365566029725736) (leaf 7527172394363048755240))))) (.fork (.fork (.fork (leaf 7600959370658021179432) (.fork (leaf 7822320299542938452008) (leaf 7896107275837910876200))) (.fork (.fork (leaf 8043681228427855724584) (leaf 8265042157312772997160)) (.fork (leaf 8855337967672552390696) (leaf 9150485872852442087464)))) (.fork (.fork (leaf 9371846801737359360040) (.fork (leaf 7600977385056530694184) (leaf 7822338313941447966760))) (.fork (.fork (leaf 8265060171711282511912) (leaf 8855355982071061905448)) (.fork (leaf 9150503887250951602216) (leaf 7822347321140702724136))))))
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896134297435675148328) (.fork (leaf 8265069178910537269288) (leaf 9150512894450206359592))) (.fork (.fork (leaf 7896161319033439420456) (leaf 8265096200508301541416)) (.fork (leaf 8855392010868080934952) (leaf 9150539916047970631720)))) (.fork (.fork (leaf 8855401018067335692328) (.fork (leaf 9150548923247225389096) (leaf 8855446054063609479208))) (.fork (.fork (leaf 9150593959243499175976) (leaf 9150666016837537234984)) (.fork (leaf 6715398563727063498796) (leaf 7084333445201925619756))))) (.fork (.fork (.fork (leaf 7379481350381815316524) (.fork (leaf 8855220876281263800364) (leaf 7379508371979579588652))) (.fork (.fork (leaf 7379517379178834346028) (leaf 8855256905078282829868)) (.fork (leaf 7379562415175108132908) (leaf 7600959372857044434988)))) (.fork (.fork (leaf 6715425586424339398702) (.fork (leaf 7084360467899201519662) (leaf 7379517380278345973806))) (.fork (.fork (leaf 8855256906177794457646) (leaf 9150404811357684154414)) (.fork (leaf 8855337970971087274030) (leaf 9150485876150976970798))))))
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855355985369596788782) (.fork (leaf 8855392014166615818286) (leaf 7379517383576880857140))) (.fork (.fork (leaf 9150449850652492824628) (leaf 7600959377255090946100)) (.fork (leaf 7822320306140008218676) (leaf 7896161325630509187124)))) (.fork (.fork (leaf 7527172402059630149686) (.fork (leaf 7600959378354602573878) (leaf 7822320307239519846454))) (.fork (.fork (leaf 8855337975369133785142) (leaf 9150485880549023481910)) (.fork (leaf 9371846809433940754486) (leaf 8855355989767643299894))))) (.fork (.fork (.fork (leaf 9150666024534118629430) (.fork (leaf 7600959383852160712768) (leaf 7822320312737077985344))) (.fork (.fork (leaf 8855337980866691924032) (leaf 9150485886046581620800)) (.fork (leaf 8855365002464456196160) (leaf 7822338331533634011208)))) (.fork (.fork (leaf 8265060189303468556360) (.fork (leaf 8855355999663247949896) (leaf 7896134315027861192776))) (.fork (.fork (leaf 8855365006862502707272) (leaf 9150512912042392404040)) (.fork (leaf 9371873840927309676616) (leaf 7896161336625625464904))))))
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265096218100487585864) (.fork (leaf 8855392028460266979400) (leaf 9150539933640156676168))) (.fork (.fork (leaf 8855401035659521736776) (leaf 9150548940839411433544)) (.fork (leaf 9371909869724328706120) (leaf 8855446071655795523656)))) (.fork (.fork (leaf 9150666034429723279432) (.fork (leaf 8855392031758801862734) (leaf 9150548947436481200212))) (.fork (.fork (leaf 9150666047623862812768) (leaf 1114120)) (.fork (leaf 1146892) (leaf 1212436))))) (.fork (.fork (.fork (leaf 1343524) (.fork (leaf 1359910) (leaf 1392682))) (.fork (.fork (leaf 1441840) (leaf 1458226)) (.fork (leaf 1507384) (leaf 1605700)))) (.fork (.fork (.fork (leaf 1622086) (leaf 1654858)) (.fork (leaf 1704016) (leaf 1720402))) (.fork (.fork (leaf 1769560) (leaf 1900648)) (.fork (leaf 1949806) (leaf 2015350))))))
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
end Cert123355
namespace Cert123355
open Q7.Orbit123355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,62]
  else [3,5,9,17,18,20,23,24,27,33,34,36,39,40,43,51,54,58]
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
end Cert123355
namespace Q7.Orbit123355
open Cert123355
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
end Q7.Orbit123355
namespace Q7.Orbit123355
open Cert123355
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
end Q7.Orbit123355
namespace Q7.Orbit123355
open Cert123355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 14 48 = [1,2,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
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
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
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
end Q7.Orbit123355
namespace Cert123355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩, ⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), ⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 7, 11] (by decide)), (m.upC 3 0 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), ⟨(m.upC 3 0 [7, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [5, 0, 36] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)), (m.upC 4 1 [5, 6, 0] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [5, 0, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 20] (by decide)), (m.upC 4 1 [6, 0, 36] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.upC 4 1 [0, 12, 36] (by decide))⟩, ⟨(m.upC 4 1 [0, 20, 36] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 5 0 [4, 7, 13] (by decide)), ⟨(m.upC 5 0 [4, 7, 21] (by decide)), (m.upC 5 0 [4, 7, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [4, 13, 21] (by decide)), (m.upC 5 0 [4, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [4, 7, 13] (by decide)), ⟨(m.upC 5 1 [4, 7, 21] (by decide)), (m.upC 5 1 [4, 7, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [4, 13, 21] (by decide)), (m.upC 5 1 [4, 13, 37] (by decide))⟩, ⟨(m.upC 5 1 [4, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 37] (by decide)), (m.upC 5 1 [7, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.upC 6 0 [4, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 4, 14] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [4, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [4, 14, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), ⟨(m.sepC 7 (by decide)), (m.upC 7 0 [5, 3, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)), (m.upC 7 0 [5, 15, 23] (by decide))⟩, ⟨(m.upC 7 0 [5, 15, 39] (by decide)), (m.upC 7 0 [5, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [3, 23, 39] (by decide)), ⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 3, 23] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 7 1 [5, 3, 15] (by decide)), ⟨(m.upC 7 1 [5, 3, 23] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 15, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 15, 23] (by decide)), (m.upC 7 1 [3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [9, 0, 24] (by decide)), ⟨(m.upC 8 0 [9, 0, 40] (by decide)), (m.upC 8 0 [10, 0, 24] (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 0 [0, 24, 40] (by decide))⟩, ⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)), ⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.upC 8 1 [0, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 11, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)), (m.upC 9 0 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 41] (by decide)), (m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [11, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [8, 11, 13] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)), (m.upC 9 1 [8, 11, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 13, 25] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)), (m.upC 10 1 [8, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 27] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)), ⟨(m.upC 11 0 [15, 3, 27] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [3, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 3] (by decide)), (m.upC 11 1 [9, 15, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [15, 3, 27] (by decide)), ⟨(m.upC 11 1 [15, 3, 43] (by decide)), (m.upC 11 1 [15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.upC 12 0 [14, 4, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 4, 44] (by decide)), (m.upC 12 1 [13, 14, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 4] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)), ⟨(m.upC 12 1 [14, 8, 28] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 4, 28] (by decide)), (m.upC 12 1 [14, 4, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)), ⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.pinC 14 0 (by decide))⟩, ⟨(m.pinC 14 1 (by decide)), (m.upC 14 0 [12, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [10, 30] (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [15, 12] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 10] (by decide)), (m.upC 14 1 [15, 6] (by decide))⟩, ⟨(m.upC 14 1 [15, 30] (by decide)), (m.upC 14 1 [15, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10] (by decide)), ⟨(m.upC 14 1 [12, 6] (by decide)), (m.upC 14 1 [12, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 46] (by decide)), (m.upC 14 1 [10, 6] (by decide))⟩, ⟨(m.upC 14 1 [10, 30] (by decide)), (m.upC 14 1 [10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 14 1 [6, 30] (by decide)), ⟨(m.upC 14 1 [6, 46] (by decide)), (m.upC 14 1 [30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 47] (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 1 [14, 13, 11] (by decide)), (m.upC 15 1 [14, 13, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)), (m.upC 15 1 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 11, 7] (by decide)), (m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 25, 1] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.upC 18 1 [22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩, ⟨(m.upC 19 0 [18, 23, 3] (by decide)), (m.upC 19 0 [18, 23, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 27, 3] (by decide)), ⟨(m.upC 19 0 [18, 27, 51] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [17, 23, 27] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)), ⟨(m.upC 19 0 [17, 3, 51] (by decide)), (m.upC 19 0 [23, 27, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)), ⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)), ⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.upC 19 1 [17, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)), (m.upC 19 1 [17, 23, 51] (by decide))⟩, ⟨(m.upC 19 1 [17, 27, 3] (by decide)), (m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)), ⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.upC 19 1 [23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [21, 22, 4] (by decide)), (m.upC 20 0 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 0 [21, 28, 4] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 0 [21, 4, 52] (by decide)), ⟨(m.upC 20 0 [22, 28, 4] (by decide)), (m.upC 20 0 [22, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [22, 4, 52] (by decide)), (m.upC 20 0 [28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 4] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩, ⟨(m.upC 20 1 [22, 28, 52] (by decide)), (m.upC 20 1 [28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 17] (by decide)), (m.upC 21 0 [20, 23, 5] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [23, 17, 5] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)), (m.upC 21 1 [20, 23, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)), ⟨(m.upC 22 0 [23, 20, 54] (by decide)), (m.upC 22 0 [23, 18, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)), ⟨(m.upC 22 1 [23, 20, 54] (by decide)), (m.upC 22 1 [23, 18, 30] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)), (m.upC 22 1 [23, 18, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)), ⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)), ⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 7, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)), ⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.sepC 24 (by decide)), ⟨(m.upC 24 0 [25, 26, 8] (by decide)), (m.upC 24 0 [25, 26, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)), (m.upC 24 0 [25, 8, 56] (by decide))⟩, ⟨(m.upC 24 0 [26, 28, 8] (by decide)), (m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 0 [25, 26, 28, 16, 8] (by decide)), ⟨(m.lowC 24 0 [25, 26, 28, 16, 56] (by decide)), (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 26, 28] (by decide)), (m.upC 24 1 [25, 26, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)), ⟨(m.upC 24 1 [25, 28, 8] (by decide)), (m.upC 24 1 [26, 28, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩, ⟨(m.lowC 24 1 [25, 26, 28, 16, 56] (by decide)), (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)), (m.upC 25 0 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 25 0 [24, 17, 57] (by decide)), ⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 29] (by decide)), (m.upC 25 1 [24, 27, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)), ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 24, 18] (by decide))⟩, ⟨(m.upC 26 0 [27, 24, 58] (by decide)), (m.upC 26 0 [27, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 24, 30] (by decide)), (m.upC 26 1 [27, 24, 18] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 58] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 30, 58] (by decide)), ⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 18, 58] (by decide)), ⟨(m.upC 26 1 [24, 10, 58] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 25, 11] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 59] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)), ⟨(m.upC 27 0 [26, 11, 59] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩, ⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 25, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), ⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), ⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)), (m.upC 28 1 [29, 24, 20] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [24, 20, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), ⟨(m.upC 29 0 [28, 31, 61] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)), ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 21, 61] (by decide)), (m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)), ⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.sepC 31 (by decide)), (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 27, 23] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 23, 15] (by decide)), (m.upC 31 1 [27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)), ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [35, 38, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 50, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), ⟨(m.upC 35 0 [34, 33, 43] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), ⟨(m.upC 35 0 [34, 43, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 43] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.upC 35 0 [33, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [33, 43, 3] (by decide)), ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [39, 43, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [43, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 33, 43] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)), (m.upC 35 1 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 43] (by decide)), (m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 51] (by decide)), (m.upC 35 1 [34, 43, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)), (m.upC 35 1 [33, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 51] (by decide)), (m.upC 35 1 [33, 39, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [33, 43, 51] (by decide)), ⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [33, 51, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 43, 3] (by decide))⟩, ⟨(m.upC 35 1 [39, 51, 3] (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.upC 36 0 [37, 38, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 0 [37, 44, 52] (by decide)), ⟨(m.upC 36 0 [37, 52, 4] (by decide)), (m.upC 36 0 [38, 44, 52] (by decide))⟩⟩, ⟨⟨(m.upC 36 0 [38, 52, 4] (by decide)), (m.upC 36 0 [44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 0 [37, 38, 32, 44, 52] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 52, 4] (by decide)), ⟨(m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 38, 44] (by decide)), (m.upC 36 1 [37, 38, 52] (by decide))⟩, ⟨(m.upC 36 1 [37, 38, 4] (by decide)), (m.upC 36 1 [37, 44, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 1 [37, 44, 4] (by decide)), ⟨(m.upC 36 1 [38, 44, 4] (by decide)), (m.upC 36 1 [44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)), ⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 5] (by decide)), (m.upC 37 1 [39, 33, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 37 1 [39, 33, 53] (by decide)), ⟨(m.upC 37 1 [39, 33, 5] (by decide)), (m.upC 37 1 [39, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [39, 53, 5] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩, ⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 54] (by decide)), ⟨(m.upC 38 0 [39, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 46] (by decide)), ⟨(m.upC 38 1 [39, 36, 54] (by decide)), (m.upC 38 1 [39, 34, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 34, 54] (by decide)), (m.upC 38 1 [39, 34, 6] (by decide))⟩, ⟨(m.upC 38 1 [39, 46, 54] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)), ⟨(m.upC 38 1 [36, 34, 6] (by decide)), (m.upC 38 1 [36, 46, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 47] (by decide)), (m.upC 39 0 [38, 37, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 37, 7] (by decide)), ⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 0 [37, 35, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 55] (by decide)), (m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 47] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 37, 55] (by decide)), (m.upC 39 1 [38, 37, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [37, 35, 47] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 40 (by decide)), ⟨(m.upC 40 0 [41, 42, 56] (by decide)), (m.upC 40 0 [41, 44, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 0 [42, 44, 8] (by decide)), (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))⟩, ⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)), (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.upC 40 1 [41, 42, 44] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)), (m.upC 40 1 [41, 42, 8] (by decide))⟩, ⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 44, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)), ⟨(m.upC 40 1 [44, 56, 8] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)), (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 43, 33] (by decide)), (m.upC 41 0 [40, 43, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)), ⟨(m.upC 41 1 [43, 33, 57] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 57, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [43, 40, 58] (by decide)), ⟨(m.upC 42 0 [43, 34, 58] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [40, 34, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 34] (by decide)), (m.upC 42 1 [43, 40, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 40, 10] (by decide)), ⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 58, 10] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 42 1 [40, 46, 58] (by decide)), ⟨(m.upC 42 1 [40, 34, 58] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)), ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)), ⟨(m.upC 44 1 [45, 36, 12] (by decide)), (m.upC 44 1 [46, 40, 36] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)), (m.upC 44 1 [40, 36, 60] (by decide))⟩, ⟨(m.upC 44 1 [40, 36, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 44 1 [45, 46, 36, 60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 40, 36, 60, 12] (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 61] (by decide)), (m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 1 [44, 47, 61] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 37, 61] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 37, 61] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.upC 46 0 [47, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [47, 62, 14] (by decide)), (m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.sepC 47 (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩, ⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 32] (by decide)), ⟨(m.upC 48 0 [49, 16] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [52, 32] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩, ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 33] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [54, 48, 36] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 36, 20] (by decide)), (m.upC 52 1 [53, 54, 48] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 20] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)), ⟨(m.upC 52 1 [54, 48, 20] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 61] (by decide)), (m.upC 53 0 [52, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)), ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 1 [52, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)), ⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 38] (by decide)), (m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [55, 62, 38] (by decide)), ⟨(m.upC 54 0 [55, 62, 22] (by decide)), (m.upC 54 0 [55, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 62, 38] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [52, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 39] (by decide)), (m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)), ⟨(m.upC 55 0 [54, 39, 23] (by decide)), (m.upC 55 0 [51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)), ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [58, 48, 40] (by decide)), ⟨(m.upC 56 0 [58, 48, 24] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [48, 40, 24] (by decide)), (m.upC 56 1 [57, 58, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 48, 40] (by decide)), (m.upC 56 1 [57, 48, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 48, 40] (by decide)), (m.upC 56 1 [58, 48, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [48, 40, 24] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 62] (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)), (m.upC 58 0 [56, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), ⟨(m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)), (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 62] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩, ⟨(m.upC 59 0 [58, 63, 51] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [58, 51, 27] (by decide)), ⟨(m.upC 59 0 [58, 43, 27] (by decide)), (m.upC 59 0 [57, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [63, 51, 43] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩, ⟨(m.upC 59 0 [51, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 57, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)), (m.upC 59 1 [58, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.upC 60 0 [61, 62, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 62, 44] (by decide)), (m.upC 60 0 [61, 62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)), ⟨(m.upC 60 0 [61, 52, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 62, 52] (by decide)), (m.upC 60 1 [61, 62, 44] (by decide))⟩, ⟨(m.upC 60 1 [61, 62, 28] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)), ⟨(m.upC 60 1 [61, 52, 44] (by decide)), (m.upC 60 1 [61, 52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 44, 28] (by decide)), (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.pinC 61 0 (by decide)), (m.pinC 61 1 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 63] (by decide)), (m.upC 61 1 [60, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 57] (by decide)), (m.upC 61 1 [63, 53] (by decide))⟩, ⟨(m.upC 61 1 [63, 45] (by decide)), (m.upC 61 1 [63, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.upC 61 1 [57, 53] (by decide)), ⟨(m.upC 61 1 [57, 45] (by decide)), (m.upC 61 1 [53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [53, 29] (by decide)), (m.upC 61 1 [45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 61, 59] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)), ⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)), (m.upC 63 1 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 47] (by decide)), (m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)), ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 0 5 (by decide))⟩⟩, ⟨⟨(m.conC 5 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.conC 8 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨(m.conC 11 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 3 0 (by decide))⟩⟩, ⟨⟨(m.bitC 3 1 (by decide)), (m.bitC 3 2 (by decide))⟩, ⟨(m.bitC 3 3 (by decide)), (m.bitC 3 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.bitC 3 5 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩, ⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 5 4 (by decide))⟩, ⟨(m.bitC 5 5 (by decide)), (m.bitC 7 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 5 (by decide)), ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩, ⟨⟨(m.bitC 9 2 (by decide)), (m.bitC 9 3 (by decide))⟩, ⟨(m.bitC 9 4 (by decide)), (m.bitC 9 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 (by decide)), ⟨(m.bitC 11 1 (by decide)), (m.bitC 11 4 (by decide))⟩⟩, ⟨⟨(m.bitC 13 4 (by decide)), (m.bitC 14 2 (by decide))⟩, ⟨(m.bitC 14 3 (by decide)), (m.bitC 17 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 (by decide)), ⟨(m.bitC 17 2 (by decide)), (m.bitC 17 3 (by decide))⟩⟩, ⟨⟨(m.bitC 17 4 (by decide)), (m.bitC 17 5 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 18 2 (by decide)), ⟨(m.bitC 18 3 (by decide)), (m.bitC 18 4 (by decide))⟩⟩, ⟨⟨(m.bitC 18 5 (by decide)), (m.bitC 20 0 (by decide))⟩, ⟨(m.bitC 20 1 (by decide)), (m.bitC 20 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 22 0 (by decide))⟩⟩, ⟨⟨(m.bitC 22 3 (by decide)), (m.bitC 23 0 (by decide))⟩, ⟨(m.bitC 23 1 (by decide)), (m.bitC 23 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 23 4 (by decide)), ⟨(m.bitC 24 0 (by decide)), (m.bitC 24 1 (by decide))⟩⟩, ⟨⟨(m.bitC 24 2 (by decide)), (m.bitC 24 3 (by decide))⟩, ⟨(m.bitC 24 4 (by decide)), (m.bitC 24 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 (by decide)), ⟨(m.bitC 26 2 (by decide)), (m.bitC 27 0 (by decide))⟩⟩, ⟨⟨(m.bitC 27 1 (by decide)), (m.bitC 27 3 (by decide))⟩, ⟨(m.bitC 27 4 (by decide)), (m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.bitC 31 1 (by decide)), ⟨(m.bitC 33 0 (by decide)), (m.bitC 33 1 (by decide))⟩⟩, ⟨⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩, ⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 (by decide)), ⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩⟩, ⟨⟨(m.bitC 34 3 (by decide)), (m.bitC 34 4 (by decide))⟩, ⟨(m.bitC 34 5 (by decide)), (m.bitC 35 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 0 (by decide)), ⟨(m.bitC 36 1 (by decide)), (m.bitC 36 2 (by decide))⟩⟩, ⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 3 (by decide)), ⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩⟩, ⟨⟨(m.bitC 39 2 (by decide)), (m.bitC 39 4 (by decide))⟩, ⟨(m.bitC 39 5 (by decide)), (m.bitC 40 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.bitC 40 1 (by decide)), ⟨(m.bitC 40 2 (by decide)), (m.bitC 40 3 (by decide))⟩⟩, ⟨⟨(m.bitC 40 4 (by decide)), (m.bitC 40 5 (by decide))⟩, ⟨(m.bitC 41 1 (by decide)), (m.bitC 41 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 0 (by decide)), ⟨(m.bitC 43 1 (by decide)), (m.bitC 43 2 (by decide))⟩⟩, ⟨⟨(m.bitC 43 3 (by decide)), (m.bitC 44 5 (by decide))⟩, ⟨(m.conC 4 (by decide)), (m.bitC 47 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 2 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 48 0 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 48 3 (by decide)), (m.bitC 48 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 5 (by decide)), ⟨(m.bitC 51 0 (by decide)), (m.bitC 51 1 (by decide))⟩⟩, ⟨⟨(m.bitC 51 2 (by decide)), (m.bitC 51 3 (by decide))⟩, ⟨(m.bitC 51 4 (by decide)), (m.bitC 51 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 54 0 (by decide)), ⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 54 5 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 58 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 (by decide)), ⟨(m.bitC 58 2 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.bitC 58 3 (by decide)), (m.bitC 58 4 (by decide))⟩, ⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 59 4 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 3 (by decide)), ⟨(m.bitC 61 4 (by decide)), (m.bitC 62 3 (by decide))⟩⟩, ⟨⟨(m.poolC true [19] [16, 32] 0 1 (by decide)), (m.poolC true [7, 19] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [7, 22] [32] 0 0 (by decide)), (m.poolC true [7, 35] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.poolC true [7, 35] [32] 0 0 (by decide)), ⟨(m.poolC true [7, 35] [32] 0 1 (by decide)), (m.poolC true [7, 38] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 26] [16] 1 0 (by decide)), (m.poolC true [11, 26] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 35] [32] 0 1 (by decide)), (m.poolC true [19, 21] [16] 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 25] [16] 0 0 (by decide)), ⟨(m.poolC true [19, 25] [16] 1 0 (by decide)), (m.poolC true [19, 26] [16] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 26] [16] 1 0 (by decide)), (m.poolC true [19, 31] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [19, 35] [16] 0 0 (by decide)), (m.poolC true [19, 35] [16] 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [19, 35] [32] 0 0 (by decide)), ⟨(m.poolC true [19, 35] [32] 0 1 (by decide)), (m.poolC true [19, 37] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 38] [32] 0 1 (by decide)), (m.poolC true [19, 41] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [19, 55] [16] 0 0 (by decide)), (m.poolC true [19, 55] [32] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 55] [32] 0 1 (by decide)), ⟨(m.poolC true [19, 59] [16] 0 0 (by decide)), (m.poolC true [19, 59] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 59] [32] 0 0 (by decide)), (m.poolC true [19, 59] [32] 0 1 (by decide))⟩, ⟨(m.poolC true [21, 25] [16] 1 0 (by decide)), (m.poolC true [21, 35] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.poolC true [22, 35] [16] 0 0 (by decide)), ⟨(m.poolC true [22, 35] [16] 1 0 (by decide)), (m.poolC true [25, 35] [16] 1 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 35] [16] 0 0 (by decide)), (m.poolC true [26, 35] [16] 1 0 (by decide))⟩, ⟨(m.poolC true [31, 38] [32] 0 1 (by decide)), (m.poolC true [35, 37] [32] 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 38] [32] 0 0 (by decide)), ⟨(m.poolC true [35, 38] [32] 0 1 (by decide)), (m.poolC true [35, 42] [32] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 47] [32] 0 1 (by decide)), (m.poolC true [35, 55] [32] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 59] [16] 1 0 (by decide)), (m.poolC true [35, 59] [32] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [35, 59] [32] 0 1 (by decide)), ⟨(m.poolC true [38, 42] [32] 0 1 (by decide)), (m.poolC true [38, 59] [32] 0 1 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 11, 19] [] 0 0 (by decide)), (m.poolC true [7, 11, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 11, 55] [] 0 0 (by decide)), (m.poolC true [7, 19, 21] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 19, 25] [] 0 0 (by decide)), ⟨(m.poolC true [7, 19, 35] [] 0 0 (by decide)), (m.poolC true [7, 19, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 19, 38] [] 0 0 (by decide)), (m.poolC true [7, 19, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 19, 47] [] 0 0 (by decide)), (m.poolC true [7, 19, 55] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.poolC true [7, 19, 59] [] 0 0 (by decide)), ⟨(m.poolC true [7, 21, 35] [] 0 0 (by decide)), (m.poolC true [7, 21, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 21, 41] [] 0 0 (by decide)), (m.poolC true [7, 22, 25] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 25, 35] [] 0 0 (by decide)), (m.poolC true [7, 25, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7, 25, 59] [] 0 0 (by decide)), ⟨(m.poolC true [7, 26, 35] [] 0 0 (by decide)), (m.poolC true [7, 26, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 31, 35] [] 0 0 (by decide)), (m.poolC true [7, 35, 37] [] 0 0 (by decide))⟩, ⟨(m.poolC true [7, 35, 42] [] 0 0 (by decide)), (m.poolC true [7, 35, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [7, 35, 59] [] 0 0 (by decide)), ⟨(m.poolC true [7, 38, 41] [] 0 0 (by decide)), (m.poolC true [7, 38, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [7, 47, 55] [] 0 0 (by decide)), (m.poolC true [11, 19, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 19, 37] [] 0 0 (by decide)), (m.poolC true [11, 19, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 19, 42] [] 0 0 (by decide)), ⟨(m.poolC true [11, 19, 44] [] 0 0 (by decide)), (m.poolC true [11, 19, 47] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 19, 59] [] 0 0 (by decide)), (m.poolC true [11, 21, 22] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 21, 26] [] 0 0 (by decide)), (m.poolC true [11, 21, 35] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.poolC true [11, 22, 55] [] 0 0 (by decide)), ⟨(m.poolC true [11, 25, 35] [] 0 0 (by decide)), (m.poolC true [11, 26, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 31, 35] [] 0 0 (by decide)), (m.poolC true [11, 31, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [11, 35, 37] [] 0 0 (by decide)), (m.poolC true [11, 35, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [11, 35, 47] [] 0 0 (by decide)), ⟨(m.poolC true [11, 35, 55] [] 0 0 (by decide)), (m.poolC true [11, 35, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11, 35, 62] [] 0 0 (by decide)), (m.poolC true [11, 41, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13, 19, 35] [] 0 0 (by decide)), (m.poolC true [13, 19, 59] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [13, 19, 62] [] 0 0 (by decide)), ⟨(m.poolC true [13, 26, 35] [] 0 0 (by decide)), (m.poolC true [13, 35, 37] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [13, 35, 41] [] 0 0 (by decide)), (m.poolC true [19, 21, 25] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 21, 26] [] 0 0 (by decide)), (m.poolC true [19, 21, 35] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 21, 42] [] 0 0 (by decide)), ⟨(m.poolC true [19, 21, 55] [] 0 0 (by decide)), (m.poolC true [19, 21, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 22, 25] [] 0 0 (by decide)), (m.poolC true [19, 22, 31] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 22, 35] [] 0 0 (by decide)), (m.poolC true [19, 22, 37] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.poolC true [19, 22, 41] [] 0 0 (by decide)), ⟨(m.poolC true [19, 22, 42] [] 0 0 (by decide)), (m.poolC true [19, 22, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 25, 35] [] 0 0 (by decide)), (m.poolC true [19, 25, 42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 25, 55] [] 0 0 (by decide)), (m.poolC true [19, 25, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 26, 31] [] 0 0 (by decide)), ⟨(m.poolC true [19, 26, 35] [] 0 0 (by decide)), (m.poolC true [19, 26, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 28, 35] [] 0 0 (by decide)), (m.poolC true [19, 31, 35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 31, 37] [] 0 0 (by decide)), (m.poolC true [19, 35, 37] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [19, 35, 38] [] 0 0 (by decide)), ⟨(m.poolC true [19, 35, 41] [] 0 0 (by decide)), (m.poolC true [19, 35, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 35, 44] [] 0 0 (by decide)), (m.poolC true [19, 35, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 35, 55] [] 0 0 (by decide)), (m.poolC true [19, 35, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 35, 62] [] 0 0 (by decide)), ⟨(m.poolC true [19, 37, 38] [] 0 0 (by decide)), (m.poolC true [19, 37, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 37, 47] [] 0 0 (by decide)), (m.poolC true [19, 37, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 37, 59] [] 0 0 (by decide)), (m.poolC true [19, 38, 41] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.poolC true [19, 38, 42] [] 0 0 (by decide)), ⟨(m.poolC true [19, 38, 47] [] 0 0 (by decide)), (m.poolC true [19, 38, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 41, 42] [] 0 0 (by decide)), (m.poolC true [19, 41, 47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [19, 41, 55] [] 0 0 (by decide)), (m.poolC true [19, 41, 59] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [19, 42, 55] [] 0 0 (by decide)), ⟨(m.poolC true [19, 42, 59] [] 0 0 (by decide)), (m.poolC true [19, 47, 55] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [19, 47, 59] [] 0 0 (by decide)), (m.poolC true [19, 55, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 22, 26] [] 0 0 (by decide)), (m.poolC true [21, 22, 31] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [21, 22, 35] [] 0 0 (by decide)), ⟨(m.poolC true [21, 22, 55] [] 0 0 (by decide)), (m.poolC true [21, 25, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [21, 26, 35] [] 0 0 (by decide)), (m.poolC true [21, 26, 55] [] 0 0 (by decide))⟩, ⟨(m.poolC true [21, 31, 35] [] 0 0 (by decide)), (m.poolC true [21, 35, 38] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [22, 25, 26] [] 0 0 (by decide)), ⟨(m.poolC true [22, 25, 31] [] 0 0 (by decide)), (m.poolC true [22, 26, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [22, 26, 55] [] 0 0 (by decide)), (m.poolC true [22, 26, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [22, 35, 55] [] 0 0 (by decide)), (m.poolC true [22, 35, 59] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.poolC true [22, 37, 55] [] 0 0 (by decide)), ⟨(m.poolC true [22, 41, 55] [] 0 0 (by decide)), (m.poolC true [25, 26, 35] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [25, 31, 59] [] 0 0 (by decide)), (m.poolC true [25, 35, 38] [] 0 0 (by decide))⟩, ⟨(m.poolC true [25, 35, 41] [] 0 0 (by decide)), (m.poolC true [25, 41, 42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [26, 35, 37] [] 0 0 (by decide)), ⟨(m.poolC true [26, 35, 38] [] 0 0 (by decide)), (m.poolC true [26, 35, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [26, 35, 55] [] 0 0 (by decide)), (m.poolC true [26, 35, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [26, 35, 62] [] 0 0 (by decide)), (m.poolC true [26, 37, 55] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [26, 55, 59] [] 0 0 (by decide)), ⟨(m.poolC true [31, 35, 38] [] 0 0 (by decide)), (m.poolC true [31, 35, 41] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [31, 35, 55] [] 0 0 (by decide)), (m.poolC true [31, 35, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [31, 38, 55] [] 0 0 (by decide)), (m.poolC true [35, 37, 41] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 37, 47] [] 0 0 (by decide)), ⟨(m.poolC true [35, 37, 55] [] 0 0 (by decide)), (m.poolC true [35, 38, 42] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 38, 55] [] 0 0 (by decide)), (m.poolC true [35, 38, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 38, 62] [] 0 0 (by decide)), (m.poolC true [35, 41, 42] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [35, 41, 47] [] 0 0 (by decide)), ⟨(m.poolC true [35, 41, 55] [] 0 0 (by decide)), (m.poolC true [35, 41, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [35, 42, 55] [] 0 0 (by decide)), (m.poolC true [35, 42, 59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [35, 42, 62] [] 0 0 (by decide)), (m.poolC true [35, 47, 55] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [35, 55, 59] [] 0 0 (by decide)), ⟨(m.poolC true [38, 41, 55] [] 0 0 (by decide)), (m.poolC true [41, 42, 59] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [47, 55, 59] [] 0 0 (by decide)), (m.poolC false [3] [] 0 0 (by decide))⟩, ⟨(m.poolC false [5] [] 0 0 (by decide)), (m.poolC false [9] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [17] [] 0 0 (by decide)), ⟨(m.poolC false [18] [] 0 0 (by decide)), (m.poolC false [20] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [23] [] 0 0 (by decide)), (m.poolC false [24] [] 0 0 (by decide))⟩, ⟨(m.poolC false [27] [] 0 0 (by decide)), (m.poolC false [33] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.poolC false [34] [] 0 0 (by decide)), (m.poolC false [36] [] 0 0 (by decide))⟩, ⟨(m.poolC false [39] [] 0 0 (by decide)), (m.poolC false [40] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [51] [] 0 0 (by decide))⟩, ⟨(m.poolC false [54] [] 0 0 (by decide)), (m.poolC false [58] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
end Cert123355
namespace Q7.Orbit123355
open Cert123355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 61, 14, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123355
namespace Packed123355
open Replay
def s0 := Cert123355.trie
theorem start {f : Nat → Bool} (c : Cert123355.Roots f) : Good f s0 := init c
end Packed123355
namespace Packed123355
open Replay
def a0 : List Nat := [1879216128,2952957953,5100441602,9395408899,17985343492,2953023493,5100507142,9395474439,17985409032,5100638217,17986326538,2555188035206958122131335024651,37316956172,39464439821,43759407118,52349341711,39464570896,43759538193,52349472786,234555518615963271040208915,28589718409236,81366276542485,151735020720150,81367350284311,151736094461976,151742536912921,85764323119130,156133067296795,156141120360476,314497105629213,332089291673630,367273663762463,437642407940128,367275274375201,437644018552866,367277421858851,437646166036516,437650461003813,94561490014246,164930234191911,164938287255592,314498179502121,340886458568746,376070830657579,446439574835244,446440111706157,376074588753966,446447627898928,182532621045809,332092513292338,340888606314547,393665164447796,464033908625461,393665701318710,464041961689143,43222798392,59866386489,40538443834,51276124219,59866058812,51275862077,59865796670,268409573888082166671675455,354084893528128,424454711447617,424462765494341,420063645241414,560802207469639,420062571237448,560802207338569,560802207076426,217721826545739,217722363416652,499231704059982,494840100655184,494840100393041,490440980402258,490440980140115,560810798452820,490439906398293,560810798059606,27652165719,28725907544,30873391193,27114180698,27113132123,28725973084,30873456733,27651051614,27650003039,30873587808,3505984024444309669313946652769,62016098402,63089840227,65237323876,61478113381,61477064806,63089905767,65237389416,62014984297,65237520490,65236209771,292594584795459331124433004,230924556079213,230924555030638,222119872073839,521231064535152,538823250579569,512433896722546,512433895673971,521229989744756,521229988696181,538822175789174,538822174740599,503629212717176,244119770468473,261711956512890,230925093015675,230925091967100,261713567125629,244119232548990,244119231500415,261711418593408,261711417544833,226518455521410,525629111111811,543221297156228,512434433659013,512434432610438,543222907768967,525628573192328,525628572143753,543220759236746,543220758188171,508027796164748,244120306421901,244120305373326,235315622416527,552019000922256,525629647065233,525629646016658,552017926131859,552017925083284,516824963059861,261714640212118,261714639163543,252909956206744,543224518774937,538825934344346,552021148668059,543223980855452,543223979806877,552020073877662,534419296850079,3763492479938578831914531950752,68995682465,68994109602,309521907705524752691892388,565217435881637,565217435619494,565217434046631,565215825006760,565215824482473,565213676998826,565213675950251,391707462333522993746317486,278084522922517463984017584,282920816586871526075568305,35864398066821676568755,2911835669138786464642304774324,195416556520666202958245878791675121851,120584590657204379821017785255318902935158329249987,299849025210910239417864388,292591632992110981029728453,2396910654813924886359117566152,3909566533113974988,2149305720667533018003201462478,3228691500125908584104825393362,2911761924663645854868837699797,394127380098167098524766425,282919045699440449958613210,282919045699440449954386139,36602664210308137226461,394127380098164898964639966,23853292336130610137235170267435231,23854421418456275657709227801252068,2456343869352921047289408688359,3639077842228515048,3639216382842933481,301302427095274,262366273099693114425217263,23692162141631490053393275460751627,3565411190811532018876851425550,27423967107993678410942685085503762,19960287941298751254302441825538332,9456664883737351127681713165336096104111313193,96914870571,35569610511186507862317,278083342348904531904106798,2278058739635701282138912624944,3882325049794409008070263050545,3010881754089642880998727749938,105504739635,281710119807759430652727604,281709824659849853253325109,103893209398,79197147447,384867460550968,455236204728633,384867460419898,455244794794299,336491096281404,402462331343165,472831075520830,472830538518847,402461793947968,472830538125633,472839128584514,345288263438659,345288263176516,411259498238277,481628242415942,481627705282887,411258960843080,481627705020745,9933263179,10470134092,11543875918,13691359568,44297195857,44834066770,45907808596,48055292246,415665598665047,415665598402904,415665597878617,424462228558170,424462227771739,415663987790172,415663987265885,18524246366,19061117279,20134859105,22282342755,52888179044,53425049957,54498791783,56646275432,204531982307689,486042933825898,486042933563755,486042931990892,494839563719021,486041322951022,486041321378159,248518890852720,521231599571313,530028230513010,530028229464435,521229990007156,521223546507637,266113223659894,547622564303223,547622563254648,538822175265145,279308974526842,270508584964475,560818315170172,560818314645885,552020074140030,552020073091455,552017926656384,552013630640513,3575315922117886213334668874116,287751354272524665667129733,103895175558,235283010780315527776698346278472454536,104966951305,87250211210,3228787004822648014279708709259,3621331758918406540,278084965860554613538886030,2951383251211518346424563863951,2951383251211518346424563962256,360286017987654852763095447,29207848483590993992054695003427224,288963674725447205700964761,288964117447304974730203546,35273940118061768184220,195415907434041270216235591349547635103,25976132520603170509217,298636704595842725539156387,262366421232184416066539940,523421762294182,3765464539717800360,2307772928242624099794636083625,2911758293311394482908422017450,4341982469310321067,3704061686203349553956886614444,17217444018808348951567052540803645335059796409,4125387429094134241,87789048290,105505788388,9655417430976418862912368667660775,18905473919114664343314282562425323,3087264418805415055873806531096264670142151081022158572736052335940085,113899953309857025938059292413109782107605276871508538492760724185755250010190007167554047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 77715049556786978418509142978739968293624527920071080781386000373659781899555013203699438327694709950764028129110260970888903266726179635343034203875903155176963386959334964350246380150612311619710094897826212428055613459765311647465224541972501399540519871041105418208825956179254449344345344715665310977954377667233968234656641389521572740602776893822734718074404930212731670211144383768296558721776643278846777968172191638208831175698097330248294532449197625755415484172409017505904311755149822601499355058290678832370205764870531376555577450134860473503472907107362921885582860703406887544528246790810694817444942038701508469520981036506268483040064248667225098620474013167338383412795863361458799222114981251413069410141784855799021362797132040896561121224800605574998063841896179002085139536062428759719648076944229435708877533294820983771421383814072554588955562563039398903385143673296850775626919556269156699997391854261829082768228057722545855048328562647923224747341282677094674632826008734039726082434335071393109179020455757559892640620596416769806818722034049401958691870229204899439983879245816200678444679333859596376157978094408837323524721001669631634404945798952942273053904437121878604586162499653948649963122343889645011226981965760611921443805864230129530126567368105580225873364031893846876050353051049262752002065818128031298160629009157906788226608194766982104494048657634199857844496413113877735475270292260025869167905278628852529814302103506036824072829938311869782690464919672224992208068742773733614683796410146201791897591600741664550946022882953600136145586897781422239528650553559331776070062589889060383079786534863440663685176388317533639873154740950452523705261584766549256395911767888836643965748752884885678868706144845981805634558890587083718521013721717253298954003137419140447028259253442991516056181351771383712060318169346565385446511147901071456053352952908391530096334930234826811846870809536572677594254665837604199418897057920435138372396693441151680335012722353625161346757315658744849233237517974624983025623287137662147570649251924993485277929688103905642068382559410698250560151614374246729829228101402315092540114072895449492892124957684312894937241557981781076626322630082209526113407440039124508861119124043107503668810192590107226647905420059572865622182132864760000866847992525511645943436836760159234806865785152935941018750050474302081966959138146156251813649109934013136999697223407389421263471606590813918957499054117019829811849815273310621959851667316119358854505197456005158403419503705998955963024988628170551574730449361367773845940495307341288833097926833289124536330837716788729144039550407482705549721795735060157961240720212216632387182249729618387298157340191791005448998443153909541111363605140892028545483505888900883138554673335965329566392776140802717376810546172646986511432374105667707601253028760757726627007955609843616021423875496328045899980762252783369412596769917377613767292079842285601362659336176484857649110511074628965482692160647026740258461119909620793754236370983355115604175095474113964882337347200198181993986885258553043017766997990678695430569227697799125532041464734615728900030925287829731217364291527900035211936473667791197040680509062913980414984695792453448960533120252019805749567976189763605555248214029594340562209867885435026536821332704457374554131643182510864618939895238723232581713516991098530856483704071802540438638339143623454102911487885010115443283329839510399285096807951253841335644057076596236919741203214652800880517728796340018304211779737272361766843441340947037138607673003265248349818428186469781904096415812776293399235236512332752123473499362994978684081503703722958103967936671924045973247980058694651410388590462999353187488516570716785562812396451944914397486181816213411755556521138138386888754359770643239403153999655407731613800671421977427363266468518397300133646539476922856283856769542216356448227908437613980308735195428405743976450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535609512552756847206148739634,216682743832433363006815144208121401928,292591632992073584747287113,975887037007862754302722943498689242007482647678423632,1775128179374956497860957062638302279111252,3765460141133337173,276876040095007368611959384,1775128179374956497861400324928026592809561,2149302093151934221578200552089,33796921365341534589768,30344317139579113318581085848408908,276875301000062981915251538,4125457806428246948,276876040094976568594076587,290176733156181688892986307,152211616313003938397600338582597800925,108191323102,96913888223,10214737758701295420821897290730760684863362037,29207848475128070496804152081126390,3909592908510598135,2436542868483224438378930082814,437641866908671]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 202359902322937357585636802592765137339376058854840201623435481486180582920057604595511922859013655621599648011294338063184409271999050598444587824622409261202551735119371359067560839637618242489659110583146941473462459308372922473750443332488527676106784541181047279579759167009226466854492807039444520674602919166773730241034470001562429411268379039021929454199336918820641165873880774368083456963876995590942864694271692839362327661157232321483129893459507389052272400936355470375878931941798048314051469990737467255848181051307655404070565110823575138826782567966198630302598224831768322678053730805138614659620546406811535172883721081468042228314354759631411132162754628483169439542515824441221506117260064378776480011958206299708711941676720014641158947468393932785742172787211621371803821569049584587451012364136003231572769286724182850925032137196879446132416703896083551564675105005740386648041400548491478893615144128551977572474943158427263702913730112252695717564659228968885365403071850290530701159299210910870887895282062339917273335383401110661095751180800803784121479796430505335143883555471035674935507787078890702841142788545332141169393289922856631968379532343393114823433228070564136374607789224345559645838289100257501941839701283460093736813019433796964980874433941710046514816595474784879758489101027277145026206690593532237946804205414375501339197429763169461594849300506394113214970631236303321013596258971154031095553456083357826394700024172938212490289319423512687902550914783320485545102646611561418467874128142140738551559847675429132359654958457440172843265050228909248473863249789999629050124262303584840343177755112397055504971056872721984282860892501665182574335115716145041910528911168672883698957896926144420534364473228991613512880471932171539341879389083212340502004751454168686853513102241521561051386157512142935789391360042280609478785838532827092887978515755900760859204490001011729171136140323106932590428571573385826303757084255776743729628462446626287002329430447796397134860592697166122344555400495020061654043385970293836265944358790706492047363072815572954518646852130878082991159456346140581478251910758702217976420853025074166888008296522845000378725562754105904728734699729298194301813812168790144224438835450860843668421626955873032914311200020097892434937080732149072597879655437286773417708216116953226599632852686538056727127148708473855561525235724194781842705674913272368019066763746962311112372830227183795312526376463837571813612101981028829587237881122106823218776945178490930651712386102529956874660081802114349731429551300479970496550427912427955870518962969410721368450234468629821206722678024905267578199066248715320556585299585569185882609932385785491786208835616669611476728523934444392565777748473983295859334576)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [239270694708249153509801625842879829003,503629208491020,503578741609487,16227878910976850162965448258753555,296878340314207,2432069154112705633,296886931231843,296900086699109,103894127718,18580499721313644109044896724686056,18580678042713053513882076243432681,2188861027780374527456269248100428677321994,282916093679888522831795515,207371981652914478223081146645960987967,36306507388855184987478,3837500130100778397,119122598256459178246598656560159404774934265927073,1246916230228928625388512524851884319053280,27425046475634084926445450285880805,653408613109380718850742864530307547272680,83679800649069527945171781986486930206726536959470,87787083247,2099730085343483331687061034483,1960137436335384901612512157546655365961215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1187124881972653546350254047693328238019513179084785202756998667421468425458396063458675838235774146421217012850434120870357233817797816831633326083174811175312964498013081580346256238512951434231592981672554669148206496878616800696698911033241964860911274749888045528305906323273428087513072046707494137367933715266200533332702466034235963297640266012119532581440772538798517499026077598149278883837959070896628097409052261129599066158396789572203639775662865672840149852514765357712672429173519228593082162384109136312166647904310520123149160195107375892946881666835361068894324788524119546119581648666558535129626368776868936968115753424891916349700568458953193527925166459963385979503083632818319822026517455817503585126048312059826545071860193215596793336558912466914698935758049989843088934153342884536681958394157145292241319004662454627681107705436600790882114868801021510300001787468267524970289421181508556032859866241368369834712747648834737578915291845555452846961008652355332564545331936476098901030218131135503917692673312288031447564492383469065606087138009572043101841035707668706864794580428772587122354315974847889187343053109016182876751628844492546582672685369695180337610420967435773705533871902291435668218664174901508483060584561306427465370405681625263558891054928276221958206329636977575238832540014923978988422734405610220997033607711320189573303241168565632987638491657072739269460791459823552569027478959976938928095263907937839072711223908536030706831638340875841160521155445989111123150779187619170369436775526443164538521769176001201908176532587256514287661588480500351456388407746037500001442031217334803568857148175918229773667862901644766936484574029583155993591613606339935265325874027203860926418326899620178707330473217054034912848225161280062420088715632564201337818038688104512814271630770353053760731419192729677754075210877563288182177798601598264585684398922425994036182294128225192208448471286990998889580144517058582181882982650513446131624923281174715243589616667811191390859342727607175173654453292420744408880425134798124974182595751944862949211455127734983297700240323559490549305542209167947236134388242926789295618139077439680205123741450029897316351972043767825498646416132145221045611928218810328545667321955467438393828668110493834872067769289164020906198932491765652247256538933813468008419150621618795219032940974176401941219308477175274135029908775425446233592781904967351111252455627294407240148531692288084954854071798440629244998316812079105975418275002793526539373885888774845455011536947855248907172481061543197510677444058014480867989377971577189453494333220656639007759431847529102924255152923646274836297636340946752852636574001615682536181717144667613617688316387245031192539739684295504667575596064545558334566421385123464189)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [17606557808537521260940070065706571,96914806364,79097585371516003404537866698260354656,10214819437101882288585710733390996746608842450,3152886988929308372,398256700478683982491115860978700583794412040023099651685459597024,10214737746736539617494194450730718758095558431,9655466961873960432356486201775906,28721070655522091056882353834104641,71112722287342327580050183888608582289881792139540179466884945,83679890031719413830586708470812135974656599922602,15740754399247557053280957216495535,664557956662821254756223303800290781334469414423238580,5444058785731890462588211404521718440623499496745112573882,373862678501307,26774177241236719932555139135903677,3208998097785976035963387910079,35781645956501757101854502235969399111552152574377049313745164201892124614,3565547801495147742045427472328,3882460451552205092419603273673,25290694910464607523260307734904720986958640535346382962536256574196946913,1344561126811308647812940779546219981324997227209854537151527304169554793704793217246199715839]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 273542750802393642690644177240439194390010643750887368139768953608088590458699468203708341540069570611408369185107802256513429316333941098823485718502005549326303263276572418807484537731424681009428815836296227876418456577996037938959648865367159042021672762433805337883855333084741993510235280810392047604176741608192637741871018744882447509842779612940479041592449712839637407718078573799593768183416820616839943368804477299306035340659010985526544942110610511565543086346453126967369713522652493471745163449784754853405360265470971028277150358309792526483833564468186887964668724835308019413626394525958245556363582639816295452466520236944404010685543389173196201773881161365424632204836954732392363697103522808368507234667415024395282306603635200045471144192886119195197553550178422500402031407037509071113826385730249802757373102149781662319544987481610021657373381435342039001728197259121216685200199580192691888264623354237281890471448396129137658269434164430358939910364683509861245329563891113275725447996379123721196053958257133186484809346266712719289868655504185644996071656631309245977922987048796067304759831893556668414243327201036083861705900163506672938662088127054779778020104146031701005429839766194065736718589271965798931119344023084897392873658682116472635172695166447402413030693962774968361495877066196272207401757381464176941767488883526749818351943005699286860287846061855535195294825823168674883290335313752834548984634256975544236485209924231062733247858088948561006229532175095209741850525722386500323396993459420676300958245939671037843505008779367319995123407841072469683040660926760237718052308955918432091129545121057316978586165200935759035149966277031180373363148797672364400287056858254686731892392639670984786571208861275403762859731907212944317022550090228548193313914023447931350685323895742399201824319151379892462967090390094645601136991560573158262439758337317554799288761661628264812129056100598659041660045797486283548174517564417768932982104921009186940574239435432171108399373369517432628847515628408446421302041056262711350769831297104430665861631727570005243248796979231558024906753926390989746569068052802903619437647766276563481009948161366950951101829995737457135842094863174764814135482096935012119645521696466213321925080068832265216777731208333626974158313309979233482643175557943605137809536751594587850454644940846403118972299800634104769164257422560660091521824159412937289401723176432908897214959976850553284370177024023387238971258500024405131936503797640741139181000792213263783756718178329653067315371059451231286151193991162873826229999779866943065833452281848876143775141374316143321380229544325387162262172825693737403807045043337459375715531784556910188399292564672962000837109793382059500012657265046285747213530334777663532044797823824525086168829)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1214270393329432000420995627227463173675181,118390286195049105831721116607815130152082954393774,1246916228849675240229598323333333902694680,28721021134292413909112796619020569,235283010780315527777004643835865798938,129353109641531644800594068570168744427888285358382,394139483107977440411195707,15984460230769244632283489151195454,1246916228849675240229598107149556672633321,3262532052951742454543773930484830172086717085616640462630492774242796,3100723007209394592399471331977476143759385699719183895563303471323637,26726662577780272379518814774284759939416414631595351744049131574227278335]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 19720555492095680923530727566330936563530928213192289030665275074504573925784337597113295881975568342972218544956359675687515894228608393346845922929988733176134681233228061961691925866999207395928167145806699464738547610744791012961373479962612971382849448649155009778663341561271019189689350480474315981306265082503621819864710032572311247284554948719504716330232087926511250903594959432183432248824930472317824788537762280345111950831971627958200365905636223446377663350100658524290827905756493001715117766845098432605603776639420484006532700464350772113906968054652738263301422622878315315279709413621032152647774934712736156848145824494579335854590211812388463757638981019299012438303917412345886997275384720660657299616551157446133498070964351324961739541600665972482905589006251479604344271496642053224755094806784702061898198883008581186301636222485164888099317249355727396846556281128691800189560859447586563774869044124390322522269131752897515445388709670444225391946502763400206969369558940080184046212021095414981089982983571925276457005564826970796230061815982089813022176840516424405398606948203783612020259875811849060098051314660438465767698737836754386571746314407819394024722944398543861837810275869428784776754249513942249938150067808238463042374076350921128065524899115564147070678400555072393731988087887389605062447218167331750310497567763071564182232483405691739045961535997776735717790851940575354488910640023729321927860065921261304226729569091985070094461434732572419202070575104296317038241761865744221153718633979837720708440270124615670493129200453955061575810606777435093225474648866017365237090386775455432720269119861271972971662146882319746454125641817904231096981722710447910212903251961679222705586221935958329581044359769382027681676647887371961766005730038075485032419524469268625527655390289646482337734120251371763093221667759875556333291829154865169555589172904910013714902858576401638134478587814571115601154233274762722817872777996876311540945577590000346054553082395997656797016371815315388912394703198824522031726950094897583437844918458377596235104826207838772234636202846760217014448328288417448068840297192434135681342196646487668112857087657714838187108560230542441662283801081977166390950252846852785059455008051475631655200860615420432471437100471998763169120561561031932989052769831319368869004486982902382539498970352285064867868409793202004795808779346987243498293692576981809559717624422574466888997385432362247165376635514841038009232496889861437992292319888948388043301942341587328242013397967369672340432850292303178771646726164055063956722542513153281602792546088716669174375364575611486232811534367742148632347226124387348142986132805897658379622838401819166178647522064971484433808157196628)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [19960089892662723806599128646588937,152211453717001372098339612685127654027,2149302093890074174115677346470,299845630631632324575074983,18580519550115675460089556758600370,1077619606927566263390343149772332054841241758832532250,83679756227260186104576973539578800726355139369931,1704655879106499438612592897760901110531232009479695143065744790224606000722287583,292591632974065796194671584,33797569756140768762856,203120790812697915105254377,26726649124135011721344206272192787504468221435209769855122477472635427827,592427845425820861528249327713228243339050255139757578880832281599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2637781167963621885016874034777925206772201207795242146102575286419559971774482249725701905849150976246052956086085266749953112139102314647707602972344341797110502240578700764618437908729964880517964511453085424832547018537598684470712422196696434655907646302482164088546718497604200666909093090090299383949026943809408719500898017387388849846747700210428539266711314759815322952601930161314016462192317667398280191766038884359476900037832672228941406385432083734395791422596006686365718798704631128382538945189234465699403005893292671219514239966036042334005458188563916699623808435055934469776410322586342131629481452528382519273101812763652064804363177116018041615641852765807226784222946507064968499986408046274859121669419171757752870186469447972378743555900344950829293787293285769378613235773882074579659136845320082992086352593263259888197118682685398828391346937263024058778190957502145292971449105289729487953920387231100547694193665809865142522179690856075219804568861592357253422612796133426109417371430056167763442559753982045668447181496311276845053250795395466658195899778026746906498585204900424066271029937785690869182372191675322886434791766795567420751919637054454332237710778360479898226367910445015359377127266569407275846343290426910741942196045499161704749105907725497788813526596811016772832893843998450976605919725979226181115838762604605032833846682905876002016833406909169655850518151885593119102615663439516444834576734976415183785720072974426184814996919419470388805290937408987523154196036751175648554546941656699541982511507535231176082470415760081673126040892869966796221999571458260450278832324618198952867514050499737316894505691974789608876107821789421924915614360585694742623081494426707555481620975080707467044864113110956271100775196371895738586802754460596422736341787652803755706458221791293721148167914339622970458168622320265411717106150287903845371338000796935846456001319360781687809223860933470746504639751736332963283779057808471152732869789728349205553292185385785765650770593355534494409321313357172300525873228440991714310141609190146236996802053142523022141179437179982837967978716270729630284771439040928737497453029479320765169642950905113939542553905242449511884720051313590868973625054557269228418261039696017525686059479317504040998396423945041789163779998036409854182614376650628453570214932049184494096206157728306737729986227678866271495841301400262998273855915520783786597873902136791109977831915593039786894238533978150202740614028585789209673703852331223969989530648743608701336193384343889460717282003273603229974565568528332038234287142340744365264575003476355710806318782703545635992015929293232457662693475819613371403899711618032527032616877340705404590791024662890521320496178171277654398157875157)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10214813992585471936593868840280448192710450356,3693384939876981941,106044038373,81882488110,685505659764451420590672428209500513796873249897323870,604411276397578976568728235540548854816098,79098072179057051987729343221261737358,685511871280290793966730518328673524648525072876183008,282914322756406653020872161,282914322576209866403421666,2317619619892214603513534324196,1965623159137847453118843971575958638566896,4934154058606407241339514302860590429497769913707066518583985390558713,8092300876470825526220102328519190076184959431028406296063]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 995578283900284534446862547008828307676469454883503722519379213519869095194513156064161083131001635906901701113903683578610480678222938876751113005712421390253921946303691459292018525576066337577312824120560638398473560968998160111660631199693227823559432275834436937130994208834285639914986543264873747790643726437614987372091910961472943427739597426167419579587240784797402553724291317673900095437697706222610919240725619721859453967009390120917035197380302617027296108503820753057404968296112737554109443698052841535492020156043896705977225045761956994927261206239053789147516200101193701403294421806866702576995659100777064029464424342123292038702441510690909990210275324100765126492142991206125837006426052051659969200190908748337759005352811987919784082324199449859654588492065641157854730961868157048348377442246296562721227099529289414491975600229655067806447175342989863578293662072373033712195466118967033481779151666055664112892518733912351342416240745145858214298582466004793405620963416552464378986789953528146140193661291313311685286748646754332702322206373783458249920865877413441668712615047074602187763642027019769149234187693977099074760325276021958818095090962625746337455391689611150564384957487708647676612348338420902932182559151547951104432323091561497358481439813085464397353473459929281188367198080797252904204702653073894575269094286666213363943516692196804053903693474851836326585638560596469650960613671159846732836681835924453453313848730697413599556927178733777931585299746152469224341835588380313769631820706478265849846200538114876293112860983179935192979088544431487611639512017225213486604920697798787927137322613230360469342636237648289760531236735097756361062476782039428966412444505715287585350106288137789755144253024926882022024186669896167646583082150095307957873659969576708973126705741287961831609511285434578271754733463688854329908606610294531194375330935828733151797647265940025347989543169050648851390404829278964052510079107096977763248688505892123349469494535333354646033102914580697253596027136788474227028321114619158796086970893611415131599962683943304302435630762353040611315792795106011839038462867874956613350291182821034421797184276251046171247091263398799948552448084884460110703186208565048529781779410661261943626586853015766242275007748550639186623724401529441774650433005600408665868259088579892620400491949000120133774212038061266617847447341551179249406202686164613667058875000478164740405259021250240402796909888433428437393232467032141607321688631355173851765493745768572639390207834628162171030982186770365557541590426226827975943659550324883726100629055796175989186535466167637746617084074671623915740011626809365776700397986223640008073617602045095149562405083114068949930226081366281621)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2367219438898717858919283367524,19392261632577077708887936091856488,104967937641,103895572074,544502301713089836208141569729043363929711,83679890107965261302572317896666858561782118096546,394124871142814690421448362,2149305720667551032401710948011,79198068433,33797624074248030428948,176132364908463227563160824933768044321,3621327318456442797,109799776174,4050663126945079053199694045103,1246925536204102972847936440285734340403154,3842652930504078980343488716755,1059660674941837687888156460949114861057820516931641306,77945175886810151898124341256274481331374078816857393685798878,1980927738928345627981630283743,1077619607061359822947043389706856942905920850305228773,4853372954703912926423963754736125689103585271570422222528595143958527]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2537667498157314908745512526287030983498063184128297479144056802702653531608782304597694685741547992055586573481532799362533229409596504527545622985185520275024808048987534698834791547529539890237256826119553353733266174538072478886267003900802145182687437780594318814257046929425805408157716219192815969778773849655714411331084797991450914444539860216792702868135038565714600941010275628841096620515174571132426426835477416064725786347191071455323762983889462304747344730987031841089519433230463861163477868244961087228945392851018453141186155938083545187598293159905313398794021724785199178046884470406123500156017050970993529759820590733387755736873662253920867932167591110797154244413222314426601115005343440735774498709186330688523063216080473050680062705106725411502716098710558115442599704967607318957953252059332852490518190232995045080421492998660888148504416021958903385325996202730129975913451148593051428201864992935513118793401412405647642636326938177966908256033227654358932038459077403048578957115224899766460037918352705075231846303630001032506888420674431280098023595196330887814806070423435711663717781076149681867426204952803573107178120714328871763977694788131911991402198706270271658454193913303734808673203368449180707772785787556261484379416360255917205586902945711952198907318163990265671466595364026153041847052665557649848649031021098286797158905118400550843706921421582028486259658295197812131682071651486252302888533451253916006050444989613852876489418486803219019733909232698423507571507316700575007304612541508218958055053209201465677429628168182232341404269901934137078475948492680262678300027874231734627729437746875899954523825658282071728146681147980463001678141444391697616506673999929518080574263290086015885055282030337635605230053771626110597525666471213702669224739021902326143932807987836361996576880862715274112268480626822324954201354858559313781234890080762198264275471058183404053771755516771195617238615118478573824001026333647826072776758682474203503551109789807468386824107263129419326661649962876362536654280122757389367927483218979863852294326259119040948238812839715238519524551008654922643517167505634952662182437206042364843103900541494790017291559374290884067733719100689134700585564200152129376723801655954745552701747686003983461983551547322277355108050916209306480159594259103214666076411647154061281429435193104058291177492994377055161067018484720401554315597539814351433621390926941513209588911175324767600995172455489555471440083600949257670353262214498151589548553828690438397620200624668661924569660057670116933568688281529742167336626511409143500731104775377736003930631823956987461310063090314252307496513770319166832976162232816456939401837665766131931662637158960358658127728681656454821146920968645583926342665218430865509940)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [33797624074213398028344,108727017529,3575291738435648902801964277819,104432115772,3218772259791005426656183918802,3268295905991518710798022418670,3327874188676524754552574451951,141774312392343552522980073931275658466577875083508,1246916228849675240229597782857393589723418,194086679101496768810351018785808458021,14585934286039845635429665623204217689391768016,533192895851347168204462529133829767953489115453195455295087845845,23692221570006929876630333915537883,276876038923869125825765855,87251132897,109265068514,1775065034554795544708773879182017746248167,40421479933698772508739115915109534514489490677755641885905813972940104179,9171429170694700250673819537878909843580964272050479505919]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7767095004815089617904806165251038453076645067413811287788398555354795868959189103542723181447396694625932779332167839749487300316639316419499181476064645544995886929918396412535588023498556830393547882777415619889350106851217073840011690240927729605996028870101875668318137495652345443628901080554974611202915822643608677137058218518109914814537719905727032574342863472323004109273565030827988488957409996560464270770020736237655729879050853690284068966673252885665206781977165367267606711607488577205873475183043281453974016809129123308470048480761408791814646903940620798845010106752317607349447411355247020049561137454388304368506569465979232391182841636472002522703824305553309446703685733086915275084923616487639772622954155561496229923287585596048339678397871781076881601430557681309690948105846803199681376755822368048512577271034208157925692374683694946311674826025737612482044832544175126212582684695708523786839065781203786756291334531252056078367939862977078547755772564251909936202057002718045716149652052602740412761471507888431525640989674740407288938511218145794026411212950639676428888753451883841026430886486222720883541746551897895566939969076324434859193562113353977414939292071394048419932824416040024431087432290317226889876922186231201194203770720358621835442166971906237796864722229492700428251144715301663042824698057657083238096726858255138942918639684732805447948980410760921573323523598281020790440970118195229798582989710912458165205724574738003665670111984842987504576647849274587144769364186952790326778933995019283853384413477959760919692007422560999682115465089445363673462626418123758655144745783811285859894754000893150999373023415343569128301752621093532896124193323601433622189303241108457205993403623303679064193593520883718193345432005022997983057137476670128326443688440862470550624961457371726057456604370227030714632357256024748631961749938517206039740700278060961273357693813746803210913285089194850810225968102017426326980226553867397988503134032724657570668241495666995652446992016876552530210922549807509015158365238684007799668382948357449146286511430242998627888718758611024821845698904202929258502879367151853356248856671251177644475372894031770348080057138017163033280362854032433566557568671221387181872510310855807804699701763620029207799828377267892264972215445572690655814308378874316173049984260784148201152145352550562006371914824458729820910061132313294438084282884467926074598408426903975095740951225024871184170329902154145178136886171768627935857164176335823811525904605534347782449858406612836778771978583147109712504846262969624082108470603354576735450630390938495607377745742601788865696759445477413042610406114993727590999101550198941655444563194616984040889691834098778739707171389564912553442580733737298743734496093291466494735843192)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1246926200818100865305872892189264480576081,4287675363072975449,17306331175687416430172601209922028371259302493,1246916228849675246276146783466086015181455,3188933410080268947,118390286195051099673714793982805239619575246627569,1246933512870488622713966613567237467415289,141045122740178868146223547229537807335900557353816,246646842811403803204690783,18661966139872606074480217139225444,26123274044024123728786,609855792564373712666781675319540739908510,1161406032866339162568155663858341831815746864233522086,3260969009052132263,2258202126407666979458011931563,435231005953420813896262573,7538561221256294361760101770124171024791708600,3211617680006087880330214391541855466402554811,288958951854499596549301180,2367151733444378655951876858813,199496669756871295999648707,74544434286419125161227094193502921900789516641279]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14135368181372834307373467740555164319253282222502927205030911228170228174438455631266190707195973935974975424565059919873142895592971725416583187534975251376757158123141561134524350023111656129844427421622278406344681263164897848958860732492996016733511635313254943437502899823414340604390926820602910695353676872671913952396336053093830654522087763299957563789136513653510729783404629766907849784098298085320279723714289249483100307201693994772983861131824063684678025797578918844343931029699253402084183749999910526875320231895913827655819028822080622046785868131659102404922524814808662949975645119136110052706194540144988675958622659040656648825216213448400633546953555342008819262768382581725487478181115771656447676151383972925919912093592116936937671752176349552715514822994765223258465711612440467553234263543513027991563644227515928964878592828459900272835338137150659597438048363802176805224944646007640720840625201064701921018693315307025508062740955827257686037589022964803773388962687137206183455663924201253814816542726602701481234663036770866190141303157029132594013017144148652246204672906234133652431357916571348998634212275271948163762221516724945503736487218538243239713352027715491933414591225784636084429575321091877070773999691155056819275139817505210742736297693990960163607679641042613591595862547256993374336140001888859354309910570425123104699921132490144415846331210242678485437771655410546857150030529495196003710641301345367618002342173765172865207735901309281026495963543333479259105611938214002808948046807347367426112833192279851884244261138710080515982345209270134751379842418068990684488081538049625012908475707905094473142271302475812872164069302514241490328988683405392053402559025928897866974239520258901050431568560130858902729258815155379711610993377128415786111886589198234987388495616895065816878890689067954928555557521763266896292388580697920141569193037474536310441721603835454374695409863376310490001541021407991805476775433315678490646501232041651268997218807347795129836131496650060907842821611742119119711282622451502517870309437816063624096224297976065373135252621994123444348554271673627072579828989584359851802947305922435420734494011168418090319161024716789130409820544170826179131495373878361557970941373370954984561475371237988740030464559731210046840172062982752315529765202043166858312302929516002642467424264743601549885314790247170606273524881970758859365348357172262838855989339625782567348904235345212008942871974761372321851073214910809392949687391877243351857167711252650585563394699146132414647967806057266836514701249932978425932680110267261043653568197634590066951481079776084494446893647166588654841751070669410804017797712077312563223857388628144841457184519142199137419660)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [108189164569,1812524368713946410902792348900,1600809892070252005005670909997490943206638,66871238458210399699379234263851522470129157973254,96915924231,3575294156582436041637713093896,3639086640470861113,246649647148736427540620603,2123397862961788537452683567378843648206143,37887217126206441812831572287729870152,1663993327320821089229205775692,682506291601806265439180073408565063161318785734059398,301058098658525053990741385,1285060425142518177196685589749985197696395,4866668632933335279268282183278807419795071823483264344942437145421226,213517286617911193555202930438140788660050126983213756882057060665919059174839,300475773928627212501162097996143781999513963086375065270313876702616753462882738387770196439086804896063883653064191]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 58260759964800852382542337028969771485562811127773782296687703407048863679016633136176821521873149026038451670824072335603961756512668813820268956594696657795830705399667020742287788150282318767582874538116089465426645553074548938501166549662404906531194634159273532692533143006835018898042723036483018637473412691783895518664298292436774574263625690980709551049803564844488494152967722484903677655852005010993171702480249117763570053717031385893065867937036795759779798886824222465600969853345332387770609286372175566380251671340549837944532741049492674724413954338173509698546467882506885226456352932810718588538807330471681255816881506600016226280272002390121434489670807496537757354151620841991047070236872470824013948751320190989704282691234550677569275607949370263661084769311711819689438985667761636049971752654140988399481873060718193370675403559281825006906124077493131888648887174976857513133677074183217757399479549472106584761897208382774278195572620086161663839983635574683990167380682059540996313413640482588486998777728811217899586816993520547246598650333128764974922217161405254463371264439098322666784212677936361653039475553829124886473877987400218057025203850756008117672546927731057723333207414077271839470870107112749000705839564498157500089533951675509911280055482420390975061882236689410852068417874879885527813566298970201947473188917445196204330376380866585584622545384763646463328053360496472257687894833363593047299408467741828562916400287255483587791004516682387330064874843663000750875012940383580058214194651175656050697413988135369247065204183170497552461160745946909915784838636588602450307015781003365410415013881006510330899574762837965049245961815682830892130712476197481045757219786511452083042875641569615620757566333130845378069816173565165158503242916738489456135858059857067950816615437599892803570924618449170368081485871168568003231106899134309938126181660827743805073822482687309410952305814140283312047139009407183779014067875915508756471003394822666786084010566743284535214884059295706935242083698677160324837244282160704325082780656080202288851706921984796544243386025515526588614156567867664909440942148382855846043251971074442599886626308185671298766799419659034816607975962417927495351442498771725509918169091361225430022368128515279003500626648867780542649826118127817452715728363739967911472612934111664203972794458390274546410673868735824459066376334314016165914159085036031912777926766191497508460864794948906543188223403827386224484710155401658413616768702117621180043254401814853348386807913664395024981408618812694809335988063096116989362574244201872607468193761314997538202625912424030972278119455975776332203008908249219309523984857210088450848490228253003466224616092033652280211018882911816)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [282919045699420644520044084,2258264998077729777039077156467,8162971187150049008616167193208474992411584211,2278051486080783541588917069535,144237789940114709302991096899973588708,1921499362602285973672388863725,15740843550275412486029811476145903,83679131621265732140359112508858897213692101961632,436437274829326711536166817,74445287366438788073227895163492444068,69791042022270743177541075179040614310,613663718610775885571297362658465336435383522541348809,15077100502267663329229935182757747435317307339,2101641061723246415052814095713921592010701,508027794302926,1980944667726472660983952549840,31316892232347226367187710040516563,3206688293241661404,11481879691238051098864190910807869653671805515784523702942784657983891314636475284927980395210727,20203478807906543797612513539500009,25180320911855396589264892662963730185044424436513254860940734428124194808,286930432348138811517473307616255764887206642466377844133685255799766378066532031865138865451839023036910547843065855]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 487805933006287769081131156815680193116887389385597064804054403051203702151748272243172562360052170450279446722743735810813529014121097582440014172383362603879242959450175578347430354858406494201376607634969734998081975301519557045047822016417725696375946185400485677889048482303846239527490654742331782709799833468377090203014184508144013710779682033347585912677717183079047910955222545258049179374357567247525012852342532396276800267102211980487533223003912629644156307859763845162878826162862184741154729516015331095438466385047839202566439252946401157257836376382316041221570932506045858890434015785041344028726168470242906580788112360409641098167075591678325610140761892524487701009633214470840040372265479673787839755977075220874961925572925089810110272480365521965033020891780544860923510087231051299554640392966127154388260187508290003843032693397673736863972430512236178261590798217280875802306239275302125125443194345661685948716075309659821701101073183923251973404101276263228108821527523733537213388667843429720858360760815351122375707527868750859217346615170919488151356546072945264207641895475741134674712064652123338301630332542374923429676836100152372249808559098213623151853795237410291040636483582925098235627163957372250536688001450718765607352218916175085674399848173790272435446449543700373675176231571225799697540173408881542464813356204962807509174895271246771088016439992304766222830993782671422980142888473135610238948113871355254331673645054880490663451311155202865695680339689137890916071992364153743023870278747549820311233494300136252576355959654093585949469391774015608313763612040329538454871466338594715846500681208738337746721419371949115663293888106829462419152257663675895785529073917306481736121619180937017910248938593852151401333369477660760422657170928904714858408138690889576550139155976389147215723767160849221328252354713994377682843770831947463905042357274897879110789245427171059557366037552537495041925588316266281835493532961428383377377237695482718588769832035243483600048836388998226210292531453013527679944532833887267947422926955016817629938526706867072875661780709521442755088864785623810608134532928550622540852023528065702371920914410751634659361611090561531545908633023058868224509662005199251496060199443351980503891171756356928602044526385028303065657555600261088683457740713509006807809266360397613573695406435190105519096593456511171947303872949534533516788351822655176353795957399070604733965569714639370247477769781815673459182243994718640690191345517662808955110943391401021368849871647341825145000941927636722306247767646335793226876887918991884445302561875336733492653619794998538082581453656730281015709818861066791563240385732772511138588303874813876944347925900986621342076481688313394222898704722319516122518416)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [88862861422,3238579300419571511054569908335,601696213122514142981505431250731775688306624794110075,2446452440215818051571854420092,2020563584686955345891461146752,203123447143657589485971587,246649499088395080793565318,2367224269879125369826830526705,3188858627182405881,2446452440215818088959276296442,2446458484549317859571072051453,31398210059410978135092216036862261,238183772210709203681159553,238184510080472146426079619,9501228269157323367731984751861057299025144201,996445809514169091571757143941463417203187,121636451356710094186023588904151722495]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11412663117220207301303000670709474103269939073765458561749311340523764625032916220329309094700437570574674676346149630006168694379845600059523337472563640616792677380531576456008321790697985187323831097401214086349656686703233026574616531100013074430237894296708174188508825586019366459374583825746986651828686981898847546173233335108225791659948229095742757812480226622807388564646895309505051638410413441839656925171394113117579708235473560381096910563371837052882053707252986452393074225810705174724728194299072890075320248264074382615212462881529613790225469293500286539909256764324784265655040970033444451754889531522593169075277021788706757194590915688696962381692774869147437077812925063616423482602475722644760608707381857221762117723790547738088738143796712132975479722642643218793953542931145397973131834807387393924627869014568950649806101294970024896042299523327655336100432012827205305712104615786035134326075159473111020668740108829396353394992431739029237071978581251520665834144323796205176985556268863494278318835105841892993468404723458493646974320224859301461040291994772879955836821939580074499234768171147321736893218628641627363659887952084625366434270430431604073512877048137842014519130718878035185120595564374037139066488093410946740179232631078629214179840178497415811076088697418728536199129004513524067202285388830011847842591910138116044415616979469678634783208254400587763277704977188092666349446854856102664056579767702696607946861630132365076919431712381939766954996514643218796331230830926136530374788868859693320529741055184774736407582277042434347045382279451905454209230111524324147141907759928258990725429789342959067816327929871318517804443763447564750742389241344390964800758257325283238407715569429321032006910471996317818283126047394506703846909121427028510632246029686882395242172799366858859767295815238406598251122015033026896239917341022442202778271400909278323422387523555622542951687583906459844912006558326324983980536012287915671216592056338089337837452774111478447367961030796312856471669742611640401688732232367026790202500687089278406524535870252509908646043983760992686398387601226765921289530539187961560235606499469336194693682974437302483662630547469348890884666164396053775588268287876305211646063432378349708739635471874890598069576987127585625249277681722087511308537996517754172533281296235141180463421435865609161217684333789525225272874825796615136751302107140023495420699189968163024436096356477369821520344658012734382512297881101282002525136763622661740703096316501990544486936648441801289046199973934704052567695201104318056326404817049551676979860119662962970370321096133938820550455530628022137455574912041416926153215066433135861217193379271061616977862705837512715065180177089)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2961280731619646329477166082562,598703058260061977733716637765456635330698909040421402,1951173652671187286876158667297,67797605765930421348157676789390551707,88861813404,310099592948381,121636451356710094185429006001199295225,1782847661236416152317984910074,914788676737612063520936746266162009254657,2961290399483995986008954448686,8921294543832902804915019801435758199870499639,130279191786550260194742167677643697137,13631403611136665183828776005708792,40981677542562051873270485593533641910176701884908542378552317,604690830602011145551411022574884760761035965226724351]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 58404536784402715191815863353110003611765328032399722762097033196422843572282397697261503279191936142563710651088294600509920147355009315693231132183515750129254601533562760379775100856709564278198314996488734200615805874300632025994823012154834805419245050308308951941874243390252127167234195118387933961705760963324408879764215445079994864881980552760058603407853443867845547037145832143470443710231261416935724602162148530947830748880384880029564284319508593954517289763392984603992802087631134234193672568406270419665297215394573180551842279466782568502158911277305369891126530186646927754063783979067324447432034984513144250221788746921549124052671066185139872747526889322860186608931916876381176813761387745655485941415746778826289681428508996836795054707987262745813192188543174043306608262627925605753703639947182744430143730880359105705927427101015489312938150787795702634663591853982659193823883896060860863642769669493310801261640151780333628847590198834775755667317979951507170977124291971471368193613648780077177211503314550813502317145266895024798695771767869224600410802554291380871137885598176149503107243412285742618647215875260785752345011486671170101252723766992098433902959145471864401544331436055333853872804963081441067959041924413493288157031546641378916112532421971772378768189100916507638210797202216068355059458850690737389739325888707751259524579749435111030697980736887549286254732394762398772883196691313463155635999129366487636829386887584524909798567187384730915303634333365148965263087270644208585614192125184609381640880247282809353398264574143859909671285960674949433212941202406345857948785136727818302571639861983313056773362576527164235113283466123873356206290233473664843789496265556613282203330586210101619133946202918794255536813374283937881032822411530942114038915887904645323141068542659043640951286914776391591383294196236408773647686386867734999378691254849284869521184039205309335132907721315479108126015117734968961633078242912366494901540505609128707778063265480807964018889583770569580842585489057005697091628151707578105992532317075317740512010856640119150073690008632080017979981823541645257838836646036159128732295090467604119592969280102883200597584234206091710741708930160092998480260305855460443047658028859964203836337171888721706380316242245619078641572643492570064791505674150226967883615616533372932677350263197768384424625893631572075679202238385573631520401034610617116986183621313305953359533900064621178740907465463344504831756534004450911465679729395969905781382200740047766731084819365626119095358521491471765972367676670086568406952690481839204839750860802397725169072986412468159350006485418422500496955355683970090104316061906173722062185633555186396005958345995602593929478771000973385746219060827566)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [104970300487,98525621320,2961287990045044944043670711369,14848199628504650169075770169928860,2367140848684296909324392049885,16308869845704656967273290798378400,16102439382782965874954212630538979081822875044,60293232101468959372409607319872450990143743110570,2258255326671172860003532025259,996458438884019890995813930314510060662265,1072691658284278493681986443830148202671613,3565412399737351633506026139135]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3822949658032868380505654957671888926925182282899845141527964945014098861886329249333629257833114592503179241067930321390894615440491898515124015944463945071334296220234009128578915986878149438354164678484512333168007417140630310684513379045159836014738253695214154914792721249604253426806003743767778468779046689289544232268327196613656169185085728787079766158288832097292131191031481771782333386917958171095578909746188788759721266751671515029096942443356418610538891158640343284349084172881184373043104801001746197646196073192432955854954468124680453017442427041736496660508687732095761521972595399997359825591531466449427576634337005071246276412021908974574788450814725133071295728355743510253015970123412904312852159028514305193150030056447436817791230328969548557631804881781886527031560808884267725936691776662314524879107020092351792438050067313820233965844441035911481267051095707223993447063221608713051596632079661940497813847043718838004312474673073622809574577322408891720009797024666878738756869674412342870613056040293525832730840533351283861841605730663428302496823589574042090799016862135106698895601175914398051961415302749633673128432682870296835902114208442106508997856953412151508300515861806220289147274545124037976004076759636900625661450607510803244137325362752311987514558992819267067927569502539547766697687049237868299022282978074734416553124208374198988762683817355556889001338097220086830809171467241334038467049106063776549354464444033107475702700536860636586125305478368379040938744403507939845682387535525992778481045976825637914562362757622302885019140260202502455249055266755479195930005522684487541331200664288933061151146192354752466206419005655098351899634668694007389905405322117362796771357999897810156038574876156591141739195416731685318846996530959570038971764487679736878971934119187951950868148399864299392097790733586615459611916215357247274033699076513207715857118797930809166265613035287032958943526873673075761091158494691276656355795071337524316876937567562722462076319706025855507300540881669213566770975446890378208270871071412612468445559646354103462354398329696881438604008891762134679650650397444286025797580671438926416646367606453226884918332160919712125145648926776365871585431478793042624869296564385999213259031405393272960852433249682807551306361257661152884432405543816502262268028299087573705901851725286476336088003805844939780664643305634009094958231740709198359876160375809288629241183122962608651081330055636185805309982394263918178797273682425353992762440224172841038571484953994681543068726512257378742457081822146412861949008998825586667169181963804371678493578095638459085766943009832726652515619764524810075999452816186459738177517955061688)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3565394265407101325135066705408,26449272389840482984091314104249857,1812524368713946419700764421955,96915861319,38972220247751552393432191375351039548442586615502671697817419,1061802622786375666849258562147520565489507,16633497367103417061886044936482660,4929053468244862108838459722843788463754501368534293557202,1181593978750861629602814212141656250232805,330785388315369954544955933779956070462347639559525671251399028735]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4104879349739027449353385085263789419849708688362328926237974650280659253168887803690727378316815996754714074178757383411197974330175108030449628477712851986059848043783667935992440397834367752300484678737059529251909958730169160626341191788237153078637062924033514491793366365877915322384444672113173114399186851112679399380201592920511660618892797479013698159293614327663943490688344251123278350932200423848193685653945304589013559819475992080118669793611782880801865438987235181429279960875178055268571866168558898516000477241841282014246614700882596179386249576182796531717178969707400350903053160065731911897392957853101565572185197892968321185972562364217525036290138114923319992554974278473882496542053672585814205308967248149979172792221973034731393692358316429328371727751279623337688075335044009585764202936464079950798187575274933208196955653941346270743727247971169640772159892771484636503242976412555675714042312037422941149964391574934082410783281716089630004380200336040141423156791195813158839917251042069128917015274185661096895166765967793929159836514492278762277369762420436403997893953117679833844430154881876025912294441619817804047457748567802379259529685722707174228122165777316542256942386911521483615759730748026310915401212734744715085776136602335566718395314625285049601626181679001348050863492380560938287931003816717467991484415737058733535431947440937831366093052124045722706314859747168896576932713799955525254001540716286684735800322554332613403740645837909757024884442181053039036164214945255237676703194564854942682320399135067854643339942366141382992959908007726323582786293768279214348338641631490017216939311858634960611219141251112346943926741443289377179255191518831084992986041991310987701318789758700054569748246312844508858310277483459874510993238326398885377735209942661597532357528330653736446076524941920767409488362863451103578743326640057878418740525401224001363383661786349716037474167483268926879107591678099773369557484823853878439133439247990514279937436370467937207868769853555167513699124127149008997497578917518129196011611127858344579291074619745844342224366203008936215318993614609070098530083860215674713661112013747484910304747767293811441527340089249138499307663562943863092868688478211527919634251654860174883530633595877404411641592370113323955694812389555431452038304353107501687643683896070510171204082125055738453639907244773098983621191403951641347993535081152641612315017995115404866971418702753057505370647419431075558491838421931497059795397049779163558850494636822431215623625387779040442187484956203497879045533146323773848393747890757987029791381162614494339489018231503025330184212361971469789767196178152885357332266095409360950440230046743662324)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [9143877273572724295020793961384865935975919620,13649678603600816433478774657770368630023860230,105504944135,80271880200,2396940883273500933516998815805,20041387907849553199985187104043070,109263892543,319264646800750871272672026722981377744273834465811205633308373212,238187018351092676570624315,996456443743902477760688320548004862374388,103894790645,234552418391893227044319734,3218767423054168791083404833273,214005255818370427542548987,9612692084663831327256901895043895042406609910060050100734,609855794268313996819993442015708583178751]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17123169980156020826186977704658566424920957846759742918638169801111376899987556629663767732405135921824257413654245682066046073686132333106011257556486090032625498683616759234318136796511036769941949784588251855400514194839950868806156025112127066878027319762902046811032166736533677530725969458156448483046388511490295056875138644122913450013350487076928579946156499983498809521646662628228134649334330068679443363803929373140438297412473675483035569295435891365564491405120101302318061845604131229982602779956108512898979472976470172299795835409070252144416135145593415695794975798615926008537704390528934357765098797662255373485158448866404015790974785115373547474096969207550956493027348863411041841378157061049002058986874761147879758041538555248084146209207657929082835142783946769193225021720092290234645353655980430418909992376108501262760205150182487483038032023413097180952820646170970754380212635393589646777499522147238416993046982921017432303185756030539298536476532557699183527416722211030626281103282932653152882132975271380801834074099939372629190592225497062239908293743311136360929908168418893983503244542120976729134526029395718571177216006703453215421478924966201547802698557410200430944545616948139887789627064438301773125357853720228122792358074867085365102207317838944050131783917518658186464638023478484792238053850946031764874730342652294397678011386088497125782060830562894220056631097229073644258223465192683100621146569596599997005893222526237390012024263956429728046480659916225651677085230773634069326787099545815709044153601993444920915915606023009918119206590149482680694730602158474086082580458248784178336424079496395882434783643797352171163195061618478085335077136083699709978725113020742136716878459897159177508948506297631286511657957561825491525092760460645744378127079143291561765000833216208532414483629225547828070468067395680599584425321531026395880543106204561981907353693061636673490711976255601641129280495885065755400380613088873295828334537315466918765693498361867799293450720789463449243731009178015553513711902374863999601135989555497815618700028598617442383769544560612581448430173446377498474189017937541435500462116966928735559023088002303167073954391682264197795540298186111949293216858160453710218484099818338249455536294476387329600097635274426736159487486714655638145561615171274489250722008533050250600337609352788979425615983510933628664970322514762066832673629740910642863613400689373053292041921241561782152946008009245596043392176543627341506429115942814250311970425207414229830582177006199471923943268343403020297948977788300864197710039605118839326601386362236557037999122011816426722565718203973951209820388804441399592399654826957096417653087704094658044938047803988235285066924471681663461207065072)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2149304513069284448745956094467,24352242315251202372100,647972071904853103229900819618457462059528,43978389052778664538633,70455412641155103647765980082675724810,16633527038966778841895925552886289,467872003083015801613333011,133603397472060951423561101649300927007,109263958560,8276025394115401534195717943570983,3297002195796111928,29208482375382028185535861929292346,482169597656776226783344306258657767475295775115799956080409391850,547808819360599190675815700035863132845611089773736739,480526303472997334093341941766714943892711521253987150792783049514,301157266742146838702295702304916584515079319887625279010396189540,601691096350305586738419601527238876143531096785040273,241814534634579192181437330,4757413960724723814424998508670306249525036619616148272113,2615415987596185509811644503964765885287907739229210939872298928714751]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 689071473278970370422628007164508762641801479657856919011537052984061910058074086926651230615064253603427377357091436490990385797108099224821841640877988526609782481138566137478428955055829380865816070494852553098490166432689496337160198760521566760210804014549873259720000798239585801652516938270889351932619485556581985255765642665955339543215975159728802063459923246736970980935401270597156256525136401646145542928131265119609455217742984895538223113146069732697200000242808570632825356337107775858133920067058977105648800963037564277348412777699714374879267138836930235382120504533145910222942407359723701209253653299817486299234894567115686030433899472065580854425445077636865773346551326538414758155827088380315156700626593153522682733390775565019755647088401502934056479374669795409419331848390898285873013551977577145701638787495868549479359117600430815825175754591658540810795486848554750425710858809027889322621078662251168957397040113271717335785254111138405231454865594534956795259912766511322597036252781146362894530139978321144731687345082822235453676613223460495899721148516145943116339523251573509867964200397874376086167299691351000952463248422955316237725212678815940120442994073537651568249870458997240746386233133340227652792461695524192244333208708421603574467179367289868027686000463769935868040716179367631468458864312022517083785976699722753351486400483598435609333682617737404682785409301636347793188369306641268334835346919840546255417828691827814677104482855011192987685489218209301080859296029238607676305076155785131943876949412808737628717321048559242777737748231009908227727381659061187984045898949398434006915232674343518929421536680259070258577142966287674184323573255754897989358557307315290480573560603287850636084990689548588601329153880987540603974864406948996414502376318995417937209286476035267891850529059483806235914283945532262190232642567415238534166817017094369911197459321385718054538959026204608460287671885664921005877399805144377579537416983460410824449948684247817335742236479433334819275917052371904266299134757954855029807317638917077942809694472049815402999532376428893873622806379999240065277824742264082217177160447958313993958905280392502947716466345691479385097204506988208725447773422205072959428129883129988905949210068390517776663010822027394226157913994995702502114612031111023048320618428903002679085704087002639428425456475914406898747198050190898467869455630708635546345650266897538002306209568475374769243358618841879957809232500451624763319913332191258195820529428209960909526929099702642974558022007222263702902782025790387548156182889321479510084864380954605240022299425659012661461190748895255511647337460627450384172512564733685136630797115384615437959694505758550002311909975961015510447743114701584196996194962902770)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [107117065252,101698031350579073190467469011219395631,301159878139077384490281111084856333014313021147328852764534191243,78342717250602199238553102231431896528460228192683796350907539,2134320797911581731689874573277234311935145,8162884071540803919571248725160359986303874245,65085748206454580986608998717723784259512606436385275683288262,22088203725717400207206348915302640538261350923500568125543379153877218618,2307782599648928689904576247099,482171808030279627288893712833227127114977354652362852780023690565,32358528051491516503861728179793703419957030605040680234069909818158101861,58657996029413869781096039374956535373423692663117758343951723,2307772928242533911253317989741,547801877004798080689336395706647544683575698717685221,2050270517229536733591368152557,154873561176191659706153491813734954490,3822896671549563671338027660795,1011765074613927276401789366515015818366807921203197439]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 193199766235199604746240633222468587160492948552404739975325015369329073393862934799764542111069795760747072497657534455283869211518280052614469611173094660027875148128114048398530891530765786178394479705530882516620951466240948107104136904031284060443714428840749597940148247850852005637549895271018791931817810660657340266374922597057527816618039942957211669411621857933865052378352360868747797583374197144277438483167987529004417223119324792277217528325852564058425864485140696241951280388462924055923016408277950526490026105496385636857766083696591877577964358484848678129977524675048048073398015175812816908366496345950749229710798752505927505072274557006193483301007303835267301940006030042618956799623720295633551312681271250267291001776375656468691317536120221384292618693440841110323924859869690208079257410138210825611537357151930986786953377290726270073403462462556113005466591455940438590190642810607166541424695774377593923827124010085616019635950606690773803656814624656668488340306341311013175270209493697977424661490653139240663061102299866498498772119729416549964719059818154029131289341175720354279623391981252583718696754656357594189493763761086656834593743152844513718356299471540026266446246287545357457177103924836405000439273630251679422746489010967711088909058952845098123536230414602978902885478590353756550791091327911262934761120730487819004431365856942927694032138704337258294509031622087442198968714250099900225769935393204621841605587213959352304939615274271986356010997130715746713497160992071836848639879260769658654528477994752344788624300050760955083004021480962409605637158711851885437796253177530642534639872588407641953253856132918125055295432770524094990314590378706386746672647521279780418695373349000443581240743008307078000328853237015372079643077330756018336910389955498813222538318068704019145704561688173597896511025626459068974668094073071203379705740533148651036490951744519036036102964864468356649037030558569266718058144340244814754036829358269106664352228447196358486129703569939191048617312529857750360427271387125833571281464385042688017381474293070033280406635119813362034917277058752324189888081514118669558207405852618742902687752050737465602616397872369052016084211490120862271748777254431562326408168993861759486642491490739241072134924364223830431501557691751419088212932989256738883942727639216747885632237909122502499527741645147966695709767247067806026875702855112524425366535084302099524556930616568434376300331884020135782646431904879032591736387843794130776995726917419355227218962686085668300448739607546134388317435301591288577797085524237489698600674784411229466355270406447720303104739294000717895938832920015338286658552657103657891571290452291693668967046283894095353520684801494148862477411814463701879080825188359084737)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1155436531570104356872884400310360255702052121914455557,3206688293778601678,525629641799375,210378478251426954016536275,136261853503215852272865463124572157653,80271816414,3407083014133257589453761558326,8162884071540803919573670561296309165916436325,66870346314062265709127629664913262950400114833318,115889489355925244716085050543127146062660376439259303937943365800306391411213770326292417,8018702169256571915808567009353316577992229150510893512653,1704666736271365436779016779273473544448732664727263115960990154194905709964441599]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1147824552793659978655590110373057001360303635545114981247248106676092822447389163980354210563076254626712878681684341652962636819042216722183258553411574521213255816772974965974386920198137140333553444028411640726681244899536422559263586390957715435899645264633590819801938923424211139988614353573276056243817600934975721716676808218372634058092258737088869704871819783368431606599399120488320014382994298707041157750707928003320937283268915646114690827424034129089449983665048831907570006705524939814722725248131855250542413146254048988009508931238677802596667829779834502676479870992276960911339606200451260313345349274043895387815797759516508939936023617295540443181312969612013459303323700461300390152764139927654541097868372398200145814580720895364721509394123517142963246100293241171963642821468495156587629966450899653812161609464196034926043237638823225829545571720504580403275087112073117318217872252907935354565423778657141095352219442845528553784489200045502385910331632215575193401441425723278434474064681217285468036030650385750277239505584580650939735960127182663775635230300383087142818526437467178676261050698174441479832688034243283074870316685808621695001724517603174068543615355344244471234378694242404167496044946011010237502439884291913938867107447006387603735042760249042995616343832172903199040702157959836564649138896957400197756304439177027601579943901140135921815996660318836530463858834406800091955086336940326030294436601699661152263125893515820110938324611774010671092649318387842994348960787762236789969611934898495358845298525824316859552471525359481527992977289272686085571234184402553529071907356330879063679480781156363839942291934796774692466456964022696770513371285755644299564338774372101264380955847704169205583587215174946144486670273053945470028189597471798235437173547998522094942622119263460166779195289532543449956103213462188050701187355606512101848342579329831057711943467260094866678027356790723605604515452454462665864841606681683713493691497450867057564365809446635691249848053234228641553122479773165898689995423394894022353670745543017284303871309775207160255707921822409749190414018619892477466695748360724950648887707016483077753703576839685576077344183202470970211094216458329909115380348004361357534037268790514878171576763507366396659119636605187913474732739092766355458111094742382723182989949869875722042323657288157718691247038136878773816039375680895974139651353078799610482562805954997863709531784904462062205598910318545847532310649755739668699231861091373700534371273878834114585117319054330511357047812084459186002360917742445415403195685730519513365788061739839871509158387273489596103795927033745341884271943144684485065822195720633392180648622823688772513078427276542764808566958806250437365337448441331748)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2307798319817230951899246901382,2307798319817230951899245885575,996445809514258290963286189069438647023797,8742888575596976169744678124102512775487043940,320910151039298037941740250590660592421205771130272999979979323757,2149287585599232846682451491183,2925455370652586564561901603367954195770910622186647554085694235425178,2750215717316107405896566005302328591938153627366026315998066578241998,2377058880978968461013694560720,5689246097456856374016397401526663311541290015940728601068,2750215721936176891765360013797007898726550280607918213929245180377582,9746292434390727275388655527125989273879785355805779964021948770435358589750115179157534057576959]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 61969818729783792026094404295356517700350929116442523743123930186097776530288520605476941995123055852530464616913037624048769804811693488849830966692835567162492245912335706368899072258283679271883337051972130077655108786870503732891612256015805609442264515084435878370551497112219149284229683960768731906539019068852001360503012109235587403066931028940995068636499489690281028408115286328689257030317982421791052416673487670188407273694099795288559045058526674744643437886739749020294579801652155650771474864527827684240633367332479216866505641963155262688739399454900123223859692475596710644352412361672837887351024531119291770149029451826838541371630972619415790176705068334091907319239037546344160597880179305097907831596485275395757497685764278066836859672374946892067814681818625529012493911285549519222739707114810612766461064424542060627985083485535209964662505841015862103380125189202493667925924122537067983952148747491803733272514538687215816805889436490182485272433908538858045010342762955753743140437939750795239839261947252232562013628710646777609172092205400155361449061763688487750349685206103119198140272536364368691799894932294891017501178411907335973106724988229194153816275361790250019788931558566449392768461878726754148540965927216280558890331984735726258159563532211560853511668556180062570920983696119714949381538478220638700652939051088761780317718306713812246213553456992965819783618241991297130892358291023028215981450210996008421444854577768187588068117642995765693757116552130701971695602014294173983052875128698669818681806618122800858895617472697779113917257657440964576644105063476702250325607906688853041657577206958746138191478953097044905885920252881372050808548682883314945487696550945084218956276341403155334394380513673163338922702015095669616023271317943591001469692404751959345069512021385342687494022128544853624525048659843562812625669759294725358482169141300351520484345196752886548694349644229722855999322616266173509002858413302464795270914622677956041435675781673631335649440479805858412787084329439182806196983795386465244012464586183921766652779268320014747509265258452649904051563928808719454892652893030473173293439720578020612345389470826527382133611615816677869099298971393807461033339169460012801183342402565004348952630152952652310489864115001659888901761625502645672650829557386762916516540806579699565830698895457334977027335836507708468133754066763687923434897424385410022410910687716498153447220772945350375910294755399920917819080766566853441393200848475383409072672266103891421544301673516563409644578157940366021057065567270469533653073098784621830659062401278144953726702141475117874086346948568944065184655255881527203994602642686398063318786618681321439145379837378776)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [117650633351044933053767892767346244131,482174821456053169120203600054434853096588016924094549972108917310,262366272757401950559025882,1067247139115419742403926373157355173460788,29074608868498182749028,73448620159949412443654734092718796428862632246190,7160456783560422191773772223724262326643689681113896729523,4487592976423305877007043753955710336514359969870839823335,193977554456755821745330841463064973778734737616007142121061265126708109310391426031434751]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 8346201863571698971578679744799827888371957516783604089559862163289075610459690755984985549911720423727273526982194893588456530793806205941610802052946789161653135786054957931097321209575511251748589899111414229690513227715399903553235942089987178313233747469233699711863181168164927159091502786354676546667320531731665256224893402460200873219596463586651471728022960100198434957935593015786159964278635199437221850296791008707761314125025365514293465462472788074378883606481683512651003389921152037141563262015498941485687032744846339965876177543518031747950503574787260186804181786471011199581918542940211340120430877388615317852219917055916835495399505131720872558198161838128822909835166033838283959360161778772001307496123099234574249253612916089915447065442290807165707586537966288240395862835161131973622278464909333468497011018238841833881328985282151470451931770810587589004228624897518964107448477530960724858711566279100637572950198362792978827667881207238678529811378566269420253047514184326965199177418522583616354022793730083838888309335936541106274849004089214758995130186652580977265239905805662997534037570183455012945679911996473843246630225803312482335872151322107497110268968614216293297093749722207851625509277369727806352681093226311728350364654597268138882264786081678150439669578726017724245477476606616177231127792190950504303820813301167775324036617173900202283907765150648883920401352979374881279684579242050429386314618689582791624577071352896795324983236028068447391814714658039866692115054292541184266323776193983020516398538273222199028154415963582239350338452978587794725016114051634235335063654367351801053803268842380907420156553959207115955770971053671303970228770029029072962305016928673891744047102797060631668486440241335654525597356643965357463465230964648099165301164265936244732632700293495460574847354711465914133189318031609412953491971116086182799981795431718451272813319093962190448997194139617658859924508810679919130142539144654095451251104626117312134193252769699281370998406268851244915908067194014103000138810774037276100534577074473199908581946501849188643296669789765651649725595088433011428993020526218410389200280394585777852738293371328557431964546664773330879931682210389383367575985240816299895408363809089588512764923308505518124473738926116856820900721559584916134340533548313341219071834649544626050375864013924296637257996084790528137555008789802005368610616272967234577414170393727343902361971667687591090045767767442493090956725483502997713544443249124442110282154320421758126568435870220703741543110417969353184693656132190604193803374672485295008264855682738769134010435440452376552097443654752965092002349768668410882098408050440049868203135674943710461393167371176)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3188849830553435224,288967659726572479690587232,121636451356720982783604251330062335140,4995938666646028311466987848407895711676513445,4487592976422904289347626553347695533112278820860635561129,288959394504290975447465131,290177471025944645061786796,543223976639740,72517836661147660907596440490318257772931264595938350960164107,239273453551752457107313677977481657614,5689225143541926634152049916274720335851017657887689817467,877067967123490878121095022089250507437178573547912593,2467126408904290753960984658793536080629001038750072066631047364132258,239269558863598366089446624063407799715,14541033327220176081044045016264631905234959787,151547732363030680348168959081547283889,158861244975334781503872687420829056439,23690844828339848145218240549895608,2709798841208793239812599654163430038327892730019721768706434006138367]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 167067272275200156269172684406919741300647001716859635895934881777689405380041991445409690098742115621214722748898098927874208927098641406571609437341543109616744895351251339663967448332613962720556888881309277706028097218579172909484874176182153151204163557086771840039053743791582606410445886007547816872174842905065322526167840618626542043279417513113274613133944572838615312883243471675974243379990657308762541576685748868517233109398860168870048723463865096243589964461873829737394287082972778449055121983093738962101033421384056089501094759165088367566577682323540933876753426970472150097095726079401841990714352341913038934418260393076281539909466554687968496500267457090004086977292460017863999335686554100188261801145141970858988021760879042341810693344136439489168094516392628507267776668120068843628226351288677310244547383207676398998028412792621403376247651508561684692942842383909533071177610425165661033010444455358978091096273158748158250966664729179927608056770414167812427248380973132712481411323920311737295317670988313498982424245039495992784234596407265880766583115440450437527891844906351228359730587710917716369277239740824520563605846460427250940819237509375567672366069748051836558451364159182872586193050603539590592566239019414849691785558852404987259903548921972519489000642173652882959554463399033257831547069853139587725862208350666383877177343674758939356101883268459163908966723399777807819907828531659347250511875733185172521815328996666719548784173859870464196411080781449211491856091601968656953056579484355178308639618097186384405500092124948253579400765037345793167089922612560478820032003593177186527841717427459472920484629990647537960878904232853286492269481001964513143179394487346232810005342583750945421424328257674671197535644020060412670242772637673911914437106020512599241298202990117217455401866270534645463551488637756218887281183471429431851100743035272684832027583050478239439793214201817204382782538040881723834778223271220718753889938658940760123494906307804814387769330291436433121166765012567752082304281902061855848705288011763910942839294813266079598246900497745974547061072435315072749870179386332568829995917684965488274065710691761039111151814411067620173823109465209813648790470345836554622057218742327956721302676533887340233768760184551035134697193517837466372317543167998709446376706988432427857211047900590950181737237603970989148183422600338833252742523085585105149382818282276890074281430505305993060187934288940253388831040946458093776166544341610965892689779286354570307377806885741588873005802409450897829161721974869172403047284193568689562705552554752296829023254414010753724733737770158237083663507025795262578922238304697953346446885206943525836809503836816644349807011477068140)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [77538880483426269091005832131162835272213611984803535738191366,17217416776943566368467940445159462039855545884,13024179701569101190129015382299282037492825676,4866571530687432602826738854295155764686774421857250072390172108078679,3822980089791507591885874216537,282918602437082549750677082,141045078236721695690489368126746421116887559650987,218839925736836665145343661,802232505018302755579182802228505650566418620255387310,84776060861207988080535290911542032169289560637325,4487592976422904322016729323563007418703397731943701725075,282919045699440449958821783,3822980089792066040440034508696,40177938759322691250764532369112731759091859955097645831700405,119125497391461894631145164083242851954028365201341,36454675853984705757118,29517204706843921956801,3218779513788681003197914431428,12143036886258152666303846833924482204331775578869497232228366638861748630697692774394,118392338282877122732188527337254368885029514395647]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1280214776830799005063520111557261677743540738629310091159381334503293859130630332872276450205441672148675427250683213893713945187655072045109835850691133444327359996400881222715321962670544578777350714336436109824186166459549647956930261944048542791171096390430305400123499593852370390961826712963086622106387553513314706615033822329435024954602860643614048468081181511907928772500298403046371117711996842844997719721857940544283272019351401548233198181138814116310062531417427021175405827983179914414885795779831617469656000404671274895331470760876403111073295116067366621621650623885464285970339286801107009634707398281213050893631145895932921174049749403593148204340574774906928848839618896876738098667005709138568770721738691636359934706505099158112707635211064361547058288674386335071461732842530477523524417819476996858224823109904899510603782892741400506124867511903440725380552703612561214427059611411515347913778901840660690662911765871178701758949640481035246583530808308209275034377379643960497658588442351012347777305587322232670208628923930235836736546896710938333192137766029773435069303989852356500482495016925092350720227157761631343680011164674622711337994902135320339526139503945227423892655564443673835394784101044725107474449297447171148004163745648922822293970086115518998025910044991477336058566808307726145766658947804236759452607441683626881454049108063324860256735759816191107935470319215388365283172860475814954891047156184648909792410203505674219614437612965932192498038537178477578859591976875691592681623181069005889799588920829156232371931330036732874163900083996988988922910200626418462860996725980138160111338084082745075919070598013623633186832841874418397655001019861543121359252760834128548647335341962054992117105498917851959293761056729526274354560826977260410700597364729004006550882948651592805343264609313333169438620530133120648612591606564208563242325365130396084955983576492001143566915959189185788517828647156117956306266292439512918233254060335801037713274546317718280956749471563549045880099732838294002895984663434170516357512440335819220856389129673151128110143072069321116800404466142641889670145523754311646032269102597247586536208349577850657175417048543554015573915377765015296111141658577257700493068886923647481551126638763347405768520998568056529564058792974151950129976995146839056076286796149956004368501887747669840040727724783702065982644253913035641571535950713508064828359656420367286841897024461276620345202783491180407681997214157799030289081469347638715948540451270181588598406696672671436863899848967360023066544560017391209095887324425477784990267614197124402579809760249531207150680221622629357235087600998073281963666307545101191373469707942204641279654798614906107442384370403953116508019073398001143192543137865082602493)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [598702692393851121079700659344421978717814508719980642,874068233496391295813675316866987309898723095847813219,36454369606993571496036,29518375677939464028261,84775257947268555046341948979060317325742683209866,594063907554618237649748395299701631431491018293121346727315947659,29960647259322869432460,84775257952713072917076964394474311044650974593165,393318378829778079267321351910994020065642370698353791283675807946,290177471025944637277061351,1600847780747612551633114220447398058246384,74445774203715785041210160931260317942,77539665216935855743318012474528310178304285542262254887846143,13114139568054844349733741322330134376143372549,216228623758903869163462463851190666310736246441002359152164474402515316130119,3407072133801007154179487842632,2675449518597864911782643144621486296291739143644603692963648362627521206939042164,2675477566301369020624110224150730696091470390501236338747639172058178122619994502,84776373071640767509259272411597849246350644363744,1771344885832940496187084601963636888451688383086406224459183577707807838654972415]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 661743457478520346113684420924732335352316525487078836121001763346281019949628729799185698010855217744572913423087118578865232179051794389545211656651660326460013053707473060357033621912223211859080981452500570551542929045510532306070445917370921961833912657999847871950774133374810745341975615485165940713018378772973128397562280103522442003004147957604008061907400099512691112776880180139792993843130826492177524123415591199433039136536284599556457733963798049593408780907716356233557286813686499825025656351856000509836896692786289794131019329301107248207121264301417664556700216314294652030457491017562631236171820627390705748455202574877166875742005073338182627833687152170725421201077360303281752010572882552772110503023329275876406189058477973935387545248700161067069448832705246552929782969376515304861504339224125878121812628521057463387695384206798707890357526139829751286509660735904123601760910021191570990744941403363662238523465658735991199679777019447538846548157390913120694480004340460478207785672896773929332009588721916242234849956467326626701733047153041592870757302423974041767590479509114647862076471159483961062388188237140998763153002002268751014337450797301879211378247312188038500607109108255423106399779119051666782757857301463700951731161306459148436640868414153541163379659375279219135052751270733271733552123656329867506774152373284279877693617179152437027928307783765298220536555340643946440565363699659580316000030524198007746949245501443706412848373407925605555013454919342108695147286507352781152290597594114241132259249998923078393138745736277588283031124680128633359366152072476044224384241949743569955068789103778817723718977854257140963844665540380806656104821054182229705741230495757279983215278535097575230169443357114375977614112306071069945618292223813315349076839186697856713920553192454378010691085604807846418854557782260729937589020333451367881143692550548545697607538576412656298333206510553915800536058173361163460249086530824561994267875344604060300405125873823507891310639060721564409430794819493721862696842406725908048305988165674842668180730029527668417391134441889341280109594201895954724872068303065172510737748264140469542303819137524543030328415964722926330136816063881677445209275465215120527392577120671925023286854630358535732814750172552687464888167980315864522259002547475602220496569639905125309563890789980687310533622586877070075552604339982681481278004864308917728392775859016858648736155636509215117414232137396703753999013137437160063946365345205071040060007621643635494653258473541637464254302404547742156268435906670620485065762790882751171636601812820098701719280083274533805499531297754245617262885905020165058737325664092570271891952468776726178473863986035228946293312579963052)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [10348542217927723356345828530521227658843931282,36762361662856432250562537015689403057093508048443626085597903,466672374242195561577169625,10348640241846678232487217832621506259755484000,466672374242127391586730886,10348678353471773377595125730577538617795167174,10348542230555795033822871333956012958408000462,4021753240826121888561686979591114789706932227090732434404,5689171256879629101820521885622357134886311231484812870655]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 11131757134968083587442996782778912546387760122603197238521193171830797636836462778242503353138944938294607017958997061443720506935548243533377226896267977585647076899819615510910747778554763145751514450322130733407131057510200866379074689446242646802337242440339634332611285585131467812713373367631999482717571878906467446137796880621559841495079331667007285242913845558727715589213048383699757362129887788954584007414449896676974231142014966479989593273633303305908159299661025411395503538664936015951942774426749975705529359582015045013813910576470382731842830458506470910133958581581446385320683100778649764166549689233694663584698007921206844632469078887234537649783153881410657875976505476955300707319357295263252629820263659234036525017700478510395963291933417018655737854439017653024477324446001323970950743577204466267936983478134825366742581208002956387831029009237224256759333496450152314001240582904434793131885866809582831536513578940788277429873339284567249516729483005596703240950493703887837289489200294043663892920710069471846846388954100133113017204730063328843423991840826222365533488492672794782901701577338920430527545695188340540844643577788623097733084871843374954433080411191596780244126588915812773537055101560961467709460365727073582014435130571557593168504574550681304518982215906246266111301241210308921985272101643497809193359112134414358328651383144624732905790131577633466263915901881623062309693076864697122422648885538930074441732436281695220749557617456614905661267440319489828230882113174215921073790199309446580342203460762680197873163536703429069306668405367912502704628166690854345726131361935398381281050800299295566938183166321593492615628603012712033304565949598331400604028505558832310382415862602070278927823665006481704416239057335768912741903847657482467967683932470545984496570361626995135762265311373745763772542764766920326564481849636129190323632119140449837303105455524564250183776107856693414254770987871798666558876437453274925535017605854925109546898177891946423649612212826840347673314301480670095134984686263521868477590081116408154230158821844367966722884825799175093427775555241753320262541858935905664608881811774642986269435747984956591165066046910999160778691926232192402760009664300800566690739193286388647162009330846327319918894669993441111525298730547143166154025328181207504163769044172637440684508906162626109309564034633386847055698599677282656340101675162207601628575401146128991702716482716518862220713599368836720522255318448547301862953575496870925535214351813866302990029139240601143346102850723291191247444807536503048478243951626332679742325400004199534390296492971597613187525733618276263466378590038616799971738435644631688121239499919886837286178)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [288963674797513595832058920,533191488971388822657101703376911518234894421153635910396999549998,1263249782461880292522387917952678013453461,969849204800509349461072323015222040102856420699325591,1218281099120565551109007485619666692916050458084558067,8162982076185790528226254809807786661152048565,20041387907849553199985180930033079,40378806002875866641778964925531122217470479486719556143564250,3228797885154772342164125074907,40561398749307313021102612764498886786390241265119,1285061751449510255869698384831250851775969,115887425025638171749497958424377919426932426703289903985058255050742725609122997794457087]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1244696605726318504561373535276264788723995124200682933741561412351638747061070413741166536142047507330470814643232470378702366259897790920811166590775211296096551904957537454550948538985134012644567518425397927965636701059672156398834154039039111407501227709003417529796729830597343167354344774021654476762567869156085901569769154905271544329213859646795685696847668605217286066102701668249910596072100341533406716580025711745760996241447688252887798102378295589025469278239555299746083597098892535505256632593211065682765897819196987210771804801434557610704508541794232029295279111564533270548565450800737082521388963529633390239408878920456406031174254399694980736658561818367832691569346458180791728906766261407308355579650621462073532820167801048683976255717260812071639640465336548495017191712098706590216752425818617796910565870785986634323529240719273698283529436351290274384335260862593826746913190717453355458494370535097476298883454874941092637938329693893470047329684298456556566359952571181615727865642605105331360939838682519520198846915593907879760266625278134804943686014099118560269535692189927243883769238828781697388747133169458755894610598038557889270412622107654177828734467070815883574949841424599212578472668802225221449605178984967736624384849422795289219435160131521453408727182505951762590691260821780022508877688234035600841460114325690562597655973626169145498709806750102186690050401938372760071418246212737867361996858544323700854617294244652645878289472948221797279694284007360521002418609147117733785623064901763482527667253902074804060505279146867744450648676511935630152806218820452654355415865050918082419897763260745710746872069926460013622682898915750970818173513600602796474302255480498383182378665926599177675561762365927740409012449741707319443347690687767253597687658464123504176550857898060387194962954285560066180401850703818532354751820891487943191842215697851409611907386235092815544998760733980552468720220841724722826632560801385560323889483597158913237368371930253005557857365329401853623073222082908057986748120575198728690217767811337256503337652513972174072361546413918734965397487745577727530771588460640777385732747088437331225967200923789413426868612419618298484537762255610864040762117194918327393045031499159275775994226979670179792939249148062900349347721339122494537355987254745825225921895586972249728252844059060497868159407179593700789811828775687501766345419946500211393663853163775346800982711151728965142924279692495540144897648089643313627806279295706333555184753891554980940557007281198225551950128905095885838242092511959281737339125350426930002027219400192586942115541243895814998943553494052947804462099891117122134579472483549889394365456837018547952364839115326722412218912712569458489)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [73780429791458155273515108783303640708,73780754310006977848903078885227579016,3268289861362420637652148995846,9278106448398253445549687347339707269113202570,288967659726592277073905548,66871059965133201884736913259072459908279536469951,383448565582570811951282299587891870159415711068501436244855015378,256560476666736677325478653247989467096,63711287664701204405356852078356296570691510669887118454078014409197053886622593328118039788136843249,17910668677460949553657819496958012306780996486260975102524689513552249968711816136703]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 37294447054032191979809281618045189563444791274580568403133285383234934683778307117449774786108586472751533805744335894368801004531137264290544329995191510037765146120917677718887400366692406176188418298245095232062210333330536022548368051693020880685716916213182061944682435089527587228846994378403465655618810694863643032205672207094260897300775458492269034439988882744599932220646101023976875522634002359910679513825800376144687502042306285211569208058961529557836877387684271916522986346507297527718072585910721934072305727723530910023849956090839922223169316290474590115410259562070915069406083609772785806208154280117812233963629934813116057138522589391398063128280294846013446835463361642553855421817958845872358228139128629486357353129796457055201331775534128158871165206930722188897127543337070460956042400296655615432116529614561039680358708297127435681448122997063619715310998994542959207113088876507328919784546041545318403217519429514334539310899539661210583670833271386896703713662953983076176159786245717785772308242122330521066944163065698176041547483352127455364255789655086007628700285604366158212572678255000320753808901956735059188179900167020472094574748126404376973484671188349138920708979332853239389053942805884444902840547381249574708187889591045186177415313140784506344130380809965453368502328147913927949791069319539773497525199960532222197660130890058726966939171206798420112937594115819389997180187811257176419147563728275977740604736856687970155130606728573534648698720392513948953878659460936400874372776925409960549138785537305259871139591403551056009117832176467100783991807499663975703053049723532223171186579093453920476857383918487045496400434257907081559504579800133366184042337781869312939556068297350533335623468601757686718725353039266721207206833526972333890954366337409200967179267911777481877201428779839295290690050383886214920892843040818077509000524870511615351815621846965991674341391984148380632037387213610519974718303258708849600003125589765550204683747060689906482619380454798069902191564350154984644485488417887970711584160912083759884446425217987752161070709461043349464531267687011545010063035587783519786817826529420759126696886921288401097176210882532761952826383358637200078702997143333697716348095308969641168289448162443049457869297029181169946859521440312156511309144453064670286396645296349793964408818268289420037779606540194365330790147405183689282846024029368764802701473896904248990392494350880406991843710750084235909643324226661805811559765594988196145557318751015802855944688932650545349308956974064371805872157846536834530132617695264056251751956137674640608970416673629287868240408256775523011870346793666999552781582993949236897789072350737854464064626640504260196496016)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [118389795507874676447884805055569096591087071840310,2258244445452181419596343330873,121636451356716146341375165954412529885,10214830335444978186349159899495466128466528478,3624938699202536194545957685471,996445809514218670833416038568327041796333,547801877004749058756145506950330934983807746491894010,996458437585896150298351675942309554833660,343952036882040868177763081504666342479139222038444096925821487368,4487592976422904365572872289631297626216054064085165689097,106697782409227453102255281658860563779725598148874,106697782409227453102255291330267120696758995798283,96467270947911132674552184422981889476245112178956,11775789910633683187811543588815723603373017357,11775789910633683187772857962588055469782419726,11775789910633683187811545950071031430205720847,11775789910633683187811545949998965038195624208,94275018491914778297187228797876517166635550984465,11954195872221928172909980002343511238308612370,11954195872221928172948667989898544791696099603,97928772585242035592795488173248878933574295046420,118389795507874676447884808682346555536130739554581,118389795507874676447884799010939998619097341905174,106697782409227453102255291330857416507117701450007,106697782409227453101779912683774977754164334446872,11954195872221928172948667989754420806721816857,547801877004749068062688984960702931452990128845441306,118389795507874676447884808682936851346489445206299,118389795507874676447726342685911469943910254004508,874088696035933405274071547020956585937408825999509789,685499447445676348983741022971901076030285515919477058,589722495583271388098798098050111019919172335657568584,393322596968569503358756448327761768923499864700308900373938587987,398961902550824314258934102,3704061686203349586943040768343,5591133451554591903153806870654121408537037067015290374562,8162905852935600238010443883836157404394310053,1980918067078976781186655996326,83679131773715556565039339508663636725234460543479,77833749677924610974082653248557352675453711174138,88431108642802603688035349577822174319528028293631]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 14515141211922649483086518621466045663393246836496356287546878024296467131188872498153165279635225272745734209436441637972671636456088328429575084007588401285581634695726480085709302369622965749873362564744710568589140791479900772552905008076590145193807643862801672570584134333475312550574222536473164288879963774919782266498145220730662736656220699807370418471058285999407118196676149352631957292596083181312644576895887908883074302608652695690134302212351750242776067046076000289831923302489703838894974105539986038094493507660418377012212921576503942967300783873754601967313045402590290319887623025326944372408190086746853067941395875526944223354648063715933541659435779772396636327045279127152583278319960793419979133063625665635105797577014156080102782984408116705580474589574687973490547224134251868501554459363072732736993389435982132523247841275974430099782375296689240971056140024427157964093983610280730915005819476123239602876820222012820321149555370158682455646732748551570137270801349339157419313328427769725758002572115199189502023310851108818542111866683196912085529736394145835537942986040526850231031957633103363342810307497634645444004104708306398827937716377899608881940881915352980954999349348985130564505748027003805152573131224853628627040170841071281051434470123565897917429837691422312642631016440146433745062219275335685368662917292434006004210035109546091171528090226237937485744053812451768642970108085483196649173951683501900473189638902746469791809267727160686148279299340062763050917324085495197547968386315601980875800605330473470558142001562212622565051299208671976795858143741660763774044228108303290030908937464179797952325467421819682890035260187128994692493098810222867750324857679211184641263209110393263397691826063045664926912593052462277207313260283651436957816149307304451247400877089457831584395841315450602112272511058279663587239263423144119953960367338303748029284893332721571073370378546055472492123847301485250446876110483132274032742104755988392259521641337329451889683568205485053462124409840285619737616532032335732765058020057860754624852855133134629281980819716598944469617121733747770292989620034195860480215159041999824255732561356505221371921342998751590938784350593884034257027745154334113223012223951516621326726539288111409185645916855484777207475977551040568855525813517265695088082113848247803103063914472938401548213311471882286894578124197757269357626016331535204346683023837946582121052368678274623467902675522438560035137932496788449558934370581157500441918872401750067806232525002794640837726265349324697848965551459388886003969320243649519701019737804657312285224691990563069454543604540364087367166970268733322907033483840218471980242143529715793718069711911626660130370264372734930457716736461468319804203696375538270145830921728782772056915702179506213554393212424284398915830813234128791579720315586217)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [14719733314043278892665148571505766787405138520,286546265808071318334229265,156867889581239044610695030744224713490,282914322089616595336219415,154205295710678746645799236016594766660,2307762043039316215410395859781,141045078198529645242667043991957550738930003168078,9006400127072235997027843235334994,609853796125914654684709537496210761534292,71987118522618509200902785032368219687081847835576,5615611463609621553325607355859392754915544922903051422719]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 20359564995159669734496381169187503814715661176302260012849005485098332884209567412043142087056344287419956193553142765394247275322250382045481730023044560342650837868404556178060735147751718509056271649175668742826827378855510733243560022973035548275354595683517111366929484434792395015410036469992919529487439307130446823654755862709708834348050489515226778500778523541548950053999458502955785475131750130465341920824255531706304665567747212673156538584695887076950967351342841075070196810721829550585889401003902906893283570558319483017472118773202989671203263108843793979249101203724340870287528009473958772538425954247042329496395143705370749631328383523791217778511700329451085477152854509955022512214497851959648985385706005826580544083517910063886472050067906463038714621861664215587183568259265012054793761389676614180860218157608113099880337195750346691377114163952887904018641692617618002500085619999453533199757480469767687259770690288705837886749436427417017780200671321159568467484034734723698800005156156790377352522071669007880271244718622063516424618459480458084709835943741607223893054354081411938959197167089670750984031299028534868690891014256861844132816272961669288758268120306481731431387329623892798152944429867176421217229190773707946747496304560761855039708213417895482022995309459753835958157121219985309095027604242665156019684166900676826278798944182339262977627929529339107002769410533096753579775790559542290417529021647735058476964901594580700716937937758241018828363625479180836781114982732815639321891034143639965433505734896436652897072175533341226909313971697681759142915377948470934672861123849543497427103277307725581902224833975254891018092459761594503269200096143066674041654930654334588492906905973015016021155340625964407004136958940450363929956821498905311609820852195310474072628321263810681794075095056337612643483471438114222730900275350562457876229506104155786120250131319534372671813979832905891354634515349565587832592472249381588932997127909470129315070040035891143057370036529777722150106686051922242661186954008488013532810773871385794728375671735526201466141679334707262769383047486559896570303210186630408568606006821078210294159101888616761014893897524897227631061634709678300113002382078249047979300981204764661788937492447374929197168007224269335186813017104882086543167491311943421503732093138912891985548860487329459257587767889421268454947116697979511897192744526363852231705561356586021255087266969213880704795410301717076270058530411461336527813496403570690281051880673776452529168467240779047432897690139022049640123046264677392728454143990720676339205192689233862554129553041781245296657458944929355561442756634733397585759648774978703058139383062849726003321981053480151264056523232765)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2911778842984184506757499014165,2446451223467497819668452920413,46807661720394633385695837372373208324592002967815574585036000,23853213107970162070365619144969475,281709233769447780201417988,2307782599649144924263367724295,14848199628505388957617024074796377,2307762043039694533173063077211,2258264998077729678079272570205,46807735325074635886971887313977395260116463889927063059582320,5713825888851820359158004990054556773850243670091007282616,3141210647444982692419400888884676167545722060406010451033127328959999]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 9911675953195381377405670910851302943601491440846789166450176575757563200279843820828043216406245554909416863351277849058460053047669426997015359716795334821812906959300594648317273203396686233212831085547427516575811805646732362570376487925289334016999214852293696998353181178569587918760667639388236931250952091301969983434227670821256804765933478205167073945067415841782986363328198113947707253390023079634253433155042781545654729558443000135174203451171202577126871827984531460907864243733520883052487532434238777061803170708434553535188046214522167279731910553593369993051835875447727235297796150858497918353283067002100564903540018896105029143540481291182642147529928895215067556212690617455679069652584600379267452227719133404824941020894262275055514529881234709462842007706736777431652468135802229941374260086619313343490843913223551852311583914806268607087245646983085819636356185397003817202076766353973067188604808467678422817054946531788254716593572094367611556529531480000847173903989815530449341453044517060896226451803170685041832212935722375087037660187194011232642221519317489797131249824226503207872644760441728282976811531333444427036295454398155233020245668405070948407072910095709855901435595308012828690042976941023270608309064787064567169852899286071640545896254279042992666675857084772161302281311534616939151379277742307043145937832647351706321722850514886854066804470175157056568867775309495198297564302783945547795619613704502647137389733703047091240317201687364001937790913120538963805557151534682651639388449072270790958538308589068497082715359230669788399589347536032971477627172400203481627982519525786028972712397801084043341239750847447690761727225270783856939879610963071388912490541897508745138271004742858746208392531467127510305566917733970285468931798018948429742369596640565589005759114637422754438522725729385057615854640530788154818292676118503755260056294548384278109260073847526458313059313394244540786350720846086867818529555562436361037903944311130369245618115385095291832764897708329922418300007696519580261546769045259797890743651347307436488757184282317210338223538125202425379658447270785887634092106825996951699750685565662401079166973001545221738261383367512591701975996813003898895883191339374115382308965529073459685910002649110200162701105600348067262011025768874503296824114512651456158539902337751664069187053020157887010378146493404037287333536402839577637511059032503613143273346215425306991914260237222906842272793510340479939043693484309626809251991425097532428729731877660765577892103252004969043733619019323041423984705398144655972624374442935353423096670655396085226036111175071281372141005969523627587200646209336808555189102109503508523821675814946336433367365804914947668816774364010271704663040123416742656045177529132524036736159485)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [78660292133,4487592976422904262105096183270464112637684251046808079913,85141391669062944820517403673236335169123236990509,299848877636953254110973487,8921294525221763455478075373985201676307942968,1600843122769691009142176148514191517634109,5713834878549149888546372963132006257338435533433261805348,436105515351851965136505349482869911300616885208707315450440601418,65489003147682026358525995233427153323022483237650998491303839,5713825892140957350174999641905314849019241946694579408829,50021660453456136286868406929596998688018019989475433443250130,7160516638993979226923107385452265584968886432454366744532,4377973850183552984,305800593825527863294769132317454172684509388494433151083924426884546700726260,20399861436641473050456673392263741122533246308425547374519135662080636018276476407807]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 73823191960011013243745993360937979208845638189875152559296182886014785851316857203214073937350974751039831551426890827614868044851939015964131046440847359165311146358368413224576292325093108016698641657388686039765667314579141603124038627092216483818242398982252528087471925579847646846851078504727912932189332267698667501364919154846672904821435049570517579616549394950212024956770924435716554149742270903161370607636891536127116818707609568917914683971741049329765106469527532387566155646685769183603310928104609139978870020511211049010242462366031950191651916766659042631125715181086378829584417984720116763060544714760796157927512416410328059760488851157568643823460000010256181713771705010422962241944997876810303809065002236086109459758316269484772127986548717861864079443175580933418273540909302347694338597708985911087451830532074850675485562491578452513246587710634745652332663935483343321748182646521274115568185797063259948485338865848041225669509888992409036559681094123684783658073272276654004210117012100917863385302905701922855619503381192924450190130978401169434434452186841104311733471745541990865286968717697038388486908768733957586729372688369485465391308841371064898494336032628456880605230057527636137195027316070459838040321532346269864682546738929524438416769904617157909668985183384660541589089977172132466329839886795244042167629338615764570342827902135196555434421103385183749721865228584858338298446338244488949345953985048302963612365144379752117772973167180887746075603353382721034539419509559995735705049226460170004484487902973585233838112620145621312686977084752571549794099853389398666671862207436937450219254085074460984745700291426825053759322970135749636707791444670857505107682469840517456036820092380720413916524116593221023493652872961096082679029546955114107792460917977560902609032624199286076339228353907782590507033323387869028606683551911459927618665573192001575269548127318044400759483597687875976923579820514306249705331361228990825094325631630907814358133217926727859356551392712516279556586842659520815751590638644122360301929005211646189334212560214783376357658800634078056623079893275668829556826734975652789694044687492126992419574932770890100866817430009056772750022750641395601043325450333282245483919431876591284945480958860442326840576625128682854946475161767920430495806240649682830646500709153605953221010576626476501629744495765975924062174659709326364880306035043793985649510087450321006056201975063003632896463426608919163216868682703639682338768901870447662505605841940560836952953773192731545339545431539754981944084965192054086217298019703643777904603601371172244548809896430391792306226810028653515634489080636804470266933017579922447056497053376728778953948622670414916411770545409757004652658420764304)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1010485734540611061060700013515481346115078519006785209509965577267154868875979321363975589990,10393236287725868743752456003515840417617170633,275667114023160361093583050,275665933431539641534795979,1089025210598359793175804139657277397815507,1437474354325400779762151605224483036811477,2101779314090922691793496211893946139365591,17306374719869277726912404081615758691678769425,2112594570296542691273487384859446501462293,207379608175681409858946346259571298584,220753850604813483251885361845684587089291823945359990230190189434834895720744,45803055684597050216114031387739605595675450712580258927956268,2258264999701097305330195517741,4449958897928196398,7160558543168835575590783754879478529401994224580669395250,52347621683,3513003445238026548,35782589515132953409618635208497566022673434912403922436562553626362925367,745380825600771965779353364788302722848565247789781372,2436553748815600961247826366847,11062509124740950939420458697727715255849865608,87788081570,3343416835091566340214929054153344642955434515617629608203052585800131,49820793197923762502425654357300376542029663778045127803032063]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 33236450310738227541716379428970198475821240545677418043660727657830841040465871364488030831962305457147922915605226609162669142356058800024914901668383248451374122417348972740263815449171607434187933211672107703608385577304921938560556473528452014794303199577752360780100899333582462383926280240133292628392889722861600478155316036331731161364301730392514378061819704461616239426248821922384604433940017094853855568511967524499497434514002407411748895990428544470314956532734665443527449435130888966373008422129534112563481325839050737152596812790403836198578566751019159195774303779496459306578097437236407288362001067900318619623619224090673994335737672421744833006401861985862106526010889234487859890917053219576866022601802050575886965272929888924045851316166398670921151250801895665405132041103806843353248353433651990242958575459711653587954582344046297743093562133551518673003655087152369173098434042273231446682055231565518891149216971723832354658147917385745192175117201142624991207041515426402360770755576379941288946006859138113223555119468789811768795262698469080802648930262192849136098197602409948678315825235439636454344696001790570669936954884272040315987179651252987990742242031752565513302186278233158096330198188969535157565615007906373540555653482004661289975410282519850043099263643871614273886054049406550570528215596999002675737266655210648778601189812489789484837786898957824337496268385391491026253053260868557813211690149486119853063736141377510518564966519507080671154701716619925272341644751774023570675674391531619041199793466791271323986391628966740185359723177869264315332449165242313377986411839335698984090085044212773478271598179185577251253878937560535953312402910073209086965566804178889139350561921053874718751984742255731862718266639608672187324700455395139858670971262577937136501854389554796270405556013426392436330592685101035080647459986713368853450823256132613087275845581098147367366186749668452622276673016713502505129805499921406701189221237872540393000299349663534200511472000427730539053859248934135471563126667177421704643205098364599158002090921245816956515405755129341309980777058484426745134607542241559842524595219848030892173803721765555791483201671078987487673550520367285672553805930513684607690487756827729798529495114452412781314177811307309853488918433885145557747393486915898593231549178572034146683548264813587189043423999121012591520062972440464380662124895132073677478709003350797334717656193771029990550540298256173627971841722529158451406729328205418291980005884616515195805362040506658443319576168499060046961184322651817939253015011026465420316898676257651329303432143441219096064599192892803239669940218833419491007161649637290772495044769769743603137778624918859259997874656667839753631888296703256666539495001668)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2258244445895065527899312607754,299847992103104144410399258,18905186668670435811757063106220708,547801877004749048121997240015344621251116111451673295,2258226307728559094914793755344,2911856220877467709560118792913,299847992103104142262915871,58659295585632524054798905322154585427308637276288931219395458,288967658807765583911932832,108725064609,147985203663825460541232074776230865919116734321570,141043070886503671680061714909318946449823134929831,2112594570296542691273487384859446501462954,1268705601529036711883400906187426541097950,1606287641776538118750971429576235232547814,2258216636322002177876828771304,9538970687680587308253813527273739828302650392331296134141,14571721357521410777566364281445615232281377848558727822860967467020252165691851101183]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 32260452962405731952237389584572982507968831995503150274484961105385650488325942349269527883435360371409155324852677873091550920423399363430097126131104507341708168417696346746828682564504877587039998385008404549067123341349005194178818247367294937038752833311928473825231274837134858267794806393174912078100708432551309838317861459490723095406930827889522226505820787322794301779604941698454302063721330279252036813930009539963994462984387893319077259036547709292708961447705301807149090112212022589275831905898487801080762059661352382579389952989048412235269256861982563299683780741600065689851915460720851245238711348774759984523134482434682032799504757226412081408995870649404202122506499297457783086652180466287408117783987947627537871184738620920484447268782873391230242118641530570878697458294883873685119272121651922972839682194270102216364677594251488279497675761623272781066313262201655185580829078948158159924829839200897522038704337878103780442083410887019569589845170035924931630703218642549023308304658515658469531477540937589389785986559971676336306804985238370567453734257924514555446259655424123007269613579813583320192277720906750127171326640740805808110744791837180786742076838332191952282065492452678365101127899856540460159239184037811954494417492114756148938748291303431298541021187786764319339084432438059906763570563718222508357499368181716988220448562593376533537593090086584528052039550799472747127096679593611987314186921368091203568260427784995405951158849797756529004576732887505712190312104579047093197433902187739996554045994787693858144637943241001704558280693862199447625939181198498533661893882897820745193791926045900552741856327278369480986431045439879948016669893644848966617718419471788642325814110123638879841599381180897360314952046311605959872426914893882902619949658041113001856089022042664657335777735886522272708709743938967246794499312653037370082947208585796278053415456183445496285184851035643351091789557569744681045999999119924599516762684546773086025892102757776760629779481034242076675584745870040800972531858226373717776281524990401807710595326938427672561676065537257017940915343114771983641053651614861256738029779532218579779995248251396406178579194136460495528568329758848108510498721709765854067902116490121845855713101318228554227671771934943926262643475627143953031328704000917388899896482946197553667040226762993929920668098305751401969565165472271035783928036373458904603595260321159607277661744018872507456793476907590599144468365248979554229057228131859891874595766159975836848702001160385074870220637465244793890436076619555661739760167846368701133228175755462301851590929718809385956591216999782424914725511854878663633330240953994417017584643815994926528036461178145153524833482552665259333019834836611695660104653819789133296)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [26505806740754289090557511885293160820368758284690873248523588451120468996,11419310164863793605491274884684469730076152851,275662391080146370400769157,23853292336129724693519632208974982,11107039833078971302185493321338370300444169365,66870346314056282722387254707346046500228890645671,18064600056619318913724618502885802982882104488,13158436112942581822586760482903163451566412969,89892744084584755718850797663867023525252709242141,697488512580957312192479099143723969625071331773535661,355448690080418269608760751,697488511064408626736493761891906112574161707296380392,152199367593231915932569064582375888776630992792813899128393159271353264572880981875774975]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 152912772177848305911472586956406798810908318210600507766306998477038899543941332077427564729735907020680623969527486938269231212063657728102001235178828671287072898329840913150682167493857159173753295820079300136664714437335851227359373958609040572273738066688953696634435742156981859918065557390922325370482582568075866186479410291640054287662129611042698984883404543310152789416962972603521606608556027877160869883652099085999895807296251078605440790796702651852288525400107461740140509689223191218736508359578060524210774764822543625695532788101082500338419723327623055970671480048025573990247391664638957482168173110345980307353541325095876673478326028513121917633327688681298308102536782603126136330425803041899404856823600917787555780978562322171405278789827861701558894948096472537988861783521939369942558578600650635156868311770712404978859838558897508280196062730520794328721778080427429681532143028720691510692700082604798389830696301092834561818474972020829942846433716324630015185553326678579013384243257161499000737826348128505205707054330349809056380232051039515321957838192885315879249745520615239122337465019904361388083467661242678006425794660155922357533427695725978129629479217359268592095402139251144572778899615984330692004108735101656327654275152325797451920279224017131054909530672077321076578261219701916895342842910576164246297245597955179993864854253381605231811814957667327005180257157061592000064584337467777880104303067577632675343817100266212527057847955379008831492386430495620681582132455995050858658770955309342360959990402619871290120798544627215573734556575464978954349746671570418865683764423968639043761635155332343571198299197641714804555804599460403720656919515822656682063182294815413290546054305530673649448407658585789724273753889757152673363385200377998325626347174465383228284531496466781546258728666511453684597524733314316588745960507114500073030854133298007773249383056838004186101546229251153657675144687688875152085215323067545466952292038304515712822129343941617367687127523260124022461764827503315410535941481263787970617197862834298923481815036163675110392653750178714205799633417095227130427648186139766736079924218286855497225956975865523055667819727337689263607876926537003339254874573212248419958884647589155747252820681727077941716162640875895796275649056484263134579899999162928693045014806883306125627136536886834494964934957523085417342551721852899443452383000388935786058154426301643883594356827603191025336042639248306437900664651342012705983140965055190329729247786371631789283674188351053051015538371481440559207111255646245071875634216960641751557227207362504538247873328288973685300658618530512540328879204652223080545806817847747622981253338681117791978675091555708)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [298631686486667226573362789,2911856220877467709560118793972,4487592976422904262105095777622272039604275772100708620033,154869909708571203843282498289274476380,275664604347089059722712926,275662391080146370400769926,6032599937359202971469378234563905010935378000462806734812,35125771635355364317150,351021938982852786791795344142573570320404351135927091442787592516443666864127]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1714810374550208695637076941910999001116341386756710021658238295018541706135688018130019769921616621943989285388929309478839572511246007832680851629429660932987220914640929059079446150026315431709307453550018488519126871358377638067427085208396320986849593895759837202739057352122159554652010327257880951083959451150769964261577502116944634962257577493758955410479166342167261783385518384616290833962473401011484211237764268352180894275774386822395187522268929560650282307061724537537910346933492480297221063276101288368845974126917155655364108243940495567811947661567841910011384413739708710150206739663766582800952945820118945160698977946662530382180932574178702899676153716133160860426248865147608332428950349694285106915332417435832289473254889559981392905004763019782816107802728307774356302328915408625651752269789267884344086029075099635953018719290989617339215095036870137529942667703450814597313466851796403126121051534497222143558879022270371957327666620913069871407999528495475669185492798410131108471019371655273889788471547065124471514349976538705352348288548814915607590662737098030966561630136675866094855447787782292856279794986095624384087824496426915485713000364613001572107017497858790020532141559438490392987649206610659371994966890717349033525453112247492891627246996597807854044568830276302459795132204830300099909845976889954717678740868257903199141452798774336299624990816621395229643344927260208381298968644718319249354891756112701038512489866051940817181961587440730932819772393441466121389678893364148684049574724246860895080597088567766096262578753200513169624494602893394240868120659894244663469751716867415154527513756206592761690881772829533117636190302695046075394342225051749384316373122242482194451082688703231517950582398111703922364809682544844045624364423307785277284520138295165796730051373400663173185633638777722276883031501513331697261095821682881961319532119294061084293750435156371404017787383155950774179943180571990537536320952856134891598895298659849352110114951743889043160369638692680702701401668941025307825159760928481186611949131104725916218078411456171031746962974397016183036852960941300061113914379045845638322023705174087168334599969518066806225691486791048968326978827801905000200269040267474222304950860392783810643292008344163421676837881849158265944208625528021969748800994538038803130756003024582497184576422364970610140629470846628102899035180315078222795704697069651718870911760709099678256759507427352269682626146429889434577586110364177298505482499211597636692373234606681280345951469925241390836899957289961639590710040078697242736349276064492898878360773313388932286742168075856651550567368864138767885411337481416665710035636811914338445674769465321496446945170674728658487871801)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1350400622577742063394063518167961470523561,1350404611154284180420484125818252733765806,93547211899785612968400955233844542188738238896310,10393388734227547447927203206074873929414498545,33945918659960207300852,1689834492015258451292257401910893825737374616094819319270352868321486960473954565,58658045102208309362271190649537745314116331026952595075258631,2112594570296542691268764171655865371416842,2377133842644592566745471244588,736403917392036125815703593471540203007428254574533064,6032599937359247654628207970833311771518280984340329617912,2258254117744488417888202709501,18499578118488232815073096626395647]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 142614421873011903171401717769201424381748018935467675382833449460491371823593185833982087051824330550748363110002063778795997318931053359968523967074030991686823540355841022420604957668483876629188145042588984070753151420384978229504836673917933132579559987162028878675649358424605599154816307903659321851952119918105486674048774743989565375605028184198730788378872354804618026866703027927989154337415274456029652520425758665329812393445086588938725735559611613400182694194634200433372175264795369813628898240353420911584549498545489791478472624872273791844823183834870679483460739990422668605100212107565406265020183806191483343307931504114577082023297891689601580187344078646899684193331345167612466425431320370087867731424625411470556429455688659081344816437236035384027800534468749589697869282504349471412714303005415795469909431628164103891505740632432524961688685087755507050833030290559155246203287919094141495173564600878666614273926298259803727154787649257007735229090465617104960735076666715775156946711721732055990419604654991575577475184323841736019732245130253975496840330290140139438209171127813874279524922375176349529999741905103135942771267814599723311460618886235913927840283595097528398642245311171229906072422073708714549891144726758780022465648268409021293412098967950604368973734334087826852804582647707480518353865729307755445051502952950948962699162525179221762878562469067644964144448702093474011911378261337140240314864168554303416269058030459298748497756814911159361810323623857531090517618336861707660231812070722337825973091691114006664621828633378251607696537607045053741569327042030699229841038851552213148218485259069987457989207390441124419110801651780041734865918370903538191035165094674488401761185595454959992089064464607601743902753406284101477086057427677091764147906391160136499221729302280801034336323674626854849424597233921922775224121952085510436367036474816216458282509828307099781606538168740850202756617863847308310387259359112616111561939666871099492147119092710462480618601777001933353113645892012592510451737291422340789077313177986153119954434255871728831547438934021515263844561818296105519205133818993546178325251363831525414184377159178849041069820288250622543876875791356919695335246920841369201623363291327998678982184723313533156507264503887277382566657245056490132681963668575008531617218070454140967928134062840831999956743811950004434765331225767019263805519087837870560044469490872961141453767826971057933447206829433803241094497903230499982288650453963446074305280622519783599687854071480898616171425453547122820724720843648123202344658543011983015868590444956313997810769872017862631645228283745299179694013817287672314919710091680396445795690260162690868118215558564043073957528140)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1992848412708599958052383108317672411454011,2446462108965737588215557741228,3329948381294522812510216792943323702817011110742717503442075634588378,281713366740963374803442501,154869909708571203843318527086293441520,89892743839570153097810932183251282189355543911419,2307798319817230951899246812156,256318692468524982716226558,17306374719869277726912404081615758691678772223]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2267593256871014307586598397103500431469127816310233031574031366685889357531825954975394465076505914561092765944153042939446538231169939403201141158998425713239690570413858055767668150477007578401205441008701913412605354267462999900555525993643788469998148060680266335871070525683671360494751844844481264116176592590939085928297995313903210440510721338418221637996747382062828298085948577641546120680699062618522008917377026063458476438256751488891947337020619633685964184446270475682369803086136922985334518643106531322033582279836111735971786793564956828822859416564300977465584952984643049378235950797465082224398594572962640577414399675599413648903766273338896879411085980721362279259278824634948478974486922900675348586336168062028645148366866457234848687380825905461915578333790591817217769298208521371425939705883288997152376393247437375662627271401615384078714748633196846817864050907990861364362772662139508940414228903760448825490008491089433664125092529345664374756719285708640553872722998206415104340766930101572523797421453579127453841203740807219101854594780682475365438697873623710837896019153170282967191679970096562133782682783348162449077033324280342028733090308118643067259385334389993959078874648411252024352725812575165086311930407084288254255469810599724619442153259389892422160371075073418603283248491234806846282436597100179758174921003021496788443864738819838006894665830618089567534454592607182551261218313345972588190468749619099155351136163105085123114245871110684887576253942574655446059405016425261928960871510572532009151500257306625818662894148313721708713748288230942248233188597363184320895404042491964052164791464582880069060644321830335972371565338777209377541222166331251055067503949707509120057227630519301932209586143716842417767549534416640347554294596812258984021289763548383116256457478991521134683680442001709094454320247210779859712564612948321111382485615577447601520702684310885440198510021377800382439312798648978674667797722868064719906796380973698163884496568385909080936534237120088301682393944440808826476421592940367645792308669536802907710921177333749287675853123559704622531609038368075375205669103411800251204822126448755529816620490677496912809791135385419589908014109179244496307727597408627535537086077411096970800684660284965908397584763321217282625378847550697312876288427425277993505267127313034120719378335996318738670676767932401659996580553793317486051902970586694173749870497941371987244239286830075579808682606908272045510272408541498112331733775732061374237392253805700711421673290436916998910091065470926716895653309859996049031848212978421486670836126227893188116439200200879551166148513798235143175960697054517950634274175126520882420356568262204974675619627966467769336964187759577085)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [355441753293967835296652415,483825147514065159191206797797387511983511272260811948756071308441,2101663661438999345121390696245214035008748,10393388745527445904052822475604787065027845605,1344928187997754991304077774434567372070380,1600889883555882966325079322100837821273829658211847855708792777209282198149225978,42848737631516172889602462205922517504850995056391220809467603925122375167]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1966197570501090203295485212334810678056490846352597353544702199739860866768505464841335894013981691209720294871860929455127174636836443673157517794299850056767408560333758338189278254006795195804838546474340079554946505640255883288406748036624739354604575416257064153499453660902567081585546969471710938214566175570693696848494168420070882634084787238906918803372017202307848489136731938285285302949411717733920830763972000885198487143181156353162704030044023672751259462616583000263206205389771376523178002987555133485927666257173485119654777959129535056229938347065704729460862700638568671710270310835806563409927338983994501257385206813047848624811266596280494746913140410274950541600175041984794285568473588060767215365195948406949324767720251887444979186429178354300201144149316843672223699086763667792560567864131665889449210805377229916341898491587091380464338524163477681660135827485092529959543897865963714855001378034174125364993315258306225438489550011803917224103620589787890242934697150206195531665387678216066686654132429135088970364517018871305814475706937867555180508681978482862055888396891053064051868032023554929862754575797866312477156257422203832461024168111102135425168870807268158480104946926891981368648643263001025288895629174072741349870582770795562247526979925246379696205155564921870041540610568935677384650483043305180710910351566129471138302964876239116244496578042670809943459770943308495212388195074662504464393302121899209305724810763824048860247147445642412821889400869865934643241889215553323086153476054195865614042824958908389435821481871337903187802876458954143914167049428623631150690617904723926684275312778116549754200055602496305408530566564518322640445951213683953176554272417273315235928548168425520544097256306538620723995053148970523036850452138289292656393824802134380000886031628451722333802561280478438299829732520326633375678476877983227147626957481872990432492236029824420458589062430100832982932816326509489799186385323628798536397857553390457375039747953682021072370689654715239485544009053835228035081993997825991628823386276847654565216975853131752704216793538448072158465194192300334852427551708958820156625043307321193394534460970978451558236677569089194631335369520302525226660883432086673790315815767062493411893691292061356725146972016097764667248837032506051752773249362406520887131259117957012032810781067228714552885222498246654664362785944753608625961582372504312213402286861593620803745855725186094601128038643998228940010267590527358274294143650848114598023070226485222478376823504504768841235542575263783124671903126554133877457283197822465451097162877008415896471516557494321122786977673438366435698156774397529469651561363753667394636645202649659184619917644809241164)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [50021660369635728248950118874807524269204506304240271277710878,2112594570296542691273486826369111168343660,15344154189571833750491386646361545565360905886,4487592976422904262113073417514094292677206860115256500017,10393388745527445913956342789887829264220839887,1437507587783752640873137065799742866546642,58658952441341996877537325211854206557746499028121854515830753,4367991884171503101757529588422365098524701657915869591452793511829478,256550739921752849745975264750465408999,20122289729016758913641214911209449,218039973513302364180057235008634615970714760600287360164857832876802786418675,46806827953009297353137845368801854450418813578588151412383743]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 5040266397157553420718647404066791304254314097643092892494108285893674730976584815767123547574913961057408751630321992105330858928573257737973657879344448050000374436275761980169577749204813441363077374692005471765790138385001858139947308136810700668391328832468591267373383764527646605421954268033773853127212459305852646889852923179802507648731639611211740609766598845139660877824095560137310976847283069271342556779089632333594540467753920034077178620863773682919936288282004069671757054606733967016104104835121865794701522127065264907039537334784769700253342899242392378397760376244880997989577909529488845045956694159654979286292806966714000361977230398654441115864406542620460063941153323648326677539338990479389675725924613909616141850680892350978118444631453946819483223621379779312158580427597072626851248292658184161995452628700626983538436070521653943369527168753719681781035866391729749182590841463529953030756916902842555410163229297027198807335813435158691684583760456734270212589465298073515923103267688083384390569328957780453661663010203509311279059348754600857269251539350313444029060340778740253940480322083480286912113413427950334049396862866740445019429497668175040722403669346282885293890611467194058835553880774821718309368444626263728611321947620811241201829095050674747785514268186139558187392872496362163122317708251668521525978636301355554620398112670905478078491210286090952026919682800917992603817150308764278645081711768092912765610461628939433693843991267377947232165208927410519280836161807920597291159562316261946653204264959430279095372482878628593414350258538205336796462128029364884879219281223167237767755793533653325655559972613858449449733698414565866062942518922402908066897125930026452735077142434010624857376762521039995189499758572690664208083276503472273965660942359859622857420603899266274091778351284585557119290152705575851912414723960526678568291035269397825227440293274508232843971317094807645820874893072238174812814957268487827903278157481987006340791359021848865012376000592588421340364462135984703679147285869716416738377295801606850590892846691737486609936852772608128107896716675962676596096318393650061221524858266241989947837907496553519709586849786197945051241922711908648229826430749650328994749675345897217230711444830215546582625591351624765953195451049098836920251451260128994354057889513092507236786242682889166364729002225865302787943532252241728858547761362209416145199897583023616279932819297115254095805357002803343415165226790100454112976624121458463276144509242153200064568949955421027140925461059377793174970578305764169383806738298702847870761878493294780699799900051305464420116628427042223095617244987124930465353588876246375603164925662316960781328524229201071196957316759828)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [35273904087050425131106,129357971318349705363330450423425101682919334306025,1268724212100518279491021856131987184050571,1268705601610503076035094295700519176921598,1268705601529224884815773368371742276870655]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 21397552356326638332799255354057224788802179181809201190809520869861638950901838849465704904231162733858212184830755860130236394421032066624595721099323040789863137628462592761318800328627241908069058564760865279613541109331318627391717808080408338645755248498093086152319252997241017562594878747553545219765604458830383519237572043540893979437906600370688715466306581080965896956820229697200549663665902060698076529331437919521974850455614392955436539846245954806704482875823721715172915752116105657928553010707849228070999146051588857305195389358034934770407234876048947945511932566683963835598524580360553306311146057433651570963966288969418944818189352968350483354219575553243194970128924655981804791050538059753339442679893218438396268162080530846723705797085673341567782662456403940358798642122973933727155069715045501522011467759851972755216947273343545754440458682654643179726332124023935216775713389101969081286092868828414902207196742284134087867567446973113834031883719044975557194458737794651768657814538596019850677860950322965115739428078822437772957502049246678034544623202224117013534721165142258444438184836070706228779296950666733847461077675027347941524902301703771404441883912904828984769845588721812314569052506273870583812987092845094118699075978215459180570800676105316477120412730903773548831982972914256360027849806785307832057176181541001732365286928231312294216734664444726983558270952677742138020060799941315217205394370284759527633833623192894306122606587260025193700425175761493070462670415287797020537546350427844944760087153448434275874080714827382598248507544223602247732708165533357351834381569953230808651929921288045447484729907240560778757100285388589338139960654651734652169266535554304237462283031574322194546493881580431409140815001034971970325267591489502290998988504982732816423341304840483333256393687721808937394813229402292626558450412505231076481719123348488434280250033278308131936230999478611400790626808710275454994379258930960945851009040569527392597144385903147671345096123862332765787148846108379815288444071923994191276980622986127068367318201233811213123943176664711116953760322445873936903056749284747809540865642870064033219586289589068167523218918896826498890679289993998412004924533014418826147281278622383638044525227648444103722185815970863562923617873242644584230195651801060185151514875353657216222275307223745012657283407830915625918744604409356789751850272639242983130158180505027880037157208655893301520576856644504821515914707503437369431997744147596168645108819679337294954521266307774211441156841909997687006796653748997039351349119791496577908628134196245273947012156925761628669750575292144918334391361449170503960936260766826099477767092116)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [154871289249149989243579144005992604248,15790196290874439410536597027305860585095258824,154869909708571203844147189417729614620,298634047345719865560458014,154873560879025598230666626098136638458,96470125628413476243444198293164951756241524548606,365040276595711]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 141576359930987273867157077453099655553613345802408845162111317822179550215919418140728878167721469588896108154128969405111478881697360575454656201276919991009690424293571753819741761255895071564508108143408014224566171058314359514289583396894899316751590815239376331588156670120782987478754013129634127902277919509988351183575595464713487363902194585924040312608696006998921677837592303095274959786293513481782969016381875221505867298499550874948638819225094148363653118247239989354177093992474855708092882651917205147567242227615089319307028503965651895953788126014012811913383271791097346056886062898160543710258812624215719903438271454388210985945997349470066447748540620900855205215509714650817671075348698569282623157676631888426357268364576159006246895618654036012176185871699488634379195385217192628643083581689094814908846962226345884398034184435593311234660429507194485514255251368782924011583476215118665914825604024624086169270527506031712458914102597231673333810779861820986594709870805246127601052971433252811608133711354080872187828423855424640497232493777359450009649969202839679716956455379547199833297311754022695356378339542293080293378789561256386027243681503901858155103360081078845346588056345461615915520948510035523854005236069826802656827434151809582094998751401570874317630726518168817821104552770305772857540720980125101974393204900435737917460433531432101678963984231726259606038071839712599340637532108614053612871483355918208374784198424698847245129692083503039159118748877106591592597082861890936669062078635946581908460897529203500723086511267853228552412738894293712502666084774367895558091423733496877476521146537595849881655405498998970303415651142303277711062874269317805486220846634200829803130184875919830628299148876094290680645857475060134168705318052908209382955894956040941905028663396359922784994091258502402681166250749789237086728995076779047161804233062536636912840088287016928315580903829444335604908066139417607235389490260574550099281721566807675073758605188811317766518881785978764192317671941476848815328187876981004980147137661389559291497775534941872697351101471689845315637709311157316746644592412041507901193546330579631002440886416971612798765171587596035403208321812228052794510008837026328259070733257231977262258536166142119093183675560123351590430152073946734146726819713079413340613518853545279855780925914528589265182424531156409540676983383035147749608042378427434386800855740626441572842777501536295661142102991138980002662401970363794012273751176408535886040188995048433007378289494320051161525395958231114828331009941741043916774188494074520782255095205637910392885330358316069412847855019213234328675811258734485747784684088250700679063103514235290532921490824888688)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [18905018274972070781582520502215730,151546839719108914161059009435592582203,20041417615987626012520638660731981,151546839887474805904919080555923399759,369967755945983776554345566,461825755440245,28721971866197955983070978037081206,1059665426160448773738092632557074574085586300360582267,547801877004749068062851075859550848152691070709490928,235293071152584548433954134452302079273,72317803083196095860784514291163323033111811879721397475894584,1155448224252225360049552070475510041951689396304700731,1666174015284822018304257465318901994317119,275667113969011607881377088,223468942578914704160948828641331985733426664161049363389463588361230608590151,275667114005145962584106312,682506657780129540921987788628205590464507078697510355,191981765919524004117141426587828615178942880537309414526447743090615860062292690740995583]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1069021329126156667596516400110264919451004427796994533761582152014141170781577662656559837360078041889381128065323291876812656036304077397297962951080829638493209970009813173801348658008474128347465901856740313322515456784218404364098636945128457475330201836527209410589262251591264582487003620289595621286709626782399190647492381301023810147433995288292550795854163169697505641574194506494234573559591750449586216292866736776572067219949165024396317083680623164570049351894871275609332104881619219437804524130332894037333490415454626472319489269789984500594798216965279029926111140031485065957980089309203887852765173942763958442224434071478910380170991910520357741653846279243351496060623767426251703184398758163846666949071761430938778162853910476938057819917185937263777907975344120559338137839584709156318420015238599728044857479402690766473134602102010477130396395761365436350866880742113604713795705403953120971371787965453374303644628989068464507629704968153754195389482721970709197838152879187957901138069713712363165434520717106940162857991196012996576163339172360019672641084837182646434367412973967556783256041094474642103854582233178762508831942876937889352719734730629389031019052617235548895796295941015079454012260090715735380621810115393792711664446567205924239844282965020883416850315119783091807736203110822293489429565898790796396131757034439748988321189811792278801412610384503850314423364172291235971547243932734859205513509684535648736910037990212132562855556771565200113851532718805407907095887109472396240010246300834364003540871684892348137723826530818288892878036978965309705852677216913533213287602035457644524809464354744826827277212965528185572868277452051597558607048493763685053462545594559538540454679486601072248862884504656782090959641348450838953985537640035467999917383033521559487698462778633408530561242821718246587790464587157124851705417654876619680135782765475164486352599168426358002777167388083412979187269183305565215170637828984829019942596400492452372985227838963934513356369049379201508027919008642678639828525419344812081445496974690948009326973757776527396913135258625644145848593661891863793526746406398675447357707934355339750822870647810344736482561573690472890772998701309709870744511418242578822863601993759146031285899017010202660973027361426936866412250929070523399857553169948359847407677858980505766507226247035713983548603397949699742006481754276711200160377738823894292363938489487253839854396867512431255318901815593289088021061964946734392963762624729599949182996549504303891736097971368795783279194614174670336694660642190739094563764339042539443348259171264295479010092573138792204554400550274876944177007388939473852411300762985823468629485480196859750446574573762513336997727350561186705517913137)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [10170141723455928875833567807030250213372094058,201914963991998286870931151,533193096645138707280715234337400307285337952060375523731698116329,16102134479148624077269475294964813562365929195,71112648682662324097078515992077318631547711902641314568693491,30344891577600328690414754941691639,27278923654652673847739136676883576122613486239331156383890368309733189368,36454675851785141479162,288964117429286178174232315,10170141723455928875833567807030239217181747135,114398187490997918356328174285535348947169791017911757521412614052342812735900179698608113,688509046521283376221556295208338186777620333595977722,223466512746265506958248457048464253123422953363766464981275337626560217016319]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 693831633201281063305920364096613243449066790656813793565171877474281395047758147692192717922663511043074727228493793630140477524823351996429233732736568213420273343912534729419518840561638595546458829586923786410252345052367259551940827446601165391134760900942305655174350162323418074840710052498769084658643380409925150082826752138550308405126379739934744707769822242133614445432530499849751469935968503906159496749212024593284161104508395457860816450910175920916510100945379978745105922018847652902708675060007873489788192814709660051175208691528452974122589125812559491890378675765304106433525052316113716762167741203695236667891951689168428780024534709605825869493292120470177642607287509265867028278545147694784750783390903346754688381402775129488501456194609633007458907632515038917130203582433648986825127329473137931817288765672393309389233257549828802722031015227467818087578157902856924724048450987294990559951532859993697018336448856937406109402812705517541035010788993762395282785563116916557085703538135327929171531784465618669294667656350783811654446529249506496552739436232077366938256239574693556878377199008036459278721982274927620757023859755869672382244044391641072210442372042241258476578166246024855834197846436829331320713431783928298754782847306273466708853718976294883480341317539731487882543937952641465548299342346672863233626409980024187269675493288586868544389733277571430667557000938737549011636180797937354012364350712885900322516626525293789411680102424732378449082783622212368484629419383672581001314151989418347650641634238554384436451517477351802621653032949523732135478875735533245375860849045199105844972929871783877161069304641591053121251947386264522930831933085052129265583695038116942174375172615556234190038143052917541424275218882877004986525093025355811924246446567021430981586026496586633002416791739817890344186304332447615949943220291333462401009952346488139487952301667376372808609209495994454977790315466019004804378028956097237521912895044178611329770397354271307027490292528708337952638605231944459376372137038708940425673924851220422187801603493280153525653103183428358796149960598087460348801197300136017928943997001248198302898310449153168143610966741796563524831041302507483142601399288597226154386303429952591022268832360877678112336826098727731272832768896128126197530365067841542290274545126075059490534239480896600822894008665701934459935414960261798125626896940959495205708576749883674643085396071725162032201639275855303108934629922907945758750543045483731080972062151172093435375559425901363864097343441405942204789400207276366871006061596359691609859690329621374995058915965550845364364449539543123833854655781628096435074709017538666016241563284939742074354417170096319823851324371436010497773528)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1830657577606226590632991281740425195679709065105889637715133718199820796488378502,151546921185473065854412493731209439495,35782131271745878813428374501342655084583173381699079024780998272461531474,3030657367812077415264932686165,406483218732802028094476778678362983229553580828259278961083181485,67237238201293074310775632066072221339461183826391,355451199990639351830899162,39757631527304351304989713163492403503569470355722834426575421215135197695]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 764885715944864341843500693130371101738772559226454023265776501057065018991280501632721709889066376586154182065681475348951343057924323258977111546926927608139484839140887595875441574992899561161147299192282448128920263909553393294376083121233099266533733973629929579557056271317497336887858849978118658461089848867695608933994538085009657969009513824669256598739180724039977763307379303664791986554303449865350740722664706116244655274337803094309274482638900380268387647163340307234924370069565078907422501524490473154317156082711947433500494395155089918283481399711155501047545858365006702314232062424655948817868645580641283415376122912291174945007511709640586796490280347128000931375103458200858982660871908334505344831247162260392882590330244596626032194608259177674792850498531226488293459024861936733095872395253352576290701765395046964447138763838756543452559528047988961704464765568269713959485080768196737813702220312798411774869557706199020691368819568385329399280281261109882634956493441080189162302749430509929103784182638594146175933457582949132407072704653705723648626056798126155592076209300064649706522986381949558838931865864293980717737978264067231527611863346757077915739342165002440100605309701005776274510399679379092582785139055711525539682314880437451603564413847426161394151077266830549516233698523786634505899405923918798090171366219168743285112206993700668155897924477306154557974624423651174630728305395809466698908638394311653406836642756575383493978055056200513207892548607253596863483195206968828386246489600970028924849936425418722514100583827580053708858921278528375252316816669988390093682633242708045587658841539864263174585528856199285716427151300278645085323150059813854272350911868215721442085160401991979345820236392301749505989923955291383962935259397066621192014287544337880712526359876319198493782843286721309724584319412227280597704696400615895937174955518249963128208428099812710771453632692703226738220453928864043793681437228633196798636618165962068000820944325208322214020550492874997161805957266562548838195789930669480863789292797652307295879131276557466764602106178842027766734586189626273641381031132676652709616592184846429306291940505144478125916362196311113118696641928783292165019047900706822391853399656771727090966939167762106612373252173883587406241972805822851800199859146673478968331316429992344707401419835456776905859874719991200762724051693638794221394628828569159937823614733482807275044886293573395536484038644158977543361094943201086758158928338341979220084873143539402407836969700385389892049164316697882531132282678685232995542700589464072528380336697058821867394537000577908191023376808998934324902781548656308363026695581519623736582846936446121717334184326749937889907902964983991923550927818634043389)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [14929665992656343378488859250158471,3333066190340320136,45802221902249958821705855755575169407513025338722556769233829,256323415105223830003674022,2669335877314655459567588729783499062779656882250353989228787841330152,17525180543424707810186376931142635,349224614534117299185490793588596971116898120092024400472354712532742251768831]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 727623274241627879389170107948787940981810085040540399078682915055875340657902910523869979563631406067076581104100301229821905385198709621951540818497891895882294651477176601788915021777497148927048429710526828760376368946558670365797681847809136407310147311610040792792859882643417732441008167656678134710381337507032719776023238851798941275129680316378565317251185013812648477952486675277927847798774580892729862652455277500687275768673975136334640559884753462297202487074528583164582251958518167693276465166067773944344823951194336516140320575089121208016314880238323109236530936983220027418214567362185200217116782330008273646230644941916820841191148135956200934730964736166516778387783370757724505272491028437892938801096416869460436202814575265744900920857212775689283210523005865169982808496059353667345890523285918326660821603868454464529010447447990841165644632067568484824308917488939194938447339593256203033045351835911463344694627551653592822099007493270744915915499870947162393534946761325993249165904142026317030580931545518025283192032073107881286432260395319527965617148277256306994074215819493420167258208672107583493624881498350156129414218046130275272824782475527906486115362095381550904587525025771546773741515222578383940579679681180941541828763129808502571974252208322130785994631658437437434163066352214339292449935733766937599522736371329881900066885184690232493448314799218866705599628815173797942897167159551407364481837689754958723633056597849088446279403398446321661619650154236441222080085013983309222048050267469116039136474497821370928214690619084165293896448308931974045625872684902764514677048802633875746642568934938072187726896476951968883729347410622368378561894059215841399696782888191922760893163741859530006579138437392393472827206371413192030615586080464891042421201473691367905924289773925450016846344232923664607804874406983546172148122930400104051660354370462823197436557673513474134260495277323324219090742053458407308193343313361043944797192794446069939153388212413893894013461519393905234422717938686818078830470760770574429785000444006855935490147118126138403353736425305377349294757872191323697947030278197161017493682345418913175511939643118957662849722484347344601432056511094858504771318472807516164424087581161105910239716550708999516738359200978151196761512400188187501127722217799093642035139826272232271979242855144537274553390149364510237383606615447368575620349588255249709672014795663996977428034936780448132628480480017424032735906333776721049878640372515135762658812456896042281942990991101309102332636667359943926108970973208474718152830589926235368558298420616109402458532620984143209952984564646154629548993121774780965518066715206549115272907897219251229552191111108294082183406138060355383463668)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [10973044773851923475397918218631188739533597830,276847711392586263004596841864961294815105514271870839497628558006825951718651,78544418333384842462309377975228591380484857072104188657823023,5591193320508287947126506618050754379857101368621055634764,5321420222672009914422583348645707906589088934091724910008,78343551077848448790040622694920802514265465602068501288742374,25290924096346181271583103916213075693550557120597544708598508154203434495]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 166236422019194334341544152117113285135376273792454746793393081866855494405157146143430783576503664324060169065878788472346455606210128875852576004173866452774430440923999547618861411716435241839535897942996662105776825078743649083940176145396635600368697535564443306709598041708089403406149197847895596455416420544933824870689367832213798715552445931124001201474990156846983163866921282213322249616891026075079804314225978544028981602587106768658135388511757346326425685307157626541881678687775849492401056681519927139944278550256102891732246447196027342122235547487605869148039261855941484711556440736894015192755465402065015951694805326485812922674271792847159755968675378977479403598234402135284233814753622845104711964772170522979990509243078628338005426879596749846283127579853504570796078945003426130349899082229355289670797809936335884377698881796422431080753619658576600403644661028768133480419206429135965800982424716519751696482334039705691654854467588228174931554777456319372253377846768075926063457917415107489220241301313702731117865053818027957287765610104427589087663984553505197230462023099845199716599586830391728498183576656524927590714006169702005637575399083839495037104284905639258015328629054738875651066912691637928292657775969254738856015280376400015867867664637189211900398032720186186172610875774210012405514456871827375362473165136654529305815086428928269623532465831344941840614364367038149396201431020811721179325427728760743033392215147117204596180866803942341345055749317057706096085259960965536068233863473001879394235138769810775093847912564633069155225788953252260718343162607057513385883984480693848089863728613139248812207289959755192793715022891526011379303643831862261941055924367150341257383664357071034106632841256351368568843229983960991319665081759867026240318577270098222758836272296051854591210423087029656729395052312424346630556540336260586055618222233517331583536418351006992144249950934482683224805899105489652640232757344851231137788285134956685134484287759732315828501846276584799936477116809249346129721125918729969416786691097183917326851614799885991839720011772799565144447467334309489440902682712554926285775645940963548531680675438336217546749225676477254327041949832543231646716417528282406734827774105187480787400295668682525588892206448517426934325086625930327995494620921844260333518203978000543805072003426832815828333020845944581342974160110227341369710168026536424618359828294903300636787464867951076085836328400066230585388903305341885757721372952753610212062252682390804107625189229256838713371338704089077157297893474337316290522912693629691359693997326630354965879681609508819380941218004845073566085605221019587925667518964576869930175041201574591014168718309914582881393349252222068)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [152212589868664913677726616241253674539,27423927472144377828092074465553975,406868427140979,1812524368713946463682303651768,1812548547968424894306433134521,5787265939829886268118101399961367202894445287658429312959,10259584285634699970913021655461731840844918727,338369105332360564405409871843386471991002834693919824353895836116181659971540,5640266109102264155163750970433578433855920910476444495836,96467270947911132674720582958820869297224305307613,5591091540801996926477765595460111917203118370286278504423,2099769984470629585240077791208,2099769982257020296394931597289,25732811149917161131151395529733085014595106190280853969977916588061585395,18243006018207563898861740542641258751408304117,14146762537350787376440906014674701486884690486635427259870208229001022612423856844799]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 445001913113802811021005175490060548448809748146870904624218615024317164875206854229621376631028316545507924822970545417251072274103064276361054745472200247193630936319413393311906720790431892743079362495820787522173289396147783446690142291108562343488629680168188413404144119987443434516567793708385656829583334820070775040655945355360082432250528954087024118172650907755307845015671793878203968807502047734758359262488807382546544839144801691998958790376421100455502893615320789635469977810329678295797067644375894736757801734002994066505573057046197313693646884475107356509116737251184575952984257656848337715934120917366435318162125006093984510915843870499137002356636460512861093097749127562625520465294021058045507254220058047576564752206724433481115830871822977127122371771416132244562226526016025557534792345545039690454659293473637560513340773233904494373831238916488164636339954449942953843219243672603594115965521060861369188817315394266315323248630582577513887701140660569133100229909743812334239289091159700321356326631602088862083200862282266595735491056672987672144970399300547171582376468697936612043262636617361298213484995209377517415278072575072009760630777051951742692125341990019911116934856665379000237607761418017405563353158341029395694641444534277007925189713101504342557978513551930145355528712325115599388451824018472828043534360359000585593639997522299929287299887666065564809348462259763967395486448673208605201678201433064167609876005522389402366930097720394721998590673535253040604830615712896319850798586946146997184917448873341340755302676963853030783456884927951397412489873447141594603853063099595648362711285972907183480242612224616965411902264173533216609530464837158153224612063560105757549514948590273160645184298562291029451191109391209606475545474120954177756399531806703772164094531546534392969198936856111343407276490496144066973296667562767689486517799483663733139118035213569838169215937757747237406540083387078442202191569457460268499732528104827100048099341807709324924036257535177667110277536689832873101730141858376723690300097042837677959057981850749549775224676489321350608879277212003209157457060778522564966844729967656940463856060182171148026688124504617316973096770446835796560240651255634017094923976988167407877908769161849662691369921792168943703408111551184205410564309717891314045176786163375607064838969751281525441201409545344498918603836013866447128348460308021778591022926254863437112379650173264685199959258381997071740846942384239573688918930121046952359743313538709238806345910950935617574680690556603750273673262203000764633054461985620037827060741063136963553818786572786787588793773175959389514222862605144937960123322224591019433352980698013005626122592358614714064699151466713843624748096599371456240137387408573485984)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [25401500347220581603433802663613716550818537769875769638056067418768502793,149446705301156363459376331232916201158647004491787,170160981429757319970445488567762710541,9679596107820574721920182387256565846499454993,132937647956389503998639098213878493203,132937647956389503998639098213878493205,3170765050412855338,132937647778120092679374554159267737655,9679519873935262341684341849054436008376430649,13793137919171639298458722815635517,73780429524024416881424182432428683336,736400262076645608759799693244114069127632231069872630,132937647778120091940369637813109649914,1608302385303650378572663661180865016626829671986931104516497888748601520647860735]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 45942162463867694736731946243030435631701059369582730105281622977002081499751858681974506827075241091349293716522490031323276139761668864973067458846798865125661771914246700798930399073256883711139517751839894461882900420283767608456511797055667118726697243417451963879297613979174952077235204624940102035052017013983971293353834026925303994836848261617620742349144120498340069110520212305793059306613140710972799704177381673013904866591964888015842768222215077550767088162271480745688755053855644906331334152170525886743826343822129762034050621882635548327692383097169890870888273476886933542635837366214649691614322792062086193112692498671430334035817151730681354405360180084563927276009567443287777670269821176945127231772848396831183783409583070591878861080513960456000612411667877018081091165803322731156922647688334013293146342783518899444962119953993214036224495756803769351933672200374055438354995791602885514049917027669280065556785552186647955659428918509617603341463890876613711899740079741857679911318783248338060864531370742820359662052522669569509144658044746222494025101614363829726603682217199177061717738381506227598314168434454335302892853432787252849863401033061257380776934897480959999039664286670647978935819947546652578376986577918906377644104008642107731710512856999253913948248347358540928708969752026294162144591670663908998486335381562386973330210294820754448873956869871047527000355265955176199852207252265951653724459251818937116637923352664788813268870704047807672846216380372172765745536931219440062886689724703047623312620859072990592274083199190706933482854207403636038725574841941925765369489221459561719389667488063598385766893377704838894436602436384350955933590177015613949116717693013734344355357897402731860075857180499660491878526491065072497395192919396351472028714777463646167704333936003636165255965280698880384712519823438564685726881241827132454338208229151036206858484411603897755148380633791206519095956169249782358988714114329261513558610690455230409258412448316052195621240486330298644084022136766911512838337631851639040241091825358571180799224865156413149217113721275242654955578519952583488067993853822127247284142004340273667950931475249504210959037127528131455809275471838239833523916395868085934260062952340371801139704439272632035420935495781891013619965537870871297518707070186689240710772515181140759765539779237228444644483430687127917458259103886077319940807479962408536159561110729687705713764163506132807813068595017064614722853688584994985321829505649693428653704700506264032053623460242289459358431024267593611997500318441485779425749214127563806353675674413692264517218675730825129257255344611362669081389019918592526031299135822698044504108236589802271821246929739761167014282988604575800521949098508857189198454593032)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [1089026542584812816306431339782865441813001,3218789189770516896453159580258,1769579311914245605703747290460594844758627,27168536100361049030554905377699875886235584307590996160730480062839157349,151546839996413529362032533751930057349,10973219008395755421516294676722795797518250693,96835501282779415246012380211034713615465021928217,46205059965766113334467219215643562188375721873456441175077774,292591631856935564833125264,378511850773632452836330602115951901901297150655059384149301490630,121636451356710097137142282359820284871,121636451356710097136998167171744429000,164174505679065614954221593279020200909,121636451356710090643636166834925368270,11062438344014789390542681703845761265430983631,11062476457633889065903361424446077369305297872,996466414820060547481502037703668175238097,10259339253750817040380813538782026124732429266,1089026542584812816306431339782865441813459,132937647807836699284393465225983587284,132937647778120092679374554159267738581,121636694795157454952559624687725343702,121636451356710089463044546117514064855,121636451356710090643816310820020188120,121636451356710090643816315218066699225,121636451356710097727366035124488008666,121636451356710089463008479936025785307,121636451356710097727365997740018693084,121636451356710097727510176700842931165,121636451356710090643816273435550872542,11062215088870808317913502303022419175669265375,1241471713494167025865794564331443749155808,1241471712845129918548941110765131708003297,10705626420838299420278110211483387481335296994,1350399958206964688849048445471829262889955,121636451356710100088837550915927438308,121636451356710090643600100653437088741,121636451356710097727510154710610375654,121636451356710097727510150312563864551,152211453717001372096898379434871288808,121636451356710087987268954039261656041,121636451356710097727366039522534519786,121636451356710097727149824957904909291,121636451356710097727185891139393188844,121636451356710097727510112928094548973,121636451356713728489465714121351132142,121636451356710090643636129450456052719,1306811909712476012549040193830163585725424,10661024929110468715080245375082063706945254385,132937647778120092679374554159267738610,10661024929109738379967415017217396444569826291,132937647778120092679374554159267738612,10660752669318210250605830277045407222260593653,90258119248910189581338670431093065678642899088374,51428001003308698126336866799296485861885548047204895867565047,151547002315130824012294161627645244408,490397121130033062101145643164024017510433838390881366423756108799]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 34075716163134133669287879949278980812931449981495042096240981241007436096005500940204924492793701438609876676351864251099669792143306602955621964716531257863350506686952859051919116170538351496323926592027088200255862335814924767215475964983768661359192593583940368124459226088708820730190575177070024976249522019815009122935981624655694514214529985076030505194127774453410121733368333993351871857521103611098485087321162968376146581853978106228334208670391786587631579782436866915736338100009308009757175323077649901239714347857691753450788034733936847022149328491215032033239627798501284004930630227209925364437356512053752069465568721710969844185342920196822720458635216448994887225052151819936470257512488641153239690302019489809662889188070820805141284839618021556708451230217390192066278816595447295391477738648565214832310891091595256175218542762491397024788058715321621157733693502022260021923539858999897721070734428285554578152683053930239524315581397853790115101322097842000363193844560177660642783849946417646467114186701201944867150109598637981890385239758387386825803482471729327754589871627706136630067214669274012763842252139149308565830184959491948724595532691903291372732967169046161139586987259348983462266339787898730727069609749217941260560994555805558787110354929346630342184800088755520893032114249847459065359500434564520272421625389381180498111941399788545633416350231717463050057076077153873096246072900434439773590849848744039568358584270503699251328069901235246470148121834942880575532031875599272896378814252012940457336864654775264212893143030444551774074337221358205821409249779226908871355037299654777079894615532360978631771432196031150102164650130694296669823298781113870656581060054806719160517943229283587750635268149505462084329869659349924335222062941884226992153967174191353865201471067155789805461585820940629911919544788930463965595518136872011633589045373831373057329306467830529770355174482374272044059510722893698981445962940683809323393591781201910757829316172236466787300503573833133713447519534557390729161662118875216317540495769468386466747471904171552739188700966751933061180102776843688180030793589328192916034538180573745371281750206777811719206364430599700474085379754213739469245558069035485782333430180517391117197398118399418782722396646274219110045272967980908407746323370719301037432164330520808939325440973021806329401567044514645405654185941912899232942389344807365402709776909121266225529341659808083184866022669490575360175577042808880571141310480852327710639398442034146963083779724949663408028682237296592373711578133556994269092739539952017010954020870511641165380533003033289440517795426447332584913579576565024566893197045651567345081558952368546293251203969928922788469604357161957138118170715972720045262645257248457147781663691986624260819651584972715123984447029280804080882781661502539293630152566945905228308445452810748411768155163256531140957034147691364886252836251973884983291262069988246067930982104801)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [7307486550957457156496430086553454660034683892422341587969,164174505679065614954221657051768583427,18580499721313644109044870149600534,1089025210598359795602362389881150453085569,18905473878010743754559115955303921,18580499721313644054797165458388473,1001912924666599548955739643449655979177471]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1339628153798747075791481849676727513217435072367949975621090799345879711967716765055639084272880908870564819581372847413740851941110177871075142311174959231970537921101708948274585606660567824942630514681738295751341608285791317512943256111439793949282014033479419414271832653579086907926951754559093085663284694687398807058128711728466465808908919014825208369746671378473986689297508601099565007928819803102603406714654410538758332776684412821432635162914871380304945189341062550504857672973814988056133167041306852991813365794035301757471692464838276040704676419973300765104882135673469903127194160025602668825855926592030183381870471781427421171695614371276051659433195702966352657407144228584281245905602495965813327375367769045272600102411340329122361557719177388399621758956565732531759980295374466244716156576680321741135470886077381284593589096984002656810157537683276880794238793998821408665723836803162644329999645540703375990149577906216191958043309311000879171648260059516914501012505533194651262777594066502146954397131567156373484440687420621238660663335526561144835070928742432458612102731373071228721702695487906655508735128024219061277637342278658502464548431476396057238985988287552277806942079295592139658419643779877278896440037430630094727472668632009479285939012965458560333790988337890525062811334636585542618776270176479760600225853321356669197341670733833505963027476959811563867449424311456589621376417101203917370356753629824359292672040743381871250673181745009893480196301283000102698760351831944397175111280885292682352928184052751988049546869502497340032521574657295759152154506791945328267601438259917838941128514615382619910268602261601048165554950131685676379082713010974533172688679785166920769769118228829982487854058042072415238026553805979269711262472840500928632051776232401655892058342774480292112870022042490642065505530905638059903834956173109136431569859669393771900486522001465665288868116745439752949962689268956733067975538236840102633984097804186055285129881765764200989365207523629800821352382805904136500793002940338147388778850897476919248878639521458350589848378160731547521597633069100709048396299806675411006944510639729424248331837138728776714868128641644445482724588712041284240146149077428941016373955295918033420261342424715939704877614764305613604428694710396754764842240654278008818764764840264635019770518109003925741851813033195566054686173289035132917558238318419253136467937560480038801964543140888273584050496899873295771541261750291631993498363677428981189514936026958273938860407817105240573760274378389858083029877341840167579423386525243118299969171274228585526367593324093352016028310024688962393635656723482981389130609474064053642371651653378483530884827832782364642745203778575357095691600017296989448)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [3090131678449396039816357639686,3268405922373210345559902484164,2268127407386919440277756737397,132937729244484243633759337823796230078,330783179069852127845481387110744765788105380524447460747083544557,682512869162153542108068707867174449653367868504963071]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 5357354880400579731646395678155842312136662666244912886520557028269595051338932938920016034434801301771028384855304218874255755319130854294031717930691998283502110132006614141441292781585228245133491799726866897981578667494052038126750570262227153535534760529068313006819683010808849783058094782342655719445115498337685867044575159394967916118946854092918016036184089094161059924327813337329307707708295235891562310720355690536095488778567260939199461140336913258542753580375067448244204783402171771856999679809973468531997765052332990975570712795982981437646236794614452769652354694205679865343435684436783733325392167107572265056014935310796674593093361835606551264404960779389692180600124479386357111729895518874105900602610114877386463790357890537647823047097115961257526841909498426273004347165912630960289695421257492032511821144330965235885651229138429469287118902065653546807120516001177919232892988598824263129614542115589772538220707772723493665829256638966130857473751966358010475139182988173328502263384390717137255709597400540534120571027787431596920937419557879585540033128524898422666365717438575483921489182404222918765330988592791315983141607324873390253444432195201027856544806728661798904077953823372209220602807982499287100735743779023967067834684587402347405726183419435938637939450438590296431846549287182241426424738556160448147454972857249591665174631800377532836981789279769704652816401651531603989177859285824194967988376455957462042573301559976715479920589784265205782016388155083963753526741538065953050470342566091192540782762147499796039962778389730381374932038628535438782649928510622071900943075306710993019959829579699374403426387930580928369132287109356568997969372388902416275769355640056473849542805367661813753919366474241803385623840913883321305110557040610568097389799339617766437782982666501945342794395347687881870671540175637967226124308580023486816292817646751676991901882606817682240023291090306260659003764171462072849752183794775832992675957155366618707930240047540942682475840690826783300870076781103655983465471637322932107372770904144747014504791297762081215053382361413981299007085654556463689775226120463451563742217389351565194516236993717342769624130736459551933021797579631414773536050671627971753102495780850959443640949285367968220426510664223535758053294448054208033279426175644013286502038289165404409127947298118646316227764641846490712849681675318988810366318677651231604600285453405690366662774498686378013020387228283437917459421322009693645398293410421491805765100107561780041877629844989389345817165123845869049022921570802478358367724295581893818677547509265614559831411040741407244358653803584934895968904173239577741278312481609188857061513155387391785097261467364351999617931944)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [14929665992656343378631795761772562,4855496680919729863120962073527966608180667235674024867884,2307798312290184488977617385522,25732811075864835859584674632936027053704172861056736941938993084118661233,421298786869896327259167956271118062588170935953217160752239507576,8965901482736248960140369910425181723227093256,10794862068737617913591147616470275053029193994,802275825372391243853797390607,5713831875527902270434536481604079504990003868594371852658,766017045688245391390155287695046032215012655499397018639363467146446528542208655825417304479,682512869206787700942880612526208740687525484455033343]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 938619889204225121958216391603881854001005005520004953741861840640629454578570935384318731832097413321679136422613438230999550479021327872695026435681395895468479199106465375012972958388287451626404147527390553327837632577690374207223018887504767286360687481171059803039122863151281283902460412265709596304375801112125400367507807076854039391010202123547197808424036634998412296165565143789608097773530852294624103220432832497778387906034377647729810387663197429588155058166960606567505042442926743804381354457949218729143361078854708928002265475500107203567577441645885367247054157246556038847089306592883927698228048725043790557708201391020387877169199153688212867483936439114899951236833367323426663718801399732229640737911525283963074663027083784667322751323070913212555523928873199850028476469677261418310986664433727944028650415957686782512031024277798999819744278356778828004787886942288382183616424272746248610868805380253589547743948033527201941092881437072185969489056135011910234536033169882514585313598596850308878928687029507093004721464179800617547196031772418102644864140133865228968645850843685170426911809164537379469317941410479836090083902433849889407666210535507462138214428510800103054603366222034071018147371626469664461501247403029576470644379261996634844458597812423449588252896608086028092210970951105548685415652994866432879667952298065882235729431212237117327716673958323274408656904496735600826979853267603862832164510128619084462073615165282481417163827166291382514186216513266912850414007313550884083457279361283898788106135094792896588762612604226958944750953099835493964744645194243598149097737794407151847989203567886427330540191703926794624453467007431229689967140851110703073380537112841218201331978834824124353018358368661138295940273588945530168373668405689495172578854744605149345290186379183594001315778100551275996864296665642297785391914170142081353063192117517782239199509510572086014895588647180414332004813624077228560414841255021784503815472897872251387381924938354244551968637424228300079723324879233784718088877333057379255378362809441832298664750282215991679474743642339026084175165411546317908188182519107372340139080476308607927601445108003592385742002243898965868448990630211644546071381272241328899331986725292735060077042253566539070162735107095369273493570574063453056892488125315661185628970548009916096548011638221310835602870667683817921980477833916167261511277362327326240108598370324844235491362760609897539806806924821649741188731918130291311151301830561905193313051276974751472812627194236235870932887604539160249258124096984333020643783349890496370095849405883577709203324754547176121895517363314831633803760212583458890743302941964130492818253220255206819001533949)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [85142729958805414152893027499949240859281412619131,1822468993244182541314072017881,164178562666113031933166507283981040605,1812543712265146435789734312927,7994044543033481034252571575009511264250380961905534794736,404840928762698160481657185737874133278004703942586479841569373183]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 3288574621918340747072469210654326321450576465854776198004001226982229524888547865105878960119312286540720452965736408955231140508809765642240586019405368868828151398569513811323806994597860261090902948894098012997549643299430515502800469257498401023437847380012082752447775557524546202580281308813639920498504236997212141568844348513190114939454116257218631465092434298682931618527142801399203411148262769927027868183789109688267634208865280071266119197947754217750292092916953707834368472519937457029610331685907192478324263511430558020016820617859155557058090503878274059621319641934220719847446605273524919308991531089377757775407539561410152979695315298950574883806887626454706520718753418401497990873340309847025916193981521643256800966864294668320399532715789763693147465402478056766576870263011086826840939130060811747183223515786933414749527663920602854164408495206883933753344347939139002065263571955381438472719613178599468384277593080541699076594843163327867405660684241390495521970239461730217725848673685364300181731144717724104583811298900746932076858649250936518883664149906637152278069696863337797626012999637926561109042277388749535137110458215533117317606957403666316815118184310591881170532271351460355170493195780971478577286181493047878978416605355947032055749710552153655640272472695396901948116760686459553165682388538907011630708701678883488319808784593184535695767989320614736919178740692129346040401446690299135346972942501999190046984837941972108045354498776069149967225523178616071759323910492871115000196534933059454635524635500901756324277433879219200349103380843643290622061368580995364242017360660316276697341842473719711129069968814930625909872539121903983268089867137783301730452968075458085987879750498468130162635147783962587766306972304393161627038697711582635701780435049311090270403569613666143601315461231549992785546628633633042822563671812093655249447515833730170942797686393959736652706751111406812870077418395552130371499682822446357661685666973644638192802980171739019337485575415816771124557513957587053817650993574635092883270841122073336444988929486407287031839320093860526356560932716180685245230846380173103534065102440513440980757068944578548526982737493222202883819568283885568051816731056068260114207501570436680370452019413011689490515042378023404108213348875638034922225010337839779620200621009220206746578524886006398651863043704757669583012015372739807073140718093806483412783944071543468390522748279516167681184539595738778783568610862426145068490226480723227417834332748968568930134206952098329091101507151166701894405038699529847339537812407902320301285307301493820932603057780445854549959070665214482111896262916241773310150816060080423870800798714833017230044399261167623556560409906265924518825052646636704557016040776)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [1812544921190966050418909019221,1812541294413507206531384900694,1812524368713946525254954810810,1812524368713946523055931555259,1812524368713946536250071088585,18905186675921629546335339358486012,1263279693012838687856507636932262276431359]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 2648335485406897279569126243272607679527218536016131233787758187497190190512933981244354904739628268336038964812064657471881143644313289828127273524986575730403296241976930400990102666256253314605406909317168830868348835736332166267736588817730623881792254381894560246879708586584089727518489160083093799692255161692557098136459457574055107326344054872680477242408746826984405016773837145957446205671222555657713978570269112732150725612368981327781034100295046515330547694502478149272126328528240838093432156237267197418470510829603966896749476356134073912488056282634423081929847071440626622701025927392563177408374381174554247960423301052789350608597926722108487313216243122155374048338194166517700743664701552894930617904966582270323098693024698021893357233521818253521819717949779582804193854665667841974503839389691924894450664565588227287531957044357354709578373405657411000429580809411520603768726204023735754239397314349878880050336220739684583827762788847180394154061105098295734030726023330484747518145259866556488588287399792068401088280085677163919088060365386131435832195870331285730811819742154677238200378905374275390481075138734106954805506808069350359067450887512720992811098614649744159537747914398249258945171825273591264252198647295462742059388460715947004845711016564536850159404180479080022514558261920677120100794466186240967225809686005835287838459219776023296743989132534627518112353852909961314256950129378639174032533820311822894281519103141182757678938539820506791456894589118576207749803339277821168985276166292222838960543852657526685158738418374690997276723151142826152265440452991154935140079403329258664986494017638512499222631649839161020089610149324470984772590958052999218993912661146044578029217850984869857717370435629736461511050050497497359915263260081811345814107410511553957538930480172284350239690344034007278618129667232442563447176343075465388080948832320328360442413210865067181754563981725939066880082910120798002665360868285885611469746151598536136081207329236549120595615131475278196271496323250917312674140027315771634043447112211732012827492934756662053418466043341209499287261845407097818126667968800010347002603116890750331216791536447016404753359452808395849405376353001614576133029277125177084567259336386674838345907672346148772742761462874388832748246895580287376088475645298735121813582488188282068160608322783960930203548642059789548098966389739241322539040797584296364458737438247116905580650281910742506432532713467525515394543027887605138672049570262489495636971164113186546837793817988132891023117237072133611447622015635567285362966477968857702247290141709165383217444395323315049359274820834332409092729149521684242074103816636309788546475279476075749110092238193248383971863576835488372823563701523561152167493621599916126068)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [221255416102776662561160892]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 189 s55 32256 (Replay.Compact.unpack 189 32256 1231148548414094592212723100396977973723512006515189991287000823861486633390538558338464239375016819597599060760835784813153872390935473949513054151638866796712706291491102862019638141625030420947960000407322376921911852777182921825198858970625119536899949279458599776482681940142872381921974197005321290205534643592941980608287064385130124336098161778049891291824752033158786169426825701585454677719942748470020663370625657221662661103973568896987444216638979712194790133626768570011166045520448350190688797845863728324586381080551178552598198489628737076067951511478706708367724937422434385023083820415653709697580760841212526832029972593973476303564698141163066950839796359210057104134496705947797687565466866822606373817291822588526437000314330617395471870437353968421408819243110470583029240680578628907379385989501542200030615235832108485056412193038830319914107493443417233562800981819735483069467051341215348506969956004204972927429949783603255484677435324002901004744600566539370631435040997532536712573101689385998124189920244111955268001823624695988562910857767016986608)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert123355.Roots f) : Sat f 12259964327663040902936157515888567585941027815458668544 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32444
  rw [show get s56 32444 = 12259964327663040902936157515888567585941027815458668544 by decide +kernel] at h
  exact h
end Packed123355
open Q7.Orbit123355
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed123355.last (assign z) (Cert123355.linkRoots (h.model cut))
  have bit0 : assign z 10 = false := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 74 = true := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 66 = false := by
    have eq : assign z 66 = true ↔ Seen z 1 1 := cell (x:=1) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 72 = false := by
    have eq : assign z 72 = true ↔ Seen z 7 1 := cell (x:=7) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 8 = false := by
    have eq : assign z 8 = true ↔ Seen z 7 0 := cell (x:=7) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (12259964327663040902936157515888567585941027815458668544 : Nat).testBit i → i=16 ∨ i=20 ∨ i=132 ∨ i=144 ∨ i=149 ∨ i=183 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (12259964327663040902936157515888567585941027815458668544 : Nat) < 2^k := lt_of_lt_of_le (show (12259964327663040902936157515888567585941027815458668544 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (12259964327663040902936157515888567585941027815458668544 : Nat).testBit i.val → i.val=16 ∨ i.val=20 ∨ i.val=132 ∨ i.val=144 ∨ i.val=149 ∨ i.val=183 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
