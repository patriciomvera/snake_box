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
def a0 : List Nat := [1879216128,2952957953,5100441602,9395408899,17985343492,2953023493,5100507142,9395474439,17985409032,5100638217,17986326538,2555188035206958122131335024651,37316956172,39464439821,43759407118,52349341711,39464570896,52349472785,234555518615963271040208914,28589718409235,81366276542484,151735020720149,81367350284310,151736094461975,151742536912920,85764323119129,156133067296794,156141120360475,314497105629212,332089291673629,367273663762462,437642407940127,367275274375200,437644018552865,367277421858850,437646166036515,437650461003812,94561490014245,164930234191910,164938287255591,340886458568744,376070830657577,446439574835242,446440111706155,376074588753964,446443332931629,446447627898926,182532621045807,332092513292336,340888606314545,393665164447794,464033908625459,393665701318708,393666775060533,464041961689142,43223191607,43223060536,43222798393,51276451898,59866386491,41612447804,41612185661,40538443838,51276124223,59866058816,51275862081,59865796674,59867369539,268409573888082166671675460,354084893528133,354084893265990,354083819524167,424454711447624,424454711185481,494823455363146,424462765625422,424462765494351,420063645241424,420063644979281,560802207469650,420062571237459,560802207338580,560802207076437,217721826545750,499231704059993,560811335454811,490440980402268,490440980140125,560810798452830,490439906398303,560810798321760,560810798059617,27652165730,28725907555,30873391204,27114180709,27113132134,28725973095,30873456744,27651051625,27650003050,30873587819,3505984024444309669313946652780,62016098413,63089840238,65237323887,61478113392,61477064817,63089905778,65237389427,62014984308,62013935733,65237520502,65236209783,292594584795459331124433016,230924556079225,230924555030650,222119872073851,521231064535164,512433896722557,512433895673982,521229989744767,521229988696192,538822175789185,538822174740610,503629212717187,244119770468484,261711956512901,230925093015686,230925091967111,261713567125640,244119232549001,244119231500426,261711418593419,261711417544844,226518455521421,525629111111822,543221297156239,512434433659024,512434432610449,543222907768978,525628573192339,525628572143764,543220759236757,543220758188182,508027796164759,244120306421912,244120305373337,235315622416538,552019000922267,525629647065244,525629646016669,552017926131870,552017925083295,516824963059872,261714640212129,261714639163554,252909956206755,543224518774948,538825934344357,552021148668070,543223980855463,543223979806888,552020073877673,534419296850090,3763492479938578831914531950763,68996141228,67383496877,68995682478,68995158191,63626449072,63625400497,59330433202,309521907705524752691892403,565217435881652,565217435619509,565217434046646,565215825006775,565215824482488,565213676998841,391707462333522993746317500,278084522922517463984017598,282920816586871526075568319,35864398066821676568769,3062691850811052226,2911835669138786464642304774339,195416556520666202958245878791675121866,299849025210910239417864395,292591632992110981029728460,2396910654813924886359117566159,3909566533113974995,2149305720667533018003201462485,3228691500125908584104825393369,2911761924663645854868837699804,394127380098167098524766432,282919045699440449958613217,282919045699440449954386146,36602664210308137226468,394127380098164898964639973,23853292336130610137235170267435238,23854421418456275657709227801252075,2456343869352921047289408688366,3639077842228515055,3639216382842933488,301302427095281,1663975189744142149404938375412,262366273099693114425217270,23692162141631490053393275460751634,3565411190811532018876851425557,27423967107993678410942685085503769,19960287941298751254302441825538339,96914870565,35569610511186507862311,278083342348904531904106792,2278058739635701282138912624938,3882325049794409008070263050539,3010881754089642880998727749932,105504739629,281710119807759430652727598,1350395303961868101559635941053528597074277,144237952268736739834921761549349687657,1312273045042756751807949299283851659579755,103893209452,79197147501,11062438324074016377306001594361678706929602932,742378899988847124855914808734350719578533738426143108,318896762884485,318896762753414,384867997553031,455236741730696,384867460551049,455236204728714,384867460419979,455244794794380,336491096281485,402462331343246,472831075520911,472830538518928,402461793948049,472830538125714,472839128584595,345288263438740,345288263176597,481628242416022,481627705282967,411258960843160,481627705020825,9933263259,10470134172,11543875998,13691359648,44297195937,44834066850,45907808676,48055292326,415665598665127,415665598402984,415665597878697,424462228558250,415663987790251,18524246444,19061117357,20134859183,22282342833,52888179122,53425050035,54498791861,56646275510,204531982307767,486042933825976,486042933563833,486042931990970,494839563719099,486041322951100,486041321378237,486039173894590,248518890852799,521231599571392,530028230513089,530028229464514,521229988958659,521223546507716,266113223659973,547622565286342,547622564303303,547622563254728,538822176313801,538822175265226,538817880297931,279308974526924,270508584964557,560818315170254,560818314645967,560818313597392,552020074140113,552020073091538,552017926656467,552013630640596,3575315922117886213334668874199,287751354272524665667129816,164843014394825144326901064539485508063,11062389334712916107580946305974131678319481313,742375611565534398062911085249581712422181714707878383,2883038507632566725091133391536675898960691178138039712551927083180483396734423551]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 339948163610259073471158313901366034042472180114624139911625093681295413272260092616689992813180713372138664634745887594727397844552904768326927960505951210266532051232278409170888756830735168828300547004612545469724905140064556287218320294866059762710052127326726799550199559511374710952814494478283700945481894457326389311583501403356548295176868926535824743437969670246698634990552425910030195454903403291888253489592464593123179341223209979679068399613161224164273823255477863152066628661788540354428551497224365923862652220068397049705168620064213716651062352786144614791996573390699352992605154316891022873775625014427494435532261901635668032218418860422651379317717048665522946760411374963205024921084467123339098253247464677603329035747611328618845653081706028077226535096474337057335589356513886082568677015220671753741116955894178526074367235307801688944107236063470508703846678195966779830761136386387193071289962341854211551920811570412788769877427282766423114300418209681178726895698465722719495944181595178084731925925193141358208166084225277227423313700994040123671595766991412259970652189292165272936737658501071168855197478499524321067831423142658553104903942776983514247460167754219839068809707434327045195422420756509664272770971637070385463319258235527182051429718020865429381553090767655646844433606098244010341097419642297751686754555802419988460938740428603534249576921726489513870772179013702410158300268485265360186335723688821272542904930284926280129304754188117382313327175227587372968982343933395237918720600307667068054450370104724024152904227344282165132361110290428624987996245502209064597311550458036441660571396228578285282077877188619975948326913983938772769287120223356104839070480479373430961434699726199098183636200488282029348465347392026531889622690895467570771192836817706414858506946142286521388275689238900766051800533541244621120151198223632102173842906517163331065611166942660344395995791186108128058666013192711282500697523501488367928012282049488553634641777620188921575708375433137417113100933200429952920317175558068228387029096710211946220948582517822910314156037252660829700824135702962974385744853139026982646771405412439804135225016832697055607831752690249086511709867000077672556086620823430763264498588333489572657612734788830071669689932955343164543111291445263105644787666878761007353864409614876619530692742008798845850219390548197719247783878226396244744428030191572976445964061456772066303514105464925344687510740614816880339797163805166931621142223557992113021930794041444490078484055409548074024672795260784288408460641646201305166078503056263356892116511386851237717795681459984059472188496405140880764315551555618107601366926877293903111694676774307231546724265989536303931556162859008947325616229898612781209904697180764053890164016117605606219617575886997002449967686833636818097721658085400036058910954823245158364545661127080383225340029567497026629338036989097711289016129836062274383327014123129889789372855946265868810487347825922000274298156580106810839258333646538793586267394452327266533171790979410022214901495184820394776106996003247881446632336819965137119121530339120807772178734480963767880776608306433147709324311456246599468594246404491696553487051709270524825850504294043980929396226958345399835370130382308554927305818247587944318771884597441843697137676192087641732036141784500183510428957357573172596962065071403035793489833406965402264383372509510880343669188446981408689219506074364123778311611948025317558100353729020071828806696799020865142232627444028521312076677703368537787939087683894544031806842394281761702405124364211860926328314539770191234269342819417517726927737635925475600667684681979140388226962983052663243357611698629777794288555615214109453392363869472380986180678222944061174940452906047542782898722103365005800829202868013430470940777057564635264249554779829845143077805262744074556278230546240642942783768985593961000410393233252498200091216557692461125269260692041525608072362287731572738)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [742375611565474508366333000080012158491132971786441367,103895175832,235283010780315527776698346278472454810,104966951579,87250211484,3228787004822648014279708709533,3621331758918406814,278084965860554613538886304,2951383251211518346424563864225,2951383251211518346424563962530,360286017987654852763095721,29207848483590993992054695003427498,288963674725447205700965035,288964117447304974730203820,35273940118061768184494,195415907434041270216235591349547635377,16271741916422844245203497875145519803448913469348156962948882540965582532859903742652,25976132520603170509502,298636704595842725539156672,262366421232184416066540225,523421762294467,3765464539717800645,2307772928242624099794636083910,2911758293311394482908422017735,4341982469310321352,3704061686203349553956886614729,17217444018808348951567052540803645335059796694,4125387429094134536,87789048585,105505788683,9655417430976418862912368667661070,2535609512552756847206148739943,216682743832433363006815144208121402237,1246917560836128264562067793283277030396830,292591632992073584747287455,975887037007862754302722943498689242007482647678423974,1775128179374956497860957062638302279111594,288967659744606675315135406,3765460141133337519,276876040095007368611959730,1775128179374956497861400324928026592809907,10214748658369562743292459362576739581979497471]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 405094485618064568749639758627028900601601057439237013460713523905915927731587858921595737823281587905442726885313549803664255255598725673999544871892208647523026847839234434553561550322535537135244747757195723565187458576218577426737811509937419701658259911542643474719805166826962593658621634771384249909009688878627120238399271342332819189445825152573114712942037345158413578403588858991330612143701783154129061480425396166681050952797736700692117569246750701655032778339144140162442691807394102046732990066929960465566101702797628333427851494399070810430202415628939005249717813588483567779479649379980405740847307985113552454571490988049372501542889582411807876849077821488232156269130410879153214216144581932393488789563855027762888007258683723125007706991043232986893857822362214098860966259492117021732497143560348038227287003599446141178765230093883104317998662354693380879899571291247528296449593129958754729766651827503277591964990819927237436424198259976823502771873957105714507761133025361445972129279366972234755523109351037424898347002644573039553759285810057087885509582399227592992219820577917081283668159540298214852919266735607631135347412254598007811735864386774988635709919604595766424682043599905540432392153324820184542357241304153496164189582510588927805234022405410936202100308335801231909251811061322509258228405322896553731826012870003833395981439694738494555381163806031251716535170177641394107353782693139972293508014931075353990474165503547861527991729321941433216974762279893755969510157082597124757522919563614862945444135234926164007708613492003677717639396317657598244279108908460087602425179021944854986617443063582326248919170927309712325213841333200576610998934611979031841996499105088891745052412254433550458638393168081727118497054887296194183966350888367235102408835067513040547196913530641560456201230049323848124688393508942334565781429952680137691528804221340897817800733732595985626556891498906655157258456742729537461314783053869415001779459099932968550343345317371816983685528145236514068681321621063246512444981814682620123572591943117358048972054472102705088518973579180601975650464692076579303392626600892726057452984711648665606709931003495337863332020687480207500445153457389989211259709625380619942014676565440015561343082976273101777447090002389393671023453601465706452445679271821226682820449480685806449941086824031685769405892333340696989331883491582731057115525326721012644146843385576707592711531800502859279218186333895286147805964674371646637505270933939261528789060273813242749708596083189024816035674195586333290027513039762195742960152248575098956021966225455323522458672892410542461171635270504902529803871749837069499943020751883194705479485616439264832621284496300050660545695853066088460833956048160403759812634605972271695919349505199620706045748045268395139433329057078093)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [33796921365341534590129,30344317139579113318581085848409269,276875301000062981915251899,4125457806428247309,276876040094976568594076948,152211616313003938545174291172274214213,108191323462,96913888583,10214737758701295420823106216550375314038068573,29207848475128070496804152081126750,3909592908510598495,2436542868483224438378930083174,13158686551458011154482321393511439658733671794,239270694708249153509801625842879829363,503629208491380,503578741609847,16227878910976850162965448258753915,152211453717002581467115408597759202739,296878340314567,2432069154112705993,296886931232203,296900086699469,103894128078,1246916228849685147378609427312016770995694,3228824491116498031771882952187,7945247142636246912619401745006105749303769837901768168959]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 91779780137614047762548992046677191153419589981223303507972381994147899844114471910476852418140312747790666560519561315894462868425623206432641589289631156226996582874345473629158953688581377391839685981083619066179328122315456716900183051708274089698283875087923825210596783899687667543258250013043264529846326082801593450130544768874816676855807289863003616364704820573335603028088927593691367722146365492484946247729303688441906095591412701101435893288184701624669481055248894985360168728946352528212281325971632193135637175642022511389709256967712713749374189243162251525401413920150108784580592752881108754759958422484200752103025645485933191491344380520505036300727891501886980650906996649900250551507224209651481118330763194968567805525495272423319081967853622438559930344432171619961191117314543810327457906851604137155081292685027089154244049328271941054283003289555295994952852868354946928467165188938700670883939105314628537554150730835776668485877519080581241498084708577407477871845718524226226526104822210023864539503040512349440420232949248939772028878552720043671264653202936185236759781946361211527207476824086772696544562793214646703308502409693049337224285131779557464625070650567427467231973080727606010192088951327087191431396741132036503551931562187903119918114637344825262512149137455721412581308055977868712254918346922735744686258534641503382479427841316578500141245898212886891497013706286674126901397167480607587046517748904900984657845372969832407035297732980678666906431345410667186101233317290103823679485443481305124691261589555014118546072506557086842244979284346692416802270808406218920059890871028450700151755531199551481613078204669399608582883853650295665427750525730587173668224130403023297064434824641931126879149328314347058119946795193168535208402942395729804734106944207743608283857669599520599120720511461979278953457249783996631183969505136138663155040427964014406163043070280199377640286524707444142960492410764693404816653474536062702106639106895308940785037762951517765825959464319170909717613062175035823857870144268787225714651783269388751836279165362147994064352003620651675088781289932398204539228463284639348824921264959431529451926503246760024488890491240713606563865560861764386090119414484447434950845440997527622658019388565416219682451080293510916605831985048482927990546864563346479966887450698860475206384298444056996100989604507279697119861076261506850595004740721567731846135358837350468703252409493878790738365299002156202064689764872864126898476155225337124369026639332178366164970450960473698833652202367401566163519695270819237766450128516966627836629208895671843573037872713741292048755606782468446264117163158307654727891021502332249375522685234768725072481237834893127304953421277729557936424945993758321951280)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [18580499721313791682997486401099344,18580678042713053513882076243433041,2188861027780374527456269248100428677322354,282916093679888522831795875,18986177654174898413886102357579428,36306507388855184987839,2612397882931156832,3837500130100778849,119122598256459178246598656560159404774934265927525,1246916230228928626597438344466513493759920,27425046475634084926445450285881269,653408613109380718850742864530307547273144,83679800649069527945171781986486930206726536959934,87787083711,2099730085343483331687061034947,1324195740098202668027890420900964028208061154960856001352955990789001113590090241636675786751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 773620971513494700790832412561125965193874741142103283463174209082279139332401492520200464519149045243688903526061948829987606178105459450209082991215468963945016143450007845023062988955708444880443671747060541997756700689661379298709739014145530749634398767559312112425500356099238419190944387222360221842757823486650130425744720804022976977306298987444428807348600521954790913659516002467343564587308349479473639801920731295167637758552231019869870605130529882257704405659464260585062071426618646938603944412306234127745047539329094231976763073046070446922528388611112303609638845068614438234887369914597231121449937210024865304934279746894638212008041286951112085474899887130688881879015379757112105132104982220108186462629056287921291767855422082835308823656003244507914250233015001687170676424401680457228235263927693078351283518830567747309578521328751447210490160166807266912734398826900651106735644174956591752984437751271727270405830734196524129045849239429894938237696227216540641680679407722630913812866517969793504806607977781084426779920294025159903886206379171935386408745442277168418833390757779628644608024085750137471215197925573198982642391999543178983811680443853011575221403227248074937258103325882180177148104319362865551155628564802506201682855643970499683372883405763004915353918943336240187914667422238871705102373720935952951055429030963858562952826353066792775376298398942013898110303024161915437932791679203991415549125417726435293643985120734447846167280210132390754172844368444935376679796542672667684487037743465426316940726245330115986854208061204809200896528627935572807928065644802777691820658589959093800205193529788210129973102645596438032959920806944031845217503121284561368418295908059849416422782221620317688558026023172988186831814617409351609602230175647310317838101414993501550397798925622142399038708847846541258281795017223338990613162112056555246985052255742866047013120730366607278858128882793370387332260336950949193165879029485630247335231616555716256247122637304624467015826886345508702787378317761615856157249397447205564917032413370589360537507484453686773765876555279541778990821146362289942976008542732371920883006211575419963202310539398680863473024535496280724699803939850347122039715604319347861189130397834635982909242496256486506438786121988283036810288870407373893377179504979787963754671822779047248617989677580318825785150326596113169987398614513811514414955126974126317947637938209554696992807530511309623416605011446581004555541595347854207432584246439728895258482639785287056662298752686787074213765944671475368844685652877674054015556837116104238541157829015960034410569318214917804808083387736120487745217912485915636213400372150149718877510627775400017248287603493637381119273719553664767996987564)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3188867431326423090,1622619200248804019963447651760407800092741,96914806873,79097585371516003404537866698260355165,10214819437101882298489231047674038945801836757,3152886988929308908,48615319882649660588275535291269046835811063408000709378087161,10214737746736620747132609057412414547100703048,9655466961873960432356486201776459,28721070655522091056882353834105194,71112722287342327580050183888689711928296398821235968472029562,83679890031719413911716346885418817670445605067219,15740754399247557053280957216496088,664557956662821254756223303800290781334469414423239133,706469805116455098881866289139377307887803881156155874,5444058785731890462588211404521718440623499496745112574435,373862678501860,26774177241236719932555139135904230,3062546712590981607,3208998097785976035963387910632,35781645956501757101854502235969399111552152574377049313745164201892125167,3565547801495147742045427472881,3882460451552205092419603274226,26726662625503520593842983828720671028352099730005942173144624917138381311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 401202960288290404209094009691226955148565636785845816650554645103147227423038959471859527328052540632443288491290487811061638732520777292173351503015822749755219275046151307704867972953211030232340097154636948224523829296764961360782359846902943535200560388935374678050573588230483796745289980784087395158628765181040575605526134396753383782172738026861397345104600566369398221934925495236291472133372037187411690167771257851480279801733881452903575796158925281447748183035955095330471343983471632899599344076991764807851796784599763153398384097493411699286974141667622378298338312303501647445394950397003151357354028911073418137911515660447065467617651655397249575546654028141264523833365650324585975563645336528929445911608943441448953141666923158677354790391477458161951572740328962063901786639678826449369850954374260355371559231525898159595038306363311148502729435006231823152209526546951177676857949058776113057778286581103306920684303623625045005723270310481805373139813372793667559446050438532503186418393125109701640518270675655364472266354741956188424906655120646093581066573529801756230306944253659613166368539261287069156859958809350345122914899879914330473536332013955466135573249075207193778325467541994559289969776989465621782212002417175551869659337905716868655523063016299951312048856280135453767401030983807109974157460654506163785013624219098967911965641568158983068480912757345184435258912279399277114207565381824552871490057848849772071599882289398942537648421212682805048909724655220157756138214544262814645914100745282372617334414250411344075684363607979178098343164331413952392529361445782083666535341841685668405909964509215229339614483606406221432524320768726836463652518170430905537867249400797487190033131100950636749471727806452662406217490506407489321412851368708749525185200070698063142433495728966347772087527911197085079803977209414193851956821508352306395484989282418723211157537068233779163222799551658705213817613263299585823400659885221370392066221970709376346945540323435006482034920794579766715116764033119526287426492738634766663846362489253752228649576434389418591502879669891587891504143605314980763619912886993594072561159712474192417089875085495597835121997719046661318273120569609407580528373585030918329709399856698514480268699702718311779050797902271170341892891617641163757872811013607551655011436787691095749457179609935751026331067915131242329166689660326018378691078637836114511616043597581665434774354863304498092193574098525867199878111023524087973927701347222625761186793073201028664582883436290403757792607450686332485549610848091634464168033257154082714133636445619256331632264848149479887323179581108397855291093962035550867035738085434178941512984829733799727549924974950899018756399119304498130753012484768164545366210418135232762670344556780441)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1214270393329432000420995627227463173675731,118390286195049105831721116607815130152082954394324,1246916228849685143749912606375533095689022,28721021134292413909112796619021119,235283010780315527777004643835865799488,129353109641531644881723706984775426123677290502996,3747381948401883990,394139483107977440411196259,15984460230769244632283489151196006,10214737746736620697599282300450864051163110326,1155441646112151270344450630082615283735150482939878394,2612397882932206587,16227581750963988775509293922786303]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 663385810614571398302525774855102551078898204139723386581201773191325651975191087487954744525200320214917104170804499903116204120386558336807288517780448703498085957092839027868514587767648883157852768008084972192705411371182410738404991304934409351764714706762095882561536789953013145877108191479503457270088077878701838277828134312328996279014723784426233175051804964606219185521770190267767489205329643305514613727496074354353078009303007750654239035117591256722847367703332551696726315643126396308027683196472922934620278600697353657866996218308826171257526359079042281183602348827402789457352214228596077538114092769831088560158540442430325218890470109232217480983512965266729959233696475297117758504974092157588010779504074406830345416966109267492227648058400126515477677465047842480626725406462602950213940596225679293761289570417199273700507230608208386969458618374053957575443683987538992923433536406316918384255799134395828744315761544546291401428825153857024155546768316867549943516382304256299946106140812569548262005949734634241628951909898408146055457240806818853210002777626608021514741712960170561544860449412263220213628771439322257541480009476224210264051928520743630036417697789626415989898733492575957845072608620091618362399566438335108551519313497095502838214777169948647633884767466071838294973479148490334140895320525319251756018141063423907587390578426818603096910616344072104931526037038591882822739447021212897738486761365205417511740804605392743341770163786663729753680166963612525818819817416409265053273048721217487635465609515385101252423147412643117843343008401660490857452181230839324784985094637894544312256889126226550172810007785037280595496586039654929111938420718328173643649369264281981281925482270855747712401769572774799026348864947359867130813950775740333538382908680827235106417696780315291053661881653461814498596087560630789598039287950390636457224610166665810184380408931890082345999551357320176690710336028356977667395413193758132121811658810820222697778214934795875973737577205265611464059276392713693823084853373821219379821453763684205022777427361151987405822878255515952886524644136362040044864167950312652213207709059685960032521115153384471069062130081186825004113523699975471872110830862014367068163339308442904337645241424591109112217790651662257447852008205227491867840413118283299514970063736898641298760104135076425119460053954563536850823095658906518425895563356546436782186522269937889264077159675600063751807220962892854272668568447984194442496234526376632039693808511087049519574335845121875456397918701800870978676764233137530423068110850392251333079342257918699713971250911042705495000639216158818693007404428828084657625599288804276226651961694570988985611701507810354870618803466216292796)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3262532052951742454543773930484830172086726989136954745672691967237147,152211453717002581024159227314302360769,2149302093890074174115677347036,299845630631632324575075549,1246934841936244937841402330077074404056303,152874769769426169634423471152355777787,9655466961876912379826626006097216,8827859819950622829693691082944847713573735530556314623322,2129507143257447935555544751451,1059660674808033228660430461117703352070162400529620428,1650197596298147460520191006694703767519840096979612898537717779786471072792110456897301650943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 190761799750557596545836235546525427905836401341206313859243496481828149470269506393134245604654521796463167828924060799099684252508690497644444957563033623904304384133044726573208177268981377778210038771063122960946981379879252676901361214200201074743533561822588494124508860153055522623139095624743084187880193993034086114821583163593163021926733533030414190182017343588127128097560874291741721960323513554474649658644946242452598031457904373691609296237451793810600105388369288398514628369888219803158739915809769740089646559397562848096668928650673979506220952475889525336229792686472549820832031320098781310626362046075516245463230059766160236125194080986293328637159121951253266191990910759978894203954259409532077251338228604113989601579487679333774084673328704127410169416061607326234596372706344599146026597254697996318164001319631250302799481803935171932396546250985638934281202054459415844439882206731142634847328111615091939042606245315889509539550830091947774007397474959518715963608180985345285360603163020032175312257857166431056371689901565279780005538511338411650737482728685359486598181586408486308330040410940764985897798496686218753021571973783204534591593184264605300899961384861076009618521661405481704377310545623208893401766592965962846140087272872380940743894084807277263280430140683905439808968258319024980830121578375674718253684974834448519811268846197445522711718861879289182400503679093559450443789745227309836970037130028200122289864822812782955141895978866728128180460435994484340719145648082974820858077236686748448791577082336018117359690343243491172012970946173674221165381513899293470899260644545530170167321806453299818531746539315711885991195902725849845874184375167262286027842788411830144576976780129507163623508681780841702776427732075416197779520439849412476574052175359158275761498376130301516158786997827921616305919439782494284376747652865453911903241090745015932367812533170207430474888878795570378726531397731425088787028673821048490966739480137806461818372935905606544368933727478329028406467765430382155421116406860669124796872299663121422617855426982959549734398040358645557100738059779951577497283621871955016282747972758088501842817387028766096279607606082520545050523306727549195411161624460620409628918277224795603716399177799503171484230076101627352787048653288182172289768668630599961600801474616549693149365247163828489918888819455476997729295934948035780430972045346396963200682175658480144391339665714829552962149684313212287149162182322491171196602339924447000679066691238896677772600617038374084113879109279628172304842130380430491022109020061266780594841322278074400312982252222999280464223221671823737590993853463777826724178624203072873365526651542700669831381419520886657435339779711441204)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [292591632974065796194672164,33797569756140768763436,10214813992585471936595077766100062821885157126,3693384939876982535,5836428531488941908024138256790843435565496883280611516178,107654258535,106044039016,3515885127644895307198478360426,46003922967074035792161748776788030911207990567606254855266220,81882488753,685505659764451420590753557847915120478569038902468591,604411276397578976568728235540548854816755,2101662996175865296840846455715224156708862,235282605151941375999992939701905465343]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1231559224678418478306707321976919758534415124917645807154191627452058920890550887210749932463964315486705054626009049627438369344476807154566702204702161753441428077818085397292463607826207241542818182833300255436070075371269268064698753716686804848157923643322525082961744989702841325638258304090076667976921558356837417520609961311789303442935752634409049662726900542307552359846066884197613694425906065561793222721907406862233061400256760433582446794670331170706492168849772457147093348602874446070594798459950847500864526104084042593778474911592975453479821163084059961751711302485910591522029358431776179979039587797407298715679556769484378722397806295913942638676595751601362641538582151292002713148225865129855340237414254787324421211929671422259599675038812336212688234906861582879402293843796329082206634195973805058570326881094475919836656114079811524953310958332264611563498563631716783090611476143067971113102241638889944868121433685759522708668181990313161879742235707554584972638211896443161538921690167955696493911434449284446825832665165173037962330827176916163257353302311524532353202132028797873763477563963292811703968219018283484872345354344967597566692869871290896397460879029226413351716917463668998719443365999490930429727127962504735961314901826199226869808091277344257652088515765082362773057029553120537118491386838596586664755263534196263685985139841674415661553706514277482094296088908003302444731708761866525307316605591841407510300025604569484860177517935125453733298503597103377136786100384027996221842161671389646320638137151772616184117547338643557213437046082661455359984598500187233963708041070936786383295660479352247821390512738541760070002725360308777162927011944398297245278291225305641842403413630932660103602336085972446964966099815142625040194479531177328070034602139897276084618716191730642272695320682092737821281323610117172892189167241754156197259818602795083347602641834589054332551945431306004931819557194495865028121399369141444316307588230705887907469168869333472051719351746306038334691703291968198661083535553889321717691975155493876692650494757861203877657674425442214566518498585979388783977735861393054023753704778748794789986736259312999726533215859104987460899867622207261715482809782099032556906937856211277258755374930596258144218285705044201707327023240128200658420082091355192142609104699208033026146625389232527465949997231716335353523718264901573839161731186716178523020710266939981376662688434875465085286859196991910816197076201033090146325731467385983999267145926617894790774888742805840292392457553537167503671971274459807403572352930734956353565512062597453752495664180709638716672089833690462219803946882678917458533101266706581184182282498073461524714494985358097907310079207158717805)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [282914322756406653020872843,282914322576209866403422348,2317619619892214603513534324878,83679890107965261302582221416981826151124671406342,2367219438898717858919283368199,19392261632577077708887936091857163,104967938323,103895572756,544502301713089836208141569729043363930393,544505626892539032587646281418657488838939,83679890107965261302582221416981141603981311091167,3852592724201769602497705615841,3238672393758736232061908230632,394124871142814690421449193,2149305720667551032401710948842,7977509652702362772117565393082918102281731647623720866405188744147589203818545057477951572025855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 308458724854006516150757759866987667322873966707092842563405269265963038083235457610946142060447793315161872697321820805200724159634548381919328034189923265793069377716553934863556336867500585987574695272605661889206407054838909898791134326554083684193074949782198639989987983427863176940478774527414791252451220531783751086790831487189363635771507471021812897567457072861675771412264871336851181180033783656218915389189912104220682680173731390920746938086195186842172179788519181004649890219684596392529621416921836190380533884989530478858413310449776944040356647835817134053388506373934501416761629114858100144368102173957993555864581524387839649373322446635368980894479107956451735705224813101714628996489555889086234729169043214212240379047629000327270421062238990746356998468626434541913717731192744263283763716539372158452594752367938771938155019602698906844166885376442256714688848976528248694255301975225485564881448128092407308787854186265833871342291314175364868611172543654014852775632018479491434711316539409106154457089059313186572499365905486936765915268880915458101554010115521454900662913195068703821646609596688436128624263133538598117763340344650758094520547352054292387772014701697400891794620100955117512151180535494677859728602104601275741879371276093075974816101350401159753504512584207031950858027199262946873628842961907998810583603244722148326461587481631029580132787002285319410664108450883902465859970348596111902409573561676921461623039249800392754681582512626888854315019565303597596769950716235567245172867630780043200831384074186111665061569287185844400741695826746527773018464066981731981201557717326318493106922294918733995614006921190358837107498931598962550098405721693391460365132729416618321136752581192330559831661930080756086392713978165105121633783534206652344310906929513394953615045937620867833241070660390421511266480552320417127680121306642140852105451002819302263384166620411482372365947812919532327291062774479846771210948263320886652217421131044892329052225414253592285838962631622586093590248229176540093469875003362123589194557989666835722478986563907570336249939176654453410380940032928808494825033493083371349854813071913293882752051561011918731002547222419461096136086628051453977563936765843402914897570108859542323139609680425274452193576409719974821371616740326706194008611361931459640629196689538972455959107028139552117513283965379863851593973442131584773131214170034625446148858621164546688078901086296350130442425478604417415564137195657969249070121954943891698911525220422904179884828748035415199405315355145311380032402769849328368825762898056714904342160081212328083326108574826302703279164113450823865030172370236313622339782096759432028432925115530463332027196916560325385131265140)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [79198069264,176132364908463227563160824933768045214,3621327318456443701,109799777078,1246925536204102974056862259900363515110234,3842652930504078980343488717659,1059660674941837687888237590587529467739516305936786274,77945175886810151898124341920888479223832015268760923825972070,1980927738928345627981630284647,8827859821046659669582844062476464534221845587825762247537,33797624074213398029259,108727018444,3575291738435648902801964278734,104432116687,83679131621266396754733300051636083483565692756947,685499447579480820839132962896150432439732650371458045,2317648639425466514111215346687]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2770600042268427482937765013439044013429935733679647331952427747939461863995200586772650800879437058809275655306776972941539528057255273588074111323654455118235092509322831576202533712076984851283153051395973748459324988643901294014114894430781923801223421837681007054193537763314408644921494183460894373118328126146327935207008055793148142513550291306326797869427151482110481455600570998356747613652299359349578013544901402626278669151162718868105610485859048660413883951877960248979738924025146994252877877468260240614808396119110046262352743227437753912626989376469105420352489832436736903238325374962808380907681622458289510152287870632403469094091192412435054032848251587238758105894561603382419798776914827587960081155875983186885710297795310827803179156549525591423138814160985297508832647053503510242653518676323167295332139174464015177579520703947262992297421231793825816226113498242360024449022803102567003234587095101631007717816633183484103011215622213552997227441612375710899593015348073716730777237070165075743114725392239990172291985122520073423456232318595921495773121809741910445612995623777922133175373675841695823452368283928987403686568460889498259440141725655643381014671324197550895615881189219322170483753765976136728030039147579278008122015057442836045422152297205561721340158167526710453920769349838796043990983713088806851338837243399172009531464165989158206983764771139953467052628800851344301949360023272386249159573812363594052200654672823520914447088499976819699939061032801767383985260142814843812579945873511901553032459412373275645482164045150022158260721739824295113273513952353337693899307916446728671650958980293307311941423370182359453252032577187241860188851858130347789057180723765022228557835696650405204641227213872711259260769836254523297791878688496089101643445258498797447369529451031054828421069112486961371692523135873780567711559495374731894822834166184483434896467152575771704719132329700823546353136858746411341920136225174904873013997527055304616029661817078721053991009175797108359462044287256901007855114671017541849304463446463592483490162298059879122804663051346367119100322131793518258281157126403459140305802050952682638580862511688305059014804883527701809083936370361917020559735987983076748162882241871936406176473903439735445738285711727562138519375315763290509255235009686156589847452621336958689280624897045074932031873930185854691804544042182887623163222666816151026378663496911966391855674484794473915502585265070279537703365577725544230707240040486082230686406740601473675036808322985613174593381216197721441263429799949605814874807390661540424107857079978946956798870858818246916798200690475284120175283130485958356401755329866054269174183104271202419010448894102465433423410324557154041656314368782125533092)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3218772259791005426656183919717,3268295905991518710798022419607,3327874188676524754552574452888,1246916228849685143749912065899592782718147,2169121224514580104352316728519,47008578027754012797624073559967078289211125123052008733058265,194086679101496768810351018785808458975,14585934286039845635430874549023832318566475165,19671345783383721102588269266504309140822975760675380801975707332954727368398188193187,23692221570006929876630333915538857,276876038923869125825766829,87251133871,3218765002398516369631733753264,109265069489,975852325095417571709088334713264757169849264557794815]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10854280257126224354988050135832667392374546075876178833468136977202751850219317810803895832777323123600523686509875313602257159323725526935236217744626860834151617071638719359860284886364416665493433551924073917963646838624955920439881377596644080125836116947909066723271775294295464750280431962108700227364780622715895749082681342749233995136836850589737724203632526935410681227127188663634310605530122224143300918711318978605146587467755951247848170086495156050390777803429390469609806876136848130150211743805709885950277870996060704808182456318857381277268103672231358021262636996784061982476170329072820422072532281694170500103228422628276038307916417978123522688164038465474195687697229195924528430107527347710069254944862561807313345783316331916952056476534759802832273595036028792379108760249830412258462149769696291568295840889014268648001552704532325680379760678108955577195898863766151471582749127658407123347850931586028427492935104714020614735084841921334551990861851588416308678857419694801486817310137998655113719871035374235607682628464406240193469322675262059636439407604664478722639950845685925348339351923626335752808177649736237277415365331027051277840109506528744359832664889441702697197636255123221146105628059501463813098223388006637695968861704303053475054768221069086828220919686437106003312949251563470360577730713388238350065060318226389918087154567001830015121498454521939136336153993645040092412221430542139298466803838109368968644491380825237996850527595873706261754402776011743445595124022922938798593718467250145416530472960025174519629187288612899390060974625653943320426041702834067475931529880840291421442947990402872968770593730776479267970499956689424389760485001155630493439284515691735589962144967523648898553830894147972036484971236379965583034573492559038465587908482283467212667183437225959974435717270882564106390337979085921804288276604915607690939840033766718644525702717296522074341866125385966354961056615444761107927234578501844798375834342082632431143294366115574501235472189076145460387926461959832932040816213310617109702145009370913804971028596996923848698138805076291038494937949747708521813400455026288097342245578059589513396772160797423111221396209035730562680328128133421055344906249940032469059457184138619771423985334543031978695258787805675245517968475986471705657565077345601513098827627836062624252300971427888248319593739453562863171802149474133138586253878347158311253109449091893850955213774206884744686576993516143499693113529747287190893941347028704097384206943178296467210357575579068905180026848888373106041137965303894906074332321610332657597937738469288056087341521637438737227912387090184213142838171128623597659680958259286659640857282522684574307963478368178873419948618024308905615080)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1246926200818100866514798711803893655283234,4287675363072976426,17306331175687416430172601209922028371259303470,1246916228849685149796461066508285208176224,3188933410080269924,77542730297808230505827560831461531004134197147967154935047868,118390286195051099673714793982805239619575246628546,1246933512870488622714114187519827143829194,141045122740178868227353185644144489031689562498857,685511871458707639939879371269367580166284551992289094,18661966139872606074480217139226443,26123274044024123729785,609855792564373712666781675319540739909509,1161406032866339162568155663858341831815746864233523085,3260969009052133262,2258202126407666979458011932562,435231005953420813896263572,7538561221256294361760101770124171024791709599,3211617680006087880330214391541855466402555810,288958951854499596549302179,2367151733444378655951876859812,199496669756871295999649706,16552120111662305243595671039289343]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 202651931254908797712717824843092212025847100642135527924085883694310184971004080754202572780649497315829976988768054315737116966313572623772919858005476061208152710745264542535867313036677517840002493740597114072546691169915033049326666120948611639731015408583773367390429614605712335235378912546983725283923308941040753207961882558025381035791447841916317283779521050794080084779657112083067049833161324061217816681968801953991453826017711289535587380491096487171313272838221454638749585223525463257983886948911376576559138353492488537085181090658860118260067668797896939740869661479907533865871156522511390415403771711618431849370360272151744689637168204158788300633336869648126740876105187539402070124823454765122186785413425217808922785862380019870254063993222091501736270471856802445855670529753877425837626092469819248712132449254980776303511257715589548139784236025886999184253825089856732614352955282104122802130917535698997338537104458736379156143566381418889835926755789495321413401037956268715633671174413458192156133750176816945359582314023046160519318464601773057215568940403583036903062005404831219092505783266208883349477860970439369358073626929093639529295470488208216258165411064013209264847976311653190893688878972718431157919810466155608898520436604975548983042241356031101085480627280244015001068915990138403099174635108785992488152612952262243350212106156591660074224123905898686483982210291051129458070338490874517673898245583075755342421237885443998102734044937724989830028367498766902208720727793624368936303735911470906651362056483686408297409254827972541886404906799907709839362935601898621488924134536438015933568180215031343295743054032648109457390805344578379987816270605864951990127337918663420517927388445773407082519535851486323947335416424585961861511096133235229878073019969395987596130824772873347092993995348017544272932786280247502694801624674671124434155251014036746407656369043834108104499882828190390729921625961562597955100586629276220033395731508198456648174981578588937233330977695479579012024154193085166006074320194847393448226391312469172284205609270884155225312853612572210772251059538529007692394333735962491582103240183712389500458106196511283918282748942562181503037798271038946879462111134685468669782917007949416735426109775118352573554890971265118204304995490168353550484826398351734169092538603922134445619248998157873563717706611249972351864071833516714758948603952488727782088084053711287219263513069202679135445896762569134060798666718472481169398936799474105637054709449720134204714619130772474579309869781736910701776416926038471529916164867409348862491397600525978618589367458736522715167748007697175600177324035747018128784344275897470684745544795481362637509073793433638750951028)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [108189165568,1812524368861520363492468762820,1600809892070252005005818483950080619620558,66871238458210399780508872678458204165918163118310,96915925223,3575294156582436041637713094888,15740863357315598402329428573169960,3639086640470862121,246649647148736427540621611,192706698997748176430219248075603420429696741703675870878841829608795960158518,2123397862961788537452683567378843648207162,37887217126206441812831572287729871171,1663993327320821089229205776711,682506291601806266103794071301022999613222315874232729,17201503903850687904265241064810907,301058098658525053990742428,1285060425142518177196685589749985197697438,4866668632933335279268282183278807419795081727003578627984636338416061,213517286617911193555202930438140788660050126983213756882057060665919059175882,66719024511525050350643567868253294486421296778578657027012098642482164656645959675091557722750102012,609828541199672643917543362650775526517247]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8248783398615056486226698825236098735803720808002270022273639896584282814452896950165349594155371741470207805757674327234141721532581940844680744855239300109902148091779584990278284615117304068868783808036042502604510548533182087216030741872028196170392309812167642505829062099788238743663074143539818622663157028931044933259998058558973906956117159627695895767034825981584173066948488510575754824440587895862501010854992423209206174442151123098969679360354130575709655766571494810481496770124459920297948969544038239542168853863630512045029594824799468188943744972618960092043851013492398792613246388767391540829502785145397940060895097045792605122791995689108837004422837823962037223878012807047052032079732332720452032799778706457756726213334691584690266543590642220694268587781917415575107581523558282140403355677675795558141901737682749928134158860539113713908126519242065644482222237205734690280819162916310906070819154276048401846103546343395406923068876223433059065231929095762210661890171514297622778977135499710321058769728117028034588831543888494653654336901403436915056259712893720451824265780173974093281284373391458305260878879130662084877541598708418778781361042916149566169429451503192582288372416580731752200521385506011286122639322885358769621026719083808707322219134664642741630502601809149568440717846569803546261912543740576355432180375725221096968787815117439744671280919341959709080198921740414696886689269491542126093786927172571037911252468591133310165426679726526902236207605593190425199715551854603305164879488598276546795497126186447857345217305068170174835681422790364533540271454291675685656107626370814977170188523091968521522975586190081862845719256169314737473967520118477137336222464746160842403140741804665030439440275978615647825927694168158477787538685158402508435799079636568475923643538788330156223837179031415237895591972124880282778050643910996770320202323337921002629697647748918165897437641967417486892168390958851959248219958230274453457452048617675395575843318594171032771499653476397073302460327919286496424216314153900521747543592737193710527849695312046397502197677003600171473468680731188557285283090201235035760714402924898757602453790771524519021460960138452108496282524636987671905484950178889279727739737210821755260594456800659901902868280060258969149088512231047989291866905535420322338107031140806131611946502588022468992342614964469714539067489303292157316523443519059147024624758832700098570515110000291737696335000417901497033135672789433302450776042167743672043082376752104927539048413810593465620403481587881461403012024407317265646760604368675820175124361125799289040284325295635842848530326892067008792523318196269770033048756464294828400569422482104679807398279828034113520513336251819212806190)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [282919045699420644520045127,2258264998077729777039077157522,8162971187150130138254581799890170781416729316,2278051486080783541588917070576,15740843550275412486029811476146944,83679131621266396754357004966795349117222242134961,74445287366438788073227895163492445109,69791042022270743177541075179040615351,613663718610775886235911360550923272887287052681522144,15077100502267663329229935182757747435317308386,508027794303973,1980944667726472660983952550887,31316892232347226367187710040517610,3206688293241662443,20203478807906543797612513539501037,25180320911855396589264893028339139517770153987434463040011489342107331580,241810549579276559158782975]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6755935695480471752112265035461798657567816944931620094830125551780688657470254789684121811000681092581113425948877080216974779080725171912538182041893957302373944292002224390045258001775334377870537232705797106849676119148580464746481514756162202530557828533956255157732168117008296617795555572025699633416115985391794987919200895662907401645873398174101883123276787356364959777348042058531884510780692299292147094085359133975103007709194470677820440337833531139444038989076528839953787731558747851946852525926715189463718219417248396319209928744155437736315881491496263253747372232190924848405693972768829148599764743129263805214699920620105990581628988276232513344327979494472209849329841459349011445034662954789486917175333334148142272738490643391016947751655931121899674505755837444274771854044346202950298455930195409564013150919725127286847640415712195922597893813956019168255454301952705424856892361758913889568780684058352969725531842286341639516188089004675183941253140130544561691245811284514688549133048346667662803068233227284247051908835419672997436642701643161524645851676992086555859807263699878402026115885031315654402280359365787986576236671129494399887953440322911596220559435458304791730110987407463349269204247753844024481445912595924342712211840518978139905952022089389568739067896153154466714538705639981455316040070662746343188437823175636815631246046342465523804130104516827174801403200635648804690555959608281432887469889323640035556856940508888821248673902390153867498642151045484302135577565412998597933166280754881773132991671038984112881057372186149900575531201593295666963624068246905900640985602752974729558948140705187300327309697696054584495736679116345439905818955095225977941616399174455029822538824893416157345971023626160830173189984098485151621302092962870971321430180716221332794076723925874518719329184749634725195164650876753802351471826686429314570231592439202723141151121320310712096948782182142328877909687887649685530711844541863352199699274576630822796888285604213911103362078285944634142546396775141586001912176379535977086815610368903429159475371678965271886539002049477393647101682783474707074848867812456030644496542040787767334944727834497937730195709518781250399294729261250313983638040880594689786802203471251851456357151366476375216928035305805612550162170589029503550150400629394641693307034053575483873749558454452749977800714488739909627383891392423107911182163500979354073122786650180670782770327029337909510953729277302783346150094981756817964679514713396476473340015103777154186713886521976601732564892826362131103539316758037397220730990305503146365406009784600907099554566173462530558473379171060332435563209975560799953978105989161378996258469955540769687663151341756490599936066753316675381645920923303283197)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [88862862423,601696213122514143646119429143189712140210154934283364,2446452440215818051571854421093,2020563584686955345891461147753,203123447143657589485972588,246649499088395080793566319,2367224269879125369826830527607,2446452440215818088959276297336,2446458484549317859571072052347,238183772210709203681160417,238184510080472146426080483,121636451366613614500306631103344717039,2961280731619646329477166083314,16227878910979654500438817869278454,1951173652671187286876158668029,67797605765930421348157676789390552461,88861814158,121636451366613614499712048200392289771,1782847661236416152317984910841,5027172099360547035222611579656908627115948766067834400255]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 21801701411969555633931453224721578973524741063394619293120503745724178715063157241409964508400292669796202004495709835557552666472573884745447792800667615020565396825847775929638778406091751900858002416467363369918792370860567759352242748574240476509355505831888219396745086838616054660697541631337845823204808938017521092361009939595096880755858817092542787291797802610534600755178417899784085983285192920556738211460532366927453373919292312466518803879303328401773751348524292714596887443309632209499513000274050365192061429483704083763313608884573517249160205880859270984879781498229543349972723148159341226983374591234523282700520031660322813621603680262521140006299519343800207448758983161063076267660291934560646185859595886785688979821525773619931427514325287638778684302658683574430392482609034898046053621193112395894974414634665735393745842235752790840532709611450952669318517274037128883371790585781195910416002244559105407376903041755166423432481941453121122237960525949744959521173841068454734875590679086256415370471036902976608421941857356724105774403047568881769417911380210298672730857409179587302550749176087113721808361545203730913362976186438400995527469043310682836050674221670057531024944473035402611121043691442002191113592081945431119072762954174243285110243333755066036984004410428748551132095392293517749740818753327649971408574674342714603817069987948299784466874503414467451167572030111997511116273381342107265704682100883081106133790562526187870369802979857454294620357034207269045190580450917373655244249287408272692446021849721181643763534500096276548568916294802566862353119475819751284304813367873648110156087702472738850412251191183478449610746035833333908165064606152957084928644323217984800770015048551625330808479452564799922851504795594180860362385093095703665017867239437140058528443449930116900213403471620933153774020446437021076629422337953040894327972887752490691024447893991645791400923191321869617836092238474346111111808289207008875583260281754445039179989214777098462008131061011536676029826319136655332287696697541620651543388850446938936146135244424027452523441128035448814593033979986338502762024311391943841200224450955290169562530990300081113063005689982697313563123121172105032692285046176332268046219731151837438794630167729183178086848600936180451942788299399041565085859045213142448094179359738755768668476235626319886496854144567101643351669904048350887247567198316382074371529894531807803275460701758861540629937646202039930423764077230619789202699514299476965686337733305284509804639515644962329039462453999408759662912224978471809678716855142111022057032652879036263166387700282338400750375811485736640077404809773218614252296940428295413477307870371608302202632212377986408081411885501882882679422863470988547449237629984731730684534079561)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2961290399483995986008954449421,1056356776093243526482323894586938698640913,104970301224,98525622057,2961287990045044944043670712106,14848199629713575988690399344635773,2367140848684296909324392050561,16308869845704804541225880474791817,16102439382782965874954212630538979081822875533,2258255326671172860003532025742,3565394265407101325135066705842,26449272389840482984091314104250291,121637749480458053025677921874014810110,2990515510054268927]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 63368839147865886750150837350014599266397194078786192715756686846953866712689757637089619483617266133297708963406882842813332411058483328911992990381002447552613248805103913217643803465371255719349311119974104524813155916423323953906053082166049967776962995898272714742617232312806706570182119841432013377729793187378635274429871492950329454909122070484188461540462573744324831877510064780033249325829724965298258621369879801475510980003620415994317857250948802295112197829767942712387317402610735038246593545646277867016028385672877520050961319531570504528722287482157939707356348727217291603979954473609462697109682381960394309056303243443721497463918880805155426107666361890632572839892895952791001936148552336722961841855796654221270790837731761523431982432691892462103210785912286629819071659264125444245264343926471488004200139799321037619816298281303147268795544170814199609327067056963509456846191107674467514466746788040073796659051482017934781224676092904494969082007630477754535141138097103486490852441060825755683047220300899623053747073659883521850693204538496710876137348837626392470661973776160208010791706904374084629754000980027086327439289797457453466119237418399824824506744345438766183710907115224607877378689067383162920228227261410476773139701132599667046044020700418371321932003577699769028961490654619978972018113157849485815930869951229740126869977556303102453840813177202221444110951592180138692903674894822013529592082398264435346880341830389029052151746138781182151943574656474767150650331271188491852135219439201688824263466592180882114913476866768142033601327606274691274079040458781990674740826425390104256418697568119675623354135230532161979136692144059369369154236725437639933306320456898031733178597452072224872151661079347757558506973477565149036031765069077349482074708004085602142384092555921901031350169294594223051982455102734251827014675017284744426225482810592166293638075290569401169278315474125502985296502876780840709925047367956113342443880885487158327660855029164595556459376820500740585641608057225064400120581354687018793948990074048270782209980414001362992162664660775075799337102005695684292610707362630592171841348951843999432360259217795000315259075677723132309154301076987084678206135391867503293503524098326190052570888265932588306611459859945056027503441267782637744730916761006027892345357211080917276728917567735198682205880408912998533814614741091800807306256134095063024143784426936939667225543094586943919760564901971955591459550182012147471429138507429967272546842757585591037127590661015868812501638375972072316422402689684828218441851498367597427180156644981173521665363718138071177749656573008109158749655095175459832616962225037538372461334854243166724746722125131537797897603296769898743595511842479792)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1812524368861520372290440835106,1061802622786375666849258562147520565489772,22198631667265647493297233416883441144154370052273759130378358731049545969,3575291737255057282084552978674,13649678603600816433478774657770368630023860468,105504944373,80271880438,1931389585175130984312237961482,601684519236093004730520540591379306906271555986338090,2396940883273500933516998816043,20041387907849553199985187104043308,109263892781,73448620263409209530692114966673708844601483735444,319264646800750871638047436055707107295195042644881960547291509143,66871193867619672609346271732488262086396316496300,66871193856720002719351788998847184923858970358196,40178208520442424681886440285731300042916199730039945960108543]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 187593053027244425201074672696474025457994252750870136447462393301245367460475721506713405906649134398490729417685815200327555715033890770795042926535155812224129299953758909201764254740276762774706621408636636188482075472531640065296479923324461942914103866547849409743614218791223424563111496348010959310419164170503161941624213522383557663679553568412269807847666349632246126195246166435478710971092521078065742710399030724181381394902592655741530083395520590780143199650252165108193391181429611105167739330990712851957151840519441488842131958978755677484046627368591251261253562067643765869046781933684278445200954786467231405006545917721349769902428084877809453232182677911219638841631231813234718807861052878385479642793305874641045623422702957094984864552927071826113486278825451186562118181577225311103925619389477609238850623387779321131819302077011161128619175009515142801390414103183117267373500871095321668872353865372212703372966720216008456354664719939478753613283368636502376911336861564009235391689552098351333586516450024730067492297931644727655999412508498902715734138257219042776514402542662890639999122890069285417620255118567353397603689777941543852761894427332118111679568306944025798506013602559654715650960159853576159908078083753839554014318065262429896463476585972984981404716546967720576563116141651898875733185576551893710604801613355630978052379132052106791851006560057299839674442788164758605274376792572679633769547267632906685310096189107320943522136523688673033415548440004632996512685551934960737858259265313049193282086691302333641835120449267164839225582138815573927861451062273543066392679527592685887315343889612156099849412715660131395565318587988092110670707202200701090359691207075200568302764356493355566372070086521888369720941853303996742514668379734510218289136966336305736309465835815601270244169035495878303649583666690030371421639255826682895799357985851430811695442880552364248227453669770304942996834120040136226578548707200908623827773042107903512615630978687261588908375729608663835535684901742615995564464082630126462030823550241408497974890855311327819268993959533342148563063262707329169518414956932387079878576873229035019504259650000620496974274822924350088929392174055006684340406485635083429240270083741126723533985691771700683585366809156650010436051890575053051486477460588036473681589787054824105868662120203615882242252644044036859738440924395209526322303476999963434874833042989510772699228622626438667808871650636521551018276072722750899643285364970320920843687286622531024405454739295854868751568078225684694305719495545170368094679623699478526103653757477533548662909149769764114641926798354275614494423392827063087985025284201512213284679549110845263374978956979298428413538857103440014046104038409725)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [238187018351092676570624519,996456443743912381281002603590204055368383,234552418391893227044319936,609855794268313996819993442015708583178945,2149304513069284448745956094661,24352242315251202372294,647972071904853103229900819618457462059722,43978389052778664538827,70455412641155103647765980082675725004,16633527038966778841895925552886483,467872003083015801613333205,133603397472060951423561101649300927201,109263958754,4030856089858864362083179508451,8276025394115401534195717943571177,202051742443376804695893238683020047082,3297002195796112141,29208482375382028185535861929292559,482169597656779219938697559947834248621833178063424211430257406915,4929053468244059173115637725750445613064704346940529718242,319264646481979825055161716807734884292275766554802730810529559523,622649397212237803607600039867906386370092720946557951]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 207407126245480094171384787374109664186313997342298553663526880450960478919743646198879510374585381231779443023345979237260597556073253336235198359912368391088778574454520742918691966366037797571036824277359792006244042024122923934009470081329398873906550066782495179461822803658458722987573086780513465216422803063681866522840068745213028692211396819657271647707261522646370892620592873767307503654342909981339045344316696484840439331902939869121031694483810994341177909308605151716298730634432674889099336603141111391252025538458499853378934506468433166964765687219158536501520048359972879964206582624590172790439976575390242573314903264489766777938572266534907667919840876531070026378873880987335126013500127514640771480730956001064417841054441600652723774974169448825833665670719450278608936884022608342373095250275806561000008851112696676556993255010005988813716452832639636057991842968168246064918296562347475844235821899530724146084245822269325717937513317165709514125461123872046358909747009557491461558237129928934529102919911676850212144940878644563186641069829880428338006316837133812981752692990383995280906380347839362988751723058277310532310729487016039226676132389508336912171718278545774142530028768487739216521121407098805386852430710276898384573232790089679320861029890514704185180400380149477812357239281682638882587239418647340210829792154975057264228444751380175346117904895106353077970921390813317357341417297885282046561634185323525480588986477279643691003664677971807889991822370558376521661477194957741096326163012264072271703452529310932831922953218139840134711149963876812340012759706329999873676969518761739787555611763559917422544735208441110405934332118930078127900302893230260939637947248973134448356653707846945040509363591846435098630677729849034138299376293495626563841861023164840260814556789555150089406789393511341477111859339970847796823693684174663424265834750714815491456255353848312828929903681919567882797020146407129610650559286128899970702570077339881476531613279442035407091161833911980308279960639820735182813420457873255881527419515178726750648968537422030327064168168817833780994105079300243795940565106780438181157542784362926221916935732197746212574204894814070628407817121956456919186277210305250114825134261112524827761411490332644544959503076266324277303292737373869199780264372933431144332345963714767306207298470734559068870769741776897793826290412199918703481315060032996141749320934223672527939447287637329249905814107412126283610541794265632026330203472676681296741226028685903704675972869730317511391874588475525612027133549255845818672558311246853782593585416870240247310614840672672769912496191052768890659138867862026275084710755869617555119085147694770562410543663657148430086051758214821126107977170707670839117521)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [480526303472997334093386543257112005138994592690532447515795010640,288958656688560221032264807,252695014585063440941036730,290177471098002231313249509,2134320797911581731689874573277234311935225,8162884072205417917463706661612263516444046597,65085748206454580986614443235594519274928020430104183974671622,22088203725717400207209342070655894227437832070037971073167634503725233530,2307782599648928689904576247163,482171808030279627654269122165952856665898562831433607694006826373,58657996029413869825697529772017781656495129208414481355912600,547801877049399571086397641989718981228872421729646079]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2889068920357984453590169944848666436532417204694558084933851527085356488290010504035599531468818314222292168853400670805725326406082647961931106695143160406457365420217895578509546533805751148750882678974051945125907135893660190261353007916941873488824633975080546104851874034668003653834022835275495703957653862689635317381638119515454074204804830017137842511754596582117555340874022290077938298454780722785704578672100594807826458075359850470553759438518824626312730712963886802483433048980160603866841539686134880322670280935390149538196102734340092658896774967203829257952810884602101931961001175336907744534836584116952933925113342082259987045843053614659342669499538776553058343084559385134461941588764090599949800916306798197925133189550782354842764261826010268256640594329155684351508093027666770805018942921520391217469365921130956263889529206890731767515653460988679750400906760008594881751708231779982821249684019671183355222152982328094678701518600415091550643525494542948107696108880634007454053654655993168634264776470831572187356576292478118404841895113548477258840029022257578447441195939369329902421856303958974488520077877178929842180809486060779788248326917083316717366959522852220849046819773274489611283013179490703001297172840359089911153037153379423100599906872862339592067036940590813488033218647054360721428554962308927519958926664422801457642906353885431058556422988773498410690428551228322979034208720356288455940643997166163339174329794460372196686221611771302266394520373620318029370800066741194390503784258423455706060187403155693604660267945080168935847834187941569468803218922880520170893808585972154537854247231553969731661651138173732015205669337304410670787381008139116171836136767986615138348924650081756170799067312139186841572385164465727561691356309168296089925162981817127090802942349493485571263201499598571865306609948595602716002180264719525418597203325998582029719878007157832703433180087514730493695317034327749070326356748641935658495213955189188964606014544902406442309826290482534631890846560127334286564731626968559915701898707650106545418185264906416081150844243246928134044747784886499102483644814347464368268990774209547308164094838182195533210566062334895678007366089149803384021283605989397406142928277336715045690376793005073319454343867272095589165414252763501532083741745118431794552065570128613399186364896909866972114902740552237867346523811508729821577724185832708710192029151470003147892553727733108127435604765411418872995152804416713507630018059161827952798259195406458871283943323511380376838404235175729917654040234413438241373368839752670379814393776659620182507410110127958918264270981901772790924326942782446052242789788800417913763433201976660928417642869692469506899688133709045667536574788089722055757722528402214460338751717512)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2050270517229536733591368152583,46807710805151464002212542740511327528230936912755301330466347,3822896671549563671338027660844,1155436531570104356872884400310360255702052121914455606,3206688293778601727,2535602254717780123990264428290,525629641799432,136261853503215852272865463124572157706,80271816459,8162884072205417917466128497748212696056608683,8018702169256571921253084880088331993406222869419184895971,8162884072205417917463701348949970288093181929,2307798319817230951899246901226,2307798319817230951899245885419,1749134517924882321977921272470533988445674659419386822764203743041421009138989055]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 87551985683045703540885641056733640983160945626769306957571477865454860644020441141577719889163633760107629468469575881903499301912448842142875004519629076468458367182858248911385182324470646504332067015624428026065488577400705580454051463270719015277409567452674789286138072786610381434790836709632725311658017371801639999243935727441398569204654147871313391748760811384956414205640941233023039531647088578692849401317295540447475633100941557430125586922601712686255669641035884267574609240717741701847647460548065968026570137040851602151832514193009826457747310921989235075071383522616564088978333930696604457990812821173131532087118147778901364209013787886308623648636807809585192409684592294047197630875871862759643471283791697249628444459568646083328880535681908783724325181452825464668126322160329280526985695802880838019727035174919703859805903294976943467488640225385232355597989201013948987149678494065668724787294078822441993110620174837809780063321624522981709784921704964307905346901704110303570623443527456643973683751240521934957310729396053240305561047549849895553664093487491683910066097816686001064493880089859230700256980887320245103988055940688971164279109889926414408705350157336383106195065817383558480248535441433292203199971939042436033638426495962300424715815601768920943837948221202358291385894046905103555640862854471556180070781872823360084443733365499450753354957826043209963245094724592288340380973750517130165382982847485726653657925697147669338040970124573068507195656182430588026874596644370885339214320006970449711067626879876359144372829253248916968789577016753107301909848459826614645695650496237225760362164525863611986428810102277867916377248537852241048976059392713827235718368335771232793041362405567583087719241302374408958528672538982429110501264503307088096252085272111162817384470822542363833765306403950448511610939611792000867855060833145708615107241939421251465609653806327892476501405905787892856941960264294538164402510083077122542680654026891728788199413925438643444083326767317135785297901107031767553042119282797606560401937939418946163548496339425303763658428420982149524819713924495335709384387793684634044894194655816778628454033718018869188478537269084085030091195322072366304574688197529742190740022281254118286898285951523818777621648467927715991484901350757712987305213404016651709796165598984400164300299459130702614720537626130011917021696564995401027847253761775127106567970861971168372252390684064766195416855557511830912564537057244752905676946602651200022749996288843995810896883511923152021317096946503826131495816413626544869748083211335748921088069093808046876435374053790481689766361436790832665872828405060267445019382382199339327836290916843126133066099500180678043642172959862366861254426179635234530868105809630858)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4341982460720396314,29074608868498182748187,3188849830553434150,288967659726572479690586152,121636451366624503097887293529255327786,4995938666646028311466987848407895711676512299,4487592976788279698680352282898616741291349575774618695727,260537206776316129356674142245756155952,288959394504290975447463986,290177471025944645061785651,543223976638593,239273453551752457107313677977481656452,5689225143541926634152049997404358750457699353676694960316,877067967123490878785709019981708443889082103688083666,2467126408904290753960984703395026477690247321821508611927770376091875,239269558863598366089446624063407798500,14541033327220176081044045016264631905234958572,158861244975334781503872687420829055224,23690844828339848145218240549894393,77538880483426269091005832131162835272213611984803535738190151,17217416776943566368467940445159462039855544669,13024179701569101190129015382299282037492824461,4866571530687457122755392708516889498239208826804187972216127045712280,3822980089791507591885874215322,282918602437082549750675867,4929095377899635864752335705665462619088501432891805809125,27009041994571869632999,29208482375383061257247185997937128,141045078236721695690489368126746421116887559649783,218839925736836665145342457,802232505018308200097053537243921064560137528546769402,739396706210083847573672502480044203956109859008854527]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 60684972862830866935559658856527338936169408722097607329956249200231847569730074030323758982190723801891300703021408234423945245949927171937815565733976640930074488376800513535622507052560148487561868106683927308987850889211189693905029969145171813180452598775484374250468090029680237281883547581730109841868944142244409033798220381698226572729592992564402667894733574896312048058193293434394254838291122945054488427121136191247633619772908279422975119541491283037063816832267650603744567078224582285245486703913811918158499887513561011134221375763719101183965368681873727905818881213247461822647858689458400937983943864211932678110849909576656559743688075692728070533123530051760760170846607708966615827002450318977469819952248336520680485496366999937358523000754322772375360828042320673505636004890507283058408102331983571019129546087178641953565294397644412623940703648312906478272532807475872072841481827703686814192507464096437676587056097902226169396999806718212280606044056676641821787135928440197267714250942209782069591410621192491978975755540640660674430332300773684496851202771472078781659100750893400215142435996710807414507992345629716922052859745410549830070636710797188748815761695648817292551506404494344107388762966482098484543171167397032807659946489953246885503887529150038914743942675854066467690047556359476867068318646197571614457563185246424952274586794477857002535363892699991968974448953711808184298093983884772891671975318324429233141964602532165375347501142630980052989356120099466463013343688787513931767858138837279773329553863535576167599674658799905846606103808249883761591193221149078403731634068675122585062317602968024947099978184082645315025125694084592321154096188870104816359318189866240768229051504033282438573217881841633282943759886282098197404461762588966896612025530798576769695906997193178125788818383444140598481733126699836525691607849344812570106816106937160246423606261340528143786636178779294027517318709084377495356348871505762713120443628314020738952009900137612020686887786114012117975897988468146066314341830326276906950529237158452557768718479025800752728418945331600802791725388940833572807782286776150734059527060529834701771782356960742463876111434783531239518514772883991513480045458332952991173085035527015346076607203628269224135358803349887623658690736552552121562201368933840934963432341859599389219396439247413326092255257151771045304689427303500422114009384039241159933019367079043605264819266449748442108455331344490538832372229623918309618472689907188068937792785622639477236812322050929743058002249630505752411591717018755853927945183934673533934254340986524434600254253315060780433709247847788434460097843605655775444175578764862491078460094701844791674723053688783950810762923233481477821009318246988790904914605872306385567254146898984)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [84776060861207988161664929326148713865078565780153,2149305718158451564805531777728,4487592976788279731349455053113928626882468486857684859589,282919045699440449958820622,3822980089792066040440034507537,30699075534602453269267,1077615222556534972432580610807759804571742281479240469,40177938759322691250769976886983466774507273948816554123082570,119125497391461894631145164083242851954028365200210,36454675853984705755987,29517204706843921955670,3218779513788681003197914430297,40178257560299731676613496619793243159175816193879509733751724,22088055422970051367490341667689430508588037381379187898243237537074559935,325688333116031295273372425731136543317054763511169983238930665399664010345446,5298269663354059461920544844362684604819443296406095281215063546018815]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 219930459361108129039853727202651021679146906385132036413466217073182547649670885441500692605725827684502363973570209220543630144060745274731259273373904537895473598424620431155464852700539938273965676480847513944881452000598096217091218418332389537995142022968749432132786871723477564530460762912773200764123825938336713268341725514096101035064060137553857852523164921638892677046261739189427194194375467794487807081810555840642407007992810460365248998935570425013400980931865018848481197509030042075694068083125967953289075434463352954862273602308085072433939202121316175150904781463544851722778584499792218873361018872086324018664844149036128433021744729305021616089545727768240448316062319008849008660123744015770039452680712064160277781981938568343597519017075309682255091868299650818253730045727052869001142583702739916426109083078794635165845566477778023768225043872643172226818481900233728562194381975367926291358780047209159445045722975086581261019712682390973704822227434823176225601569180038773469922300859593181605775876904056315425127946895069028046688288911449328878959222502388213244989477466600961303840040984060380582038307943885139166848081694490453716642035632510135556317332454235671988285096200835078280602803961658983864970044760626190921198275756414133424844899165464069084783602012165055934429834116696646455342209409948915306312919109376254291119037406500455580522717534222976863201163686840223109008508023255591044633213855508329578888791043435840762112463532725397608404745146322112604014953130537175391408873999591484860267763627838316594755258084299651366068888198504387015611340177254542411834188014524506121205569196878944497048344420232594338168409906831019541413184871287565600676606088985725414526060438294863017193415760300615890984418877541438814677662143851478794901371295666076288121032237730437885329763550496945313753286413489979471895594688436241988279336121143111007063559514723825053878164200230142633487528098009874204158401584299212810818382410779659479193396127274676683852658976104455178339624577567448033995860099897372004753417129299557677405924993860471783204203128809521261911294025711655718591230498362597791389357553597667469022456268272371681196941885672077457194893341390718173402026195698257084759763029696114589842435857327435143427218352962817888360378418553877722507493580259962848853529415205824674054490372082756689064692543051236481374432342715400000421732145469902893715535889489342045725328566514948152107411988768833061603356308304789990144884894358965262609619283461821473462266155107304925800454149071074560084840727879755832437299200154238102845448329722490455794951714632151225792808086555503061818720622335151344598682817415348453344727246789392408148775515907171094514975494835892570994241172287392864)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [598702692393851121744314657236879915169718038860151857,874068233496396740331546051882402723892442004139195452,5257533550725136972251264441204371370989010742379639235860511165168714,29518375677939464027212,239277266496174915761815541922867199057,84775257947268555127471587393666999021531688352975,594063907554621230805101648988878112578028421240745602077163961552,29960647259322869431505,84775257952713072998206602809080992740439979736499,2446458485435211935071866535349,7209574471677083503715867259237516796384902672517004770756,5689246090879206791103126415725526585967316728491928993267,393318378829778079267321351910994020065642370698353791283675807228,3837500113726029310,107431076002911966682683141052999632730061782859263]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 5228275972971996054838073297169106937571086499518781169528257292238830877955501277516610676893310723798923132826113205932420092227819635754485309995218717576347069149919175033071074761943424139234674575954622845971581972498553631327760249286042499133372760785170347803588326230450983427328805543251496331902173537961872681368069443167444006729847789949544200207060346164305048029969487124619955567871170964913781415370163098157514194597004572999371759456367236741271236881572696678034225057022190412882573136175818968325171123908822286516749639215161262006372155470945774080482286228831890321305317839390111765104576369193813433464455406495389901731860352103973866119966645335148891607787817625757937020846262176501717955648364509214804764593527395241832561002589554299025706898392185991767837791445786082558550953942051453651052605847641880063536208938615694596589659539427205353264909034059179695025198793454900281042164435868275817907006940287178809503094110626820503380364560657810072288346705647094752140818890892274293505216505942193679401914550079972519364198655307838037598170390772658079287611407245424385046955086910743483770849292884026314138880735999100794992424446512716458692022205509923547207303788747985282958175622986225124415641858629908991503551206850583961466144828838743865714678308882478135355242767291776991213831966947099765791846892715170681101346876082016102308344694059989513843584903673968405261702085760438300810864362119799475153558376560394420077888114542556541763272612400054496141602107622737268071879156134647089637366586791988486406561772314369976763055406421925534545919920721910084468095384989253066834105698109104016073101741895071417822952688661323848362020272641668607563008165784526551921838752614043578199295698792235499904139244349112781763684065345552567775465564142354723030380201488107332957525417554969470900919703516978871681948606357258704897346029081324964608703555350936142361174206340016491336343216154696218964777777041643592792162134114742963939043413412939084579504238332178733510766329862899631999373149431002062972043989802161275932046235686582581616140759023658848766295345997476540926954525368135838585656179061468853342536693873106006050857821891684053036929871964591603520722598132476819763837752393574756349481999976286434115825559373404805165173146961922794852118285551759294210597388437426767076746826282601483627621870462318027927698237371286585994319296928405711664859041150949611604045811659478899135400829840123879751587464097741198641532199451587364037168417955745506435404372659590213229293750740382718867650973092150452684544011683261797284462301111120451363496738715235397887132717742386030365266431603659062157448299958651180119666667713925161259093359676784832947896851309)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [290177471025944637277060688,1600847780747612551633114220447398058245721,74445774203715785041210160931260317279,77539665216935855743318012474528310178304285542262254887845480,13114139568054844349733741322330134376143371886,216228623758903869163462463851556041720068972170553280360343545157429299265200,10348542217927804485984243137202923447849074600,36762361665849587603816226192170549594496455672698975933611969,4487592976788279698666394658766225871523257709635838590922,466672374242195561577168843,10348640241846678242390738146904548458948476876,84775257849264574349163088564954037685042387894239,36228251441768248441974990087401609182606998111111691439947672958761297404782532467250652338312056903170007678975]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 603056657435112696182335038150382971388861715133834729472436700459319230341786756587279894013487016630250230994036428481771420204613869553230650429312303204668164084587062131164990917629802671886285867241519218112093199080340962751018259706812332737339579254990175183666081362863903167169874166562465204751562508719804232153836363844768820067784896130181270282190645024843839493058339111173152545360251455120681902057122410607705258643498364635738513056265929568365382206992080241206600339182550584172737637236524459923462502537417383560427978511968263629824278571685573567059134027531398847832741531472456919745480696567994099982549008957221369676499862412365115314869300043668988792353399309963386103392247360326303906269106085730824113991153090661291228083796688583604899890065280113396447392367317062571102508668834821240087466630489674326465025121911525413128708510101505241871203447229598177706962617635390369771456718189774636911091776670869467155480137605711353170656389497188249807757548040033586351123229173928677931551471881487567104303406532828155695230449586070738430488500686356092297314978947022213906639374551953487239234437879096615964626795931609200826846940649595953413469769969579618351014118199375627620464670591289485462322698110806842468413433536222786489707604337604963041727038173144361198462007968930614014406633892410012435593333483090537907223313075653042944251968338519697724940902286987117412581595015490598097682954667394788383459757307047532898930904020103802232904881698143115528684410492460210267192720252133727741060375426170686100572340833873486432858043273081031507449679624670232308025643563871316902991660505845539150838338605036777031343460388710636496422872336252494659002141855976167308177614202844953233182679047576168267681855783029832652628349960710290050798003974361535609543922855644174563650911186376508372111196410003948805066881318175566887766638467511736890682865070289514558400526221565656115816480991280890112145841941985724939603239411765430233697604291844349097358248190247689458866007520604343953207081233911649713988586843611227858131665225167078173392255373879190262201424551130347723164247810907007230930608340778756457874780666921519506654529531099682430125983513754567834370981414238988203138646292637505581788581609756496536468051748672541684013704029147693614566845010608644967522439433003915168344522143104887962509608740747237066647829315440119791098862450021509995065463770859055248738101121213836430538907857221633247468440018068499575616198998243342959659283858569469799735678091215787513296108464780692790592373487490664332741113715950704123929204464131995902887951633519178918417194768395266173179424379300296066387735045727205747616970366243645743143339329351135823142404)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [466672374242127391586730033,288963674797513595832058131,533191488971388822657101708821429388969909836567629629305290932505,1263249782461890196042702200994877206446453,969849204800514793978943058030637454096575328990708087,251482546648370273195540856,1132592654193011378140115025782974240145786,48214002288190048284042346058473160604338582880887921088938427,36763023769778872293366282833974878362200627742310079052399061,1218281099120570995626878220635082106909769366375940566,5100692968455663315916388001382680991261717565437574136312,963795984120002822136942595556957831184892,21646343623864560350796394213172026328488012446692754303533426509716210175]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 37866793988910377222279251529748748919269101009629753733133610905663480050336182321581516415345575283510476343989139007484389148565003212458743871052453095827525281365192518898053881184201879863972191445217801345833369778518655506652729832097612950437556204721766729118218528610174619685989867842353122077563950562322028585172257409220765131562740442673922182713011294668336987487915423918880688694895254319279099873971045754702497496801850949727558214142161696112074771345764654526379749445362864938461694297269713236926855378236357136465111345763296256653367423145001711617902352364494482771534886786087763384622232958921190516529309698609630343228008317662478381078128569931046699677482933663136808703113466222500285237134329730513762348161979391648813276540125238691477586048909353491940058946232541978712186214480597181713993915633010177846118350690659316308453907642025998359431754345357671017038176047358539578558644965899445621128473863688598437814995946905470957361872718102798738597721064839899902465306116965223593689769020906587201647111224460517158628360533226925111779476185502538837326740727855273367560300598263000413144219687226083185588852783738652684192749324418690253096065592192706265883715430348599090826653369864149983163077875362348896387545427990326009480372906981767916040590207166514579702705431084480214671699841459682960817510815117977248492599028674982797420127498314095581575027149632591678488878060222568644294533092775655186156567737320279185108766976014773883937940614936356674026861083237298344372962961488571580433397778475774131203325769596655561308068546575249768769762065169023538154646206877707183491688601993312554052546081588572045993197099174230277501392108791616931001813028767140135133081063282500136238761649060556783147711994867557677829252190764230616235861087367200545358704793428655999716302554084660887701432845030623828357249205719613460810941767087702832444747144715939609455805218154199958783476868828113640177964165870218042844613387879054608640229148989974303547680588574948219747687474759123017461668756517805282155939284615334216926085670774439286018485114346445553382468450706863552514454472913386955668659575852773655756917168167696227450329512396108476626896451874545564842157590255143836512185180762027003259196647090636771317665472719274634253568613658761251627060469962114476033578851759148673526615955575396200268655290050071522281019537842041895483598791111130013596794745647636938477545787331509092163788053290766144039028611448291653828347752666505893848164200459717288309455511112592523096120052996169770142085431037203452151431755292896955221235354719095563614581878964173669344719650689279832641320635757880199340097781917345847970841360517791710436850850641129189293071765472561)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [85142729958804749295426980754755735142201118835311,8162982076185871657864669416489482450157191892,20041387907849553199985180930032342,3228797885154772342164125074170,41785367294952441437317115767832398301176680638554287221392136,40561398749307313021102612764498886786390241264396,1285061751449510255869698384831250851775246,14146599461373475250413651444470522462303976079465418586748303123129455653102456816639]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 513986865559288376086055311988320271314542044154824863531347141433920311700625636214173525193346876845743866815474200221240902725675727547264844159380779757304421148447863343318100850705345715869600387562232980227833137369321662926184220794116855992996403233637383347035625488352725549731741550775389297931350209494383283039809653704449443551880075148978293331835497899223290584219586975272176145093343904855319824855219538175145938433362421835792249736112147420753483632055391066700668647956226973189779058026192885689404145614616082810382254223690118359815084188935117637442326883888012029274972629718559898984503881147357895738303408240645831913217681378382274086536931208592737329853071948762870217740341962794891087315849936193999931719467451370989969718547139045830987318516268651260011482959601908407003497886700873754917016916409424443398284735470423083617844715024787245838074046494102258830627105341626409090670199842351754103639069054112589700915213024204557814988327682347678012053658002113034283156001842154383282647295850290344771230632678335947193750531735784743851184727000441748847917660451297548550122370748140279596831742436797729613259938047798555369169312268465738647109980887315976086262743955751387784197899596517089825453195022227397558994053115906237334296701858440372131382198699478093157698352582128437163814043937628589403077406486463003837594476234002555505561839408985245407539411296587259064252525569785295310577774128539107432313294962283333103811037220868513386129730008740975572853604342515191821802958835432660523347154217900870352369581284192857733240668232720945317657513477208455460237166302137251099666946241794087917763646388608142573360893420250909440941678917677528292784385855885967681824997151854927059778334219564821501048123888657633061440777413927129548960565466539688297778054225279422326046879947554960341977463593209326563384887417918976157216779427044646896719774109448694779156586355902326241454316160789584849272208679418468502914472563428579504313148998733519797276308740378914728536899590010238746158174611897704558291509735405890165014366134617151411188617565811380299556855390677786164393777438898510686355114246833654373129921672963173828669952143862249839616891925006689242388499806600951815090532451504227462332562125649382411457734826666311490469599158174418781708499353846586568838791390922801761774075471876715539906252208784776476397212025834393930595974291373430328671364900253709417242242931601639317403054206465156398788868606747720329849670707584124236016375309192494460925424536920914563723009930804755810388542490144806170284079390941346969127182746425743861848974390228374600082879686582835863011566812582425794413001124779322836796978275293752)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [73780429791458155273515108783303640079,73780754310006977848903078885227578387,3268289861362420637652148995276,9278106448398334575188101954021403058118346089,288967659726592277073905003,256560476666736677325478653247989466551,8162884072205093349319906096779003564978095615]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 423220220226516310201547124518208634699327868306696676241580310016655473159865044102611812229005561933418278633753820947924756259701389348206365556624813381790681490815785658777402928279065539643088933349752287829755663524468046816727918521723134889967468742074868058360345297565071407431799367852260144354416304067181486414331769666734404189950982470950209750047952898399415309547592352716903359397936343500329723706727075183597980741522730321408926962360682369519649181361939465460998542482031198866881954220066920193223148552210853312727186402736983191990859677032793029157630448988450695617124198308899311573818071911385063682784063075096467169638863474628965706596953260740386541470996843706755947144396899711678325688467218355631271971847464328141598293899308234709863602674217134999468800821817865675226673809771358030036477800577300017419650187477720345337637304124659783778013571683641909423269139181434960413013432572821626438023335033304285761210830262941835846435988916579816721464562428049798281079509096071082933987667270011710643375133260131132550127354250602341606549207683663942198696036675013128674194614704673205633335463777273341199943231633175041028076010414474725057365655492384581271758645035383487286470458568669102296746859822366631057212834491143807755633973943288433246081973953972714188124646240060646033889595911390168054459041378317075508887183103490145698590763184483096097059326864077584207447765147790104739496417415004777063916116882725352016279975282615684369890166272494314102937550876176687834265865591965154614395117725461173039691471804072971342769637702505814406716055781715784087454809537338472363241435296311957047577740921058485607516542269692070445908656767962926357351099159389647965974557152721531019219971417401994519612574104017853747205728509643247004080177824541669354095505359470350265800176112878409323640593005987610432090176290254809024330825177832847559671489680165467885682998932426809761730606321407732738757349914138672100615519104856141528088555719324625524442684414024742395215741432264819876593079557800592994601247181535342141741857773700261495441644639021722387657664277475064442459547885287396127276568539844160646256424783981343809520103993668314187418043426398340937186992814102181413096865314469079436710905005906562538786278307622638279824125002044758329140945188160162316237700369875020733904731103369859893153968947005695864142684504145463062971329984805556977185387797166313429798154667547034040310758824978240701398151330598706044901306305185455623053017029285044701202540407282073786968550485841072238223099616418989681760136839438089270832221083153737471261454402204076618949086098603309891854751970229698745774338519683909014057038250718425569769126911545085)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [85142729844464555394216782391852496066034895308369,118389795507875341061882697513505548494617212012143,275665195561770093664945776,2258244445452181419596343330418,19554501074556532290863030562080516,121636451366619666655658208153605523269,10214830335444978186350368825315080757641234246,3624938699202536194545957685063,996445809595348309248022720264116046939989,83314916128390298102100183169168172598569768241080,83314916166502590325915324577342541877565003843515,547801877049350549153206753233402371529104469503854526,66871550684976732821487482108251303147744535267316,9322838640452883758045607520513358864930981887]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 238123832762264488303130229601332151309466601496619924879305643798202931285634621990422432755881264639567215113785052157098317165890344627301007423280987197351423862798089366776976894772719639285070115814045430740366576725073005809897216110922779687653659377076373887463255393400676895015534185177383438825663794886687833813748186011273011434819178463078175997218105994202371155679052443523384145193612691139593515674530034816687150430091010171595765123773149144482742311168326179647241412969184392325043136863493436288659473904584048373044935817044466357265805780800559510429836195541048578153306552561316349046482191367140737273414845232894159166152360444691052790881323096116677131379693896619182503485476452457726494989289096710822173926964566514240691486621885401934731634978320550778784110492118898461955027774248767291772876412360243514714718863418634905599257839392426609296730683395819044800291124308923339980537443879391728795810252362847155113417804371426576446234418704857398073120840546597780830985270806934372165599358532745831449720099023158586722376658062058430356866218633954912254677118022009049113241853713735218721301561281310501968004903924708969276133936423629506266627727038373133217315046521660055950947969642103732339402782362788666781487399760808075575325267807440302647043527404821093574937902577457029669720157163185011322703208570494507290229996992135529010422687652803339589587656464577694794684716013297280637249454370896178646118081672415033162267837451272125861692159503217969012073564248722268367101717608790666481800356156102407631491313722835065080229991598762433589979453314710856750387346977123923565390061526065707113108289187530123256467626913334587870839492083062110090124710982863732341756938777850584658649532463967677268259145186430307196204780138792001129950986980983472836083344395378054288152751420763570788705969136482350953626530833363965594965200049904928900510912395345182697502148542741807966644585157103671424145703014940439367764347107464115909585183124934805349494117518263521733086029722697267037038203606760954993915413166638256448631525831432784793513464476545425319583025437245864517301217004764319638302100118328494935970894863545571258880060961245775885336034001972503905055443708143748206544598816486774455223928461389179688350762808649119894754496923184492346629767638796708695475161433012252605164982201544875428702684660649574824754069873206487962023391990505930995970364264735138678056744088702765613544937541293439426019155050701325197479376322912888975543322231082866891178225443693337030059358725642909909853821329547045136848212075345530368646557156459006519905712333947444975913506501419136668460996672162411041596400741261542387743478147811647495245433850010382533822663322141455415170617790802622972562880081167870)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [343952036882040868177807682995063403725422293474989393648833447936,4487592976788279774905598019182218834395124818999148824577,106697782409228117716253174116797015683255738320898,106697782409228117716253183788203572600289135970307,96467270947911797288550076880918341379775252350980,11775789910633764317449958195497419392378161157,11775789910633764317411272569269751258787563526,11775789910633764317449960556752727219210864647,11775789910633764317449960556680660827200768008,94275018491915442911185121255812969070165691156489,11954195872222009302548394609025207027313756170,11954195872222009302587082596580240580701243403,97928772585242700206793380631185330837104435218444,118389795507875341061882701140283007439660879726605,118389795507875341061882691468876450522627482077198,106697782409228117716253183788793868410647841622031,106697782409228117715777805141711429657694474618896,11954195872222009302587082596436116595726960657,547801877049350558459750231243774367998286851857401874,118389795507875341061882701140873303250019585378323,118389795507875341061724235143847921847440394176532,161147664657479443272403101831203300481621817431452719529784994471565126601917961895168021,874088696035933405274071556924476900220451025192503318,398961902550824314258933839,3704061686203349586943040768080,14719733314043278892665148571505766787405138076,286546265808071318334228816,156867889581239044610695030744224713041,282914322089616595336219005,154205295710679955571618850645769472385,154871289387821034456013079233452722570,141045078198529645242667043991957550738930003167635,9006400127072235997027843235334551,13114079655758793593542636891650184420988635546,609853796125914654684709537496210761533852,14146540188493515274481477999115293511747385387166583713509788500643654278334017620420,42789556402142302417364077239322896731644008201877063989742079]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 57557253654428595434693820264522377751486957874998780317064976195904330846230413691193333512710385466032414321676040441112568323668666305569412455453800602313970084167296505878572433575050511553763392729537035128379738713232295904699083489903279724873247074652269483908690450092254282109258435696173296950485346526423390498328906742175381181345150878205164585490495873943928189352858745674499335563463065334324470166218329763552829006398645663007732649235711066662487921734500711419219833941630255988500883301492861700904577929887426468003944452170720001749052902943090772944612654989458678527761525413582309344213663110222792605590985967104684350010376526362874569972496699563077048974147690292255771315521663001912188663473736746793509434606627161818799190533039763168220250013296730620810956486322951251900348816822484762035697411672182205700134518455257833478196336886448397967044054145018690899559511356846590886277016373258684056397278366532835663378393609941450067842450809093751111019095677978391376817740685925444437553763695707898062077927890257389229823513607443376584970570190142829685784736416897776341168235895171318839013716183238880634706641132360627635840098503288932525720136139926753028029991414525419342162848474002513778560494089221035515983781728837760697301974392651882011434593909618281358366045408830993873971348564532259819301884355120723948110090010975087785379553025892634550454954160172714188963459502080754380066261766513369674343565501347128388749618272835761815600247804881037084940647805574084799190846917307128876250874178806588689262674738017855832614973269113255672585686602576068893310013987183959076740195778328096031017106417654374789542433640174322479661800057180603025227589136990921655150495682918407013083255116693209498139587759352813941562061929007633231398332731571350854655273125500428280139414732863494043471621686199943162802720714908386554672587998048644610339102105202026422591618350285002563078244528102162950793257510797038976584235182431168062125409340795209672123356621369016724859694728259946875193896210452412708414255636485215959579875266638084649402283818060726113408495055153552401534452162961582304382514657945705006717095778501178998161196574362480400515765301827669146454205855718721346848148869315750662401693325081895681485978747071972547086781903727036708087265219091017957261548195940623753412492842562189203419732637992891845758796780793916136954567077299452066800669406251689100534678476656861355422372384804550785349017616290627277534324880694342488807960070633880931034588883676444950011877075418429880386197669077983176208960499439402349213874841889606547914402977986948879888748892792538056495140461644254203021012683963011496282826669310479633009248362928381328824128903740533133067180299239529282544143325644728063506857924547607476310399472367652886592568434320529687928307584861769351304)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [59060564218052848438100187830225691266650554573997313637239407,2911778842984184506757499013744,2446451223467497819668452919992,3181658791553212412797667570171209333914150196015642027264957991111433,121636451366619666655081740804232334207,23853213107970162070365619144969088,18905186692849247370118784086068097,2307782599649144924263367723908,1072691659176704517450995466332079267531698,3639152611705473971,1109328477035003517833720351669,1268705600961317435256487428616399110753209,8163031076846708273005834848509337263713831876,111084383776385755465473462956600876155289960205264,1874548124199943664114931650552452695939466688351335635795912321779121969921284400451465172372577904654266523326244313982292629605375]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2450947528318165637280175140501990620804333902076726411939930952204043285247952913443010885164151695261558280141742346245967932776112804208085548754048838955971319916995630775022283304134496785961804632597241641136925889024152883247173142266934968098610343330482423189795300059267976052512214101652008565249796344022557620976459561048516566379291111469812246775047497808054416814403525074287750763521104281496116769782007393195553352473005639137441111324784766642234459721396000411348132584506106256903297735020303370385164888611278286419809663787878133723363693054539026373772781913693211474348141753411864604855297907042122679315576303834525966565995837669595375899809157379195014123989458309508811251688333056304901033776085922375797963443372275833117817995827979896210531101138914178144279773251730171687663347590766395012983195236471188979412415367889229000792961803315909669527361598691767431233752491023163982839426616865384156598816086429120877320969810473839647592605309914103930863394058816105748971109076593891970619797821625387051028753274618873060666728629945546104188950162563341214510451666405246565415999071687954830878161302629304267351694891850425381072372281675717926085244114671165929742220883116648425640959660148003125414712298413272947756116997567676833572399845501256338386888299164586407282737670902016435132073515979500471276928812817789913408725559253338519699106918803445522763656084111105813648258030742386157485186161165787578942312749654639126471607975814048587514157477670789622950243191677293117742394476359279462099305749605596328443468830297728916949847299406163442697256826343639767676603898942823719682152249965168387155481797061799396136045451115438108450126369465359681736253938751980474962121911916965067589082107459482332784984056870127704328113574415330290346631956224708358320819305626336084377588022005175359389618305639141954299646122906778769332362759505187735092913363450645233601228269062799217457521115640063476162562226544979903897992835604186904158899940148723421000888448536319249397427505728427133325883901756301172678439047017580996813563538931796012356321885263964556779532622210468225246335020741351053379897677460079376830917799902108267743353986401029862072545565552973385629872288541400152082594319179359305988595002555446572159797142946230378555293017996769151224158371331116410327931433571170923984931900754169435600182465091518386390786640024739969907542378043383083240107719369968535123306322210179588231808839992570164055528565094157161985289105347557575729283399491007249627986906469705085347750476041033579776977762990309711735063540780113435551411629134964250667526642615467142245868252839127440919624461358240122795463277230499599348178269868268034860015785367474092577141953092688424165120439771978756227185245212706865753)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [18905186668670731338125165897862211,14848199629714314777231653249502311,697478280552963643969759700529566664387195128783588637,697488511822731977436279915916039451715933267101765040,78660292017,4487592976788279671437821912821385320816755005960791215541,697478280553007212740716158202088118508719026330947053,742392786127849500652673681968703959163455657051704823,90989494760682381098281699720890350191209292811775]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 202456459397584558658173605747098223153570010234308602493372245235169908358290614886217022784589356412446002979693440800104973400142217011666170957963860017644149229264603319865146418499836260304617440063366096779062901173374299546434896072146575578655761457414142427279730957751970007069333873594758008565547037430118597805746130359212852572397694514551781812255294908864723878873757928248102395024989628426589596102410051061792793786877150025200372136175087880828209943899321059686927817597895980816674578948508656515846203726668870473780103900394595271816079897023052978061535632733707617685832388069083531482300239884516007374730394857663999962515878663535415768512425795109452819515654578030355903263347888872763538857826511757846912346124791973555432131712705010134728665375770298776846496446711713078753666904171422071657856909224840091864530461806426578501436126462255755139712308877571002539485655677892797886639194607082311884338954490258598741230636833354279643168606166150452438662870984394170945809706975324534935304564429986210811247639307246009303523207660500915170504062341225961339892822521411704411086715898604263485633498609368198318992649627963710598803781825875351546580089794479920030650828196855715428647586530300661099490812645211578581261990867492981284476947791807269278153872260882980916304877667818052720373423342959574582748438590768784614304259723082781682945123010074252988435782220234844457338308190465783297845948179513784157773022568471411125936168786056473996565734061190876108451985877155387809202734050438420483952335713714807340165568508542531106994671383307920645388757766614741668762646695497825859015598619385278739351328700704490814496150186211316102283614591176454162997686345112554627892457885279950028096643278903383777319749358402796005995907879085447922664313719570270438319117033120981049267108576708309922291327312763241946318062763939932844873991630465992417477166951575147203390492553105294233460859720828839874420649916451521758607128537991648963227132890086344294872039159261294601060556317537687557819936029796842254953907286002063805537837440787750851698464857154286730966272746179174783491972716456390404231142200420992112204324407996824322568936020698416809103819837995038542469256148335191182616599944035358810399248114562413596187606616353615017307529160145999717364093733062453245301462872040626191451771629217074804023305854720104405107741041866937258215627015111487500369238322884236198411246501508735419781077699171357378544353150006706056431574479654040197584139246581077641859744477133150579797004829955869212636957716368359380845642467132894961769822005051399103038696315121642129238767422089832439026978876550346673706566721627762591361837156206733978417716562228963127624333507586268583436176614711305116320841)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [299848877636953254110973463,1600843122769691009142176148514191517634076,65489003147682026358525995233427153323022483237650998491303469,1010485734540611061060700013515481346139598447660639431243699129701559815813879147318913224255,10393236287725868753655976317798882616810163781,275667114023160361093582406,275665933431539641534795335,2911769173643825057766522834504,1089025210598369696696118422699476590808655,1437474354325410683282465888266682229804625,2101779314090922691793496211893946139364961,292591632992110981030727362,17306374719869358856550818688297454480683912899,2112594570296552594793801667901645694455495,207379608175681409858946346259571297994,220753850604813483251885361845684587089292488559357882688126641338365035892442,45803055684597050216119475905610340611090864706299167219338974,2258264999701097305330195517151,4449958897928195808,7160558543168835575591448368877370987338446128110809566948,52347621093,35782589515132953434138563862351787756406987346808869374462379581300559593,745380825600771965779353374691823037131607446982774693,11062509124740950939420458697727715255849865137,404840928762749050335561022129890064751979949725914017310110666698,87788081099,3343416835091566340214929054153345307569432408075566060106582725971948,27389270713066897166059511073007758852967897432381929255598770666049064952,4487592976788279682326856924114763271617125769691772702717,7209601410075262612665967991013044064261413166018318290943]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2034752923136636752904024590629958926175407241883490084819573252248131211152832150288564133334420275286724325084904897856170946291429565144081052138685595085372408192754374766464330489083912405383906665308882883255174580526229297313627699425601569302717465131377972516651215983125229108861225149275784870420265147951015908802125361989108690534080471772901126322791427120000574604508205657684109627210902784233057103053182028082067356132530416484739140338878708378012027896222048694857329274414330733476947178021451113342706532289284398321697993324970069740226590025027338610585847160993237698198556802435287481298452991892078737178195907795262029100920400277301336736092729935737353602467397018960456274336140377213793155501629059737835719336125806055075371842640191000573897102549289072459418370230244629475118349828090211351675362904376028848330127775718073403026734842786996482089915773717600522488624486649906060841620398363905256406179439175717153966558051438790631101092470194794556751761028578782722919259640505038704315858414110332853117076420192878230962945582175399816480316734566847377412105272717457668371307368263172487314476788300637876407719518286310364704170206491444148660736892415261351793644397605315654112296183939790455489528889810695751905075102793260731156554756172581081699025911460007631843180062054531895413217924274812138525641885049619897714514276462547864290215002972464201344557951853749603945785527312789379116469507269033718034273175459195454850743935879025812327082844263515797241911125785014039821208657100535117974375468231294526664462634567067868049038468753720470100977636106961817033928574183082856629022618349007477095877077837150354435667194125309572328771914320764314240144688923723883285494093091105956133153840203744930891119573258443405181644978669612251359529666679904548194087560452741388092790344794253461162660384758019707847418412909173208555888548518670098163550128499926861817933621409500260738129356637995640013967473269778661883512523760856151255824944936288350697249266380492521894523590062195751250568339004310695026671278219068756518836412608678123621934346395333998599283836869462927805717664642001342595378591389206412615284277186942952072027462513195912513680906231841217456440496377186357434686710175574538323932143169367427961204395606156406516631959464804056855654499898937796861821840175609881241042288248669772596315678185770373145431192985754055767754183909460645353197699736105925911978975334672824288018766518376849885775119809339047118185615166044636802495769230299113600245912030387454277055832571968549867740188265915519002109181299163351853760411891487494111715218839269506305795680004777964208482047055106331021580507841953080719044451038006717429654555363612000200648711540459703944611473574383699793402586720507785613414646717281208829)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2258244445895065527899312607283,299847992103104144410398787,18905463995046300890041890715685077,547801877049350538519058486298416057796412834463633685,2258226307728559094914793754902,2911856220877467709560118792471,299847992103104142262915431,10393388745527445745591659971811343976045760933,90988870160136432526933033177126694702761692910014,58659295585632524099400395719215831710380073821585654231355851,3343439866530276371882667316409923646347322843537499964418706765271528,288967658807765583911932393,108725064170,147985203663826125155229967234167317822646874493419,141043070886504336294059607367255398353353275101680,2112594570296552594793801667901645694456307,90255888989255459886184453823297273410167161508345,2615415983980378705897968917489099830007892405425903460784581489414655]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1124294872953655860949479944784463965172378622561913495027215434216938679772973153334857798131356968149766515837709874500626248258472352080470163052036733389914454674900301580341624675884207125469230139828441691885687524459453370876327622152717842494691787312487048259511051547906408288078716607552783710685174133319909554285547315420382018384513482210674554672036399699558216591709628258981684409607594074102263584520145094975650817716009340943499429444078921695833703227994199440378119682760776592475816072876134786615273479303223396612738934441088991359530130578071933927849567715407516166596881843755346225651465001748013175983025120269720056582023283565451798236955673641958035770937102270395607833782118169922171730090862054893130357567801887807050636224950377438384302772535483225876106008588991900886568001531537731649643745104173082973920865651559990314639608213056682719088176727906439053023188197333537219760130848272984867494416081775520144739361000953434218146792666827885456414429198337004016734664883243230465604928740577122334269060600753005843964162893900248516975696851638420324009271166504546078064773225931818914494873344349680807527659734244507691873430399685877981101041609640186092977472455943371117954797703255516493791596276453763177487915751395499654095379831505324671048110216209401517534761966259857666230549862498264417188999605802803773201943378807454149373424341575155979471611625652873798881523945648916918169476358862913536939775935188720288093072738722187836543778253483297216285895129021568684271388489656397681717354553560305321314752688565676536291348022135234519576702393886464945564454854448602162042756914137576799939798832883330028921723896629339992589927211403925595737748879532904437044604467928417370659791362331014378099598585287475793781355141407806370379671421470682670554603405940681966454420541316319350824104239913588066693478943974184650196161576998727413287865882178541671940275469775129481370474147336062631852000809926728246598404802822321111001839575761180633770646657518628722330360440822511214518290910280811798588362939055603482775062707547917361042762817268062782597936628195524607354935344444022508578526018520094173165394060332435190137742700567543875545664409555890862345739314164755085550891121872965132905335704829282249282493557203064228906865683866666772358214439991493840414422430649011320138013881143401692352046032827911949927214010275568654784783320424893288214989014178911759317382597536101930561274636797164430716138297692780705540866816225263415654647579101893051075020650010606367842974239537462872570556517812005168137334169542531826611588519726099805010117439700059740576642670463730420804481746348378164316373845043949671577612656650881332305234344221714935421484024389720509761856134654568423090256302542517868030855272)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1268705601529036713092326725802055715803687,2258216636322002177876828770865,26505806740754289090557512250668570153094487835612081427594343365103604301,11419310164863793605491274884684469730076152412,275662391080146370400768718,23853292336129724693519632208974543,11107039833078971302186702247157984929618875102,2535603467923658771857493873375,66870346319500800593122270122760040219137182028528,18064600056619400043363033109567498771887248113,13158436112942662952225175089584859240571556594,89892744084584755718860701184181306567451902235484,697488512580957312192479109047244283908113530966529004,355448690080418269608760302,730226512844772807997758681218337859618259762096723668196786642281761061645944901803051547358848243422207]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 156551797266864825045408369561320556550257071947899681352971650956684915134408455203894383498379014856593839677213374987949922672282067376133468471005798622278616971502487152104930358484218032609275354106844552136186813831161060663312929189012834025490425084364221942715656157369177092293854416622007307263421324645278283495274104123718994634215924683828118613187920786014021080571253558127058606819683212165053157286348456995614784585109958684973484118396530277214600389041947238038593493636353463383443727122578268772655734834489132153261251750026718567220376910441210419238927576250764230238786677855866624215543459075097273022529331822481926793496274163941524230070006795157790675543197984004167284403295963634409804126287045358148248178324298813744997258404146229463269494007515009156279266007013920127698472153864618035241948382013668186316593685663890026891665358517291783538686265113686534862216953162499039082466363139275794835149046032053554006721239514337669462584595295431717686980935666794044402336841252121249807631677397171715338071579942205950041286970865386691939088738739407041438204731479603561333417975675171810029630233188054585153373323584428300230633171201998277706879828392337774036497386494666600169839526232454332520522122002625813573382143182445136017261676171374515782571647522568583755804937477430076167284237439266822713761519534572461131282204630915210867581956433307048361144836313624064551973330033459816148640082102230367954269438111114083979370667470180754318936600948734056317694947905151116788510642669362820807693151051718389323076385976214062794537194407797133962891956897704932300033839949694783005842668033052343909476387043982905585418899879768072073850804933658808017484973901892511478552127094908818506303443631778679560839033725632800197686549737112404792826017227625277597062438315635168578448476688850489930530255727315187099264200826627026684809571310553365193349377751287229536999324553682151336834600614391123364326300995618553737104309627208158878211524442328788283942051053146283159425780560587360754093573927950107889581997295707447376742301088835889746719710869409097196700860373455283599280208656573617094372447452605381747965207637337896594628717550355399081773243599626666991070172859745257437706402969841309797419644985567445236327043970256295679512640639576050948292502124842978251014874566219418566605792165025604073349698812120737917405751152942319500709860956563652524003516769559551264687022012134064285277295157147348334020717873844668462154303907058650904008820045872863467690463521104250930606840319306141052084977892378956521793113596136368437556219103948925493307844040836978976405516611987565732425736455321223448318912109740919183239046095481709702522724431839336)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [298631686486667226573362340,2911856220877467709560118793523,4487592976788279671437821507173193247783346527014691755328,154869909708572412769102112918449182107,275664604347089059722712477,3141208998524946375419649343669213431758632311164224937648952252257732,275662391080146370400769477,8211182136551870057461719391939342705009550976584543443882755323676059751789846678894497868502527]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 141919265427754926617046894775124021368485820829636843111871350522354879114136732743059026009578229714741554402347777820748490596352829498082380123594452977296992392263455047544097574590093961866469986998753168069331584878788205574969899275614609301500690243840871368407065137935936383533986081544455861238320823299325891876312463859474372311916890611385238693750687971342428829116753166659396278750862649898696850581441015575985829036628300304221120807921576318569306308672995579548121820311502114201747323942899691691516315924484104824889665549903183164504227104625119853013048011990062896672686599828842022007932743393249290357423277380631419655497189948563738041190515702818761401901564398543988080558080342069497988455384539154962778085550537705691543686050891717563713218295085779013438899204222039253629975971097838402779411824613963390623524385005359780337884058561916104591928769046317334247621196612399483059444671773929902148939448670072281124176821624796260952372206999987927058295124748667217332887012626359546637467595346509041500543503086271519857938135826973603620811677652533590448996129388385365204442451712559578323871823928600737795526336111384249996585180736027591722128354193582182820418328579319797810160568455733082411715739054417070074360162530100513412680557544641373738475416730008286955765001767776600457348948374311126694151862470428597590821251145185378504814325523546308550723686565877332419429033326275744123492763978655547108791099035566081488175738024464302722565091055163324851020984989311506578414095292241618083796703053348341253846931898970330830764602966215947714266432120721573826106428748413888954397192575451667660861979638410931467580194670087379260812835663142622467809013390275093112098443333937940585690165199831846841266728064428843175738310913582347496169712035552588905501020687846792636155792793213503065844867659932719483628388875007537762511920199879545632068641848517297003613386173937905799206261714533363866110973707927396521122377141185834451474573311252009930016590633204045572848863664872620444659991668635712704024429997328731824385385004432535613511577406452323880597793498632098093731745433956426111429202735082023894212550325779907605112455605029294385930869089415222205674677105135162999680977658597962758018179330692863008566572683259004313908440663316772819693817699069008622642133255376945135675802057937928052545397367761467043840301725049005526646222226834050364861591528043378414437313376701070177480460468934521310245261147708058861969112906043629487620756835085250832057005344011113458526441223671435961332599039254235328331112775782554414921792074796757666356024961768398070187631289412835965413572555411968674580719150341839359870376546742786568432830290857845)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [35125771635355364316701,1350400622577742063394063518167961470523081,1350404611154284180420484125818252733765326,93547211899785612968400955233844542188738238895830,10393388734227547447928412131894488558589204245,33945918659960207300376,1689834492015258451292458269166426199521817361356361964595668143695709809578366766,431035671303983,58658045102208309362276635167408480329531745020671503366641456,2112594570296552594789078454698064564410163,2377133842644592566745471244117,2258254117744488417888202708826,1845485298513221041307445929270369650588168673405620492632750591916709740814751743]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 4694136378440625746248317251531934318002110591194711934057388937430833030841514083210621186395846147010879248230799527033587056371442361286085229635032496247083830325590440694825022009921638852179130294827332579848419506793902379678788757506873578737850063105309900586810649131247621086868272200255622827427503296264409462656819418180201368908023086378622780399540760933728046973480903858006806241728208016551937435468746756931440698012572536448345338575741467112893130671650648887601020521567734984541615076309799793971365946562544171796746304177860079799047568147847532141987833420521089512527331894380087952664566077869099126071348357707802315530288157253761312517831184917129717525577984351324445351326680533238009046064976356152126463772168541030794850848776917607622168699375499350513549209408898637764622796043109747147040224785252299686938030048402599605796715698526648517125979926127902228466416593084986402381158925418016549635198466666628056829611620662226741247467889715475660014558957115519765927000011228791429713054003200708871628669374327972211026689381090808627930378692467358575719305750162234490859575548693503564539579904472272279763019573489525436248925822765765206891612955723859459900360426610505683428930427307732593896739032613124536392439218130041212357434267921615938723288659421995666833995756269441678257059823244634327541553419232384073590711240830725116934318585086619699575429990865519690202076261837415058493660329953573237530243478274266768670803698500806013729645802251821312492993491297624849567523459442531611846601163378047898832198006268169928322729090358350152948149563077782609082939789192903715855928885901735663171900488726664757058439207783995141274305547888323621739761845609454750888756375572542765220897796396071145065465364601858985924454491851277659015772879625299201818094067781296333919799396985499016381261224375672351278097504374187592076428352840089228061842865411076221088807433426540806801686973301379991450281505416423620007512259506620418667598298939451027571077700129840148983921631709372525339227399018517485738554538329281684154218730235341846316101673838942241973176148605757460854830265227702754080555074656340030399133176372663399657169689383684305415264340268816556367476943753180773258043795009254341684886488078925083846550242893924419476485278670539398714616213782014503387858051540846093085953658963022560854724064278842296613757603577486132562959495260365854835709316726778229636148925102397144956238952886584766027484099983339068829958368330344876852528739757954508452710090037041539094230798811641858492769824942146730672134752023624603360023255811124777642941899475388957419824304435839546881349523508771335783956455423334397223313962946150949700123552792640284002813)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1992848412708599958052383108317672411453566,2446462108965737588215557740776,3329948381294522812510216792943323702817011111951643323056704809294102,281713366740963374803442028,1268724210720977701914547415129696659593664,222563654314118629160744890471342631905164413653903502537847531086462402746838,739394514938773498422449256923707270096778390264928767]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 40393044628244526955109694449203627590600529473775208271871636985017278139822257128760680039050516688029532276522969541096389866204303698546506233962091113305111929787536628482256226510574072867104794534480950254231911844661746478094341660739675810118828974293765210461177945410885711882424318974506168098179390257171263452215211946227795433039912464527346789123404254456803827094171002887971147408049521156040464659877734625624116476138494281349376622710615605933828169596183932006317120837766909711007923040005709215267604633013860811886446340652726793846989890607780296551877848141489032548951392272524586679175188715334862962074753499340769426017731599504370451383939701785216626645899390359187493160503409071461535228100351230062114474271909195129794247291986282502037790175689370664549027241848762813951071507364879649613999388986121913964473266911720721823418971319120430067042356352743127779982907192340524726207964506915643605862524087831122643276181575368614920171302291165941979760797323114076375170918751666367472890760006776876168289045517675818489660058053097743843069783203853597093780904093319719387432024655720437533380314258229336347240556787098809640667273165495525825241234862244943229184721778752781110602052348995446164995981713143925473911978637285464936953132880950816766935594737104788933392198538784371877996081521619678221059669168376066647507580184010717080039483178213357948096525615994525726977295161827101179719522981448317902889846155919100861652861975091314518189656554146730235359921247459577932279084635968754804980058046295916926644241668687602613802804622760551414635238542749319181737508080266820614652424774116001306023584688155417979254579226283625933805536447451105855088246534268150625720455754126112934540939659637904359331251998480769001417152085152649569665178137263569413989938094504740395922551834299790635824340708740217118861654075496799947758120816454286141103055429666074561086656741353728249912120366673804924154464455001912802201013098908012717017404290379328404786468703181745793068173708419300094146787735668646426761301737716097730272159395194033494566108492425214888043177534110067737921609266892353619934537334730761303565689281269270427670534112604553135168303347086287454633861810198387674479324565342602751481701479530115162521667233887486088700824616365967186979317513900060949153009991480951943841229272304955328614039658858026364755068178496883349920135097966407650404831210889773556068768628623339632548228916166187411206380922760990778343830139908514458531380454997208597018995472872514632031797492619741719298146069020807247292963150600743703323284344367674491962009652803165168150953899999359367390367367152491933143819866893258300531061362629199530356325983069396700636470441061485190536276)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [154869909708572412769138141715468147222,256318692468524982716226084,355441753293967835296651941,483825147514065159191206803241905382718526687674805667664362691263,2101663661438999345121390696245214035008274,85142640603360836846000722929080757712875403369323,3141212298573994858927454879837207846323632302446886522370031404735487]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 867596058489448908607014734548855500696460334326482800776861515470402709466359754190725033177110536996382999662827237749569617871101360174421190071035723454955684031124663016397363117433736636139452585968209433403075149236076832493334511801027814943480391080116740346037758670870276903283929866236874902287847264364468110238924828644499385877022923833620099201521136421802254630217065547771702177013971329909663425602471232820243827514971341502703316850181294475482747400343226904963807011518305422179301080782556702067597998891698803539608022240624850733855121787299951268592650893127185386727503309209501473798330766570305837951190006223166523634845268539293338640093751037768869076232839620128225494861696664217327635225979996138138454403637737360401370309398845607136405379134542574022250138586183215384037562212118493108488256593093226904569460584663816346920803904754822019798244354310715427403283189382572813672562486709045067687247405870283445022974609845884514321059167545039948277558933293617668598751618531908654973404693266071447135863451715854480427760138500515005452082120275122500691867908002194466877607396478476915425465623472143658863419924831295215907764863069144046263138874922812057759261254948105029112110752023964270817154297633885873473994558863337291728977738520506077418537129693240476168863390994055419421859061273306737474350793975594460340939707694534008099239983027085692778599458355569137688053347441600024851072049255885744710450917972175968746125301859067948122881299271193020769621105186470563875538829755556399210330612274287482328748731238626486799957078845632121598811866093297008548204163590519874304076881539592629429353484161121219889320109408671308322172096548332030313349087882060182727809868145728022366236976299684476622929132930311547897183579567714631784896303588320108889619539209971418064753703980768907333863211656491910990827279211198382437794170408292771487175368223536093487444305278338359651514638908585420794691077650304143109469768092009161520120520301510399790580935181375045459114894219677218772185517944374216320702899231342846897579346644212982520126694323140131132685566785532913698843954851529094452779082927072610981333394733024247531597272369088995315703862180917955751901604712483997312320248345372712808543953829137051108651247028054206924381989089640276580892414005769761883528477471210091371719592039065892807828427283128711943974011053485318407167334499086903869413878972715843832684577305768291308174875420339032388658198088192803505293788749431679134215237090331688744135066960295935309179056298290898599106990568020100787868393568618480440424881940438865869703311270575254036023429137079994290091633141665052366628266338829431504375424625445374360547235484370668762963453)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [10393388745527445904052822623178739654704258058,50021660369635728248950118874807534172724820587282470470704195,2112594570296552594793801109411310361336977,15344154189571833750491386646361545565360905411,4487592976788279671445799147065015500856277615029239635286,10393388745527445913956342937461781853897252340,1437507587783752642082062885414372041252343,32248032695266457723516899030745174613454011129416512377084811649575247359]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 167104803167310916991008589815113540490129773786759341202412802572259493796141465530389261903068037190681015002669788234665590352028264266558226080845387430924045183016263400750431124884315210073765727019550115856621708466110057928570867483999102677869114717197949202682904474915217659493057081753212294211932425238118180129654196863243022211018029466571542584870507271572912386658931291877706299106824011137922484523021536685627829526424207704135022218572852597314184631228391074261332351864082687583963160324460262886848610860126984998690849380637893242354517423276201159827984216882612181695107330656157714499634669206150811224044758867278658389767299806598112988711099366706190310344099128928296184862997883827617555753098819491934478272150459942582429141811138866892190821670485892103473714923908146829721898375267198360749298915952187258478615382476963959170496161776302313625991324372610004035269866434747684387708007188701027843791085211023670672369165990867393684708605169397465647468787251922723432906486835418110761964505661682277704111504256151811858541540906500997552934069676112360439774931805560007117564256573844652265508512714013509646681780194707719862627847783439107496498942334367589713853155480897702737567743360795289841507382420474768755063139036313312356920499427831188011062245281923511813042913821653819819698545084899981443665936994494452483711737940490752603555750922190091267771981016856396634183177185485264876431383630774358307440316442565339350827511213052277329527648736659250984296809312736302801506321467107346660145833929108941579058164200301657160412856148837563120770604280869089458286601128165616899273063461562572047218567132894885202745319201076664353046990320225897709394736569978048008429701449543296589890431369042121383033460015948357996085613913853317528082069078256181744416094177284760549845590478187035247220330764119364600908592330801350327962639615476934421002323322729114812668688942291061447299988655918086787855982033209057309872880886035109588140416419545500131001208621982725347362749311997992765633051396283287281149950749667744401769723461954911393772975273154557341715107945707826373214688903533224037072355952097241283589758513505875375894536976046801335851138794529884653702310435101184324352076017698619765143216215967445411559179196350595247931865404588357504378569651275535902250633344041605771083532387153547039792574890016994285281080870864756320223173477841395583913232688664302272169081560478896143072707719188118506225501583505460003901688275685081979186618967604658736231225990645008756517450084909499188483198426918273172300790744886725111259138598673406769721349402961332852826056014737518081191271733658781481314029062155612905044001387434920555058601721105421157614682)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [256550739921752849745975264750465408524,35273904087050425130650,129357971318349705363330450423425101682919334305590,1268724212100518279491169430084576860463064,164134518123739759250121328416506823951655837035189746483311459406919230692932720687013877,6106201629324640077778145380939960236973750747368734089215]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 4120479447836633402784265511150220244336705504987794965491086572719088817772616719363330673555150327143210916853467607135555557587760389695321620105695993062964715714985240701102586387346873484307017948661148697926013016336112421438888487793646918894496862454618865810340858444319717226755892151784214732867184804858001553188875738632656111072451320065773184648123610417527680642223135317050607963455294682247308568420548152829150358064790989858055106820987154006113763338330096407782983098775121409696579251791781982851181798441708369588447002472875862795794516665542897471606708306782211152105413061511080307719769740852819753871981936097919554023721819395918914949096165675229603261006239368532270796367490073187255333817243967608630786231875841145058311889193985204624908022833072425370081498534422427140048990334175499363046452673956107290188000919729960838671230612694027225774227326454385479846888684320534885373687952748664775600539517125048603176382702153571241335213709557113214976795696568187951610892589824148543970748829743024449401948788791115753583801109170756186802886037386662160334569344645215528377278062461377458288773869361555059036562789723422216212592350648381157526601498438252924359743788921835491201217881115124109124531737419754836396299554589905558031965397503432620854829475422274917370880519937627165241969147963103010294190714728383933234764204179759870222450924890401242265089862556381583029199240565683083826514336701147360334908720047261162334379823197363577929021785589777120092948740108388686547875121484413938912460738734950841154465493528117537883032028834671584563259454459969036018428279042852848335366466085004065101810733987046789414698734521624587529337965718271389833293356099738327550003075429537408346167588746716286954286010595326544104572962257847471550931655960912720067566477910223996488099681685164182636746942279191082756167074383318398902959076410281506068274894185652998504551222376004352828711196281898411624771105727926708559219989114542816002702857321131895074430906114595982130712835979030654946684524311040795108534963764318312249051117456743503105110017617111296066563047033489894684643886128883116178432557992922237026671133261810681982110335243261352029486894230087427582914623293550850869266265877647379496852211155730439036518704644797279574247271756821736709583808834610809896551552894770580057802900559294850557607010412575007651490325595401532369691924404216101237408782059356882086033980510069334939832497025511257688377077313748589099740974897804947604334724853625460349273170456040245658552547119535510876321189108145384057126598760372420617215275465738470818556495840054268167945931243344878275430214478598602016067894971030403827623804891786078296)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [154871289249149989391153096595669016864,15790196290874439410536597027305860585095258512,154869909708572412769966804046904320484,298634047345719865560457702,14146747691536483473508819995030839615907829426207008458853933970485605220214234210815]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 4022984237889163134689309636578160632361508023528727633478829060301169729680742570631429327692031454728467372998754668802790444558440985601522690657026933945934029411917608303291410649224212310537809226364264550307437080723726227532184133214724628441573548623273642377415473938152396277086608445575778562816782287190750953502366138515911521535639023351342093401853156301969519523169897678895829871799998839293871681743263194765167306913249609358756762525867106223908419659733447505204129931476073524201511558454665265972461186869943387900275108935076811113805292346649021435786887036331652990280784302988641755602363978471223315495628575451945539503219941714551449719233839254276338146937174792469973757572677971326729340870515249290401848650525607418780295651940682135698197137894631637606026109590972332537294741735138449538593555689112136702372271406452132545514320641556757430818778370965973740649527836675112001492784283736172664565133109511539528748113031328803884789157357711350306911967241530561007451835528775193327947497157217887475632496331149444033270084631436923765085249866100607165977220637272242337025890479499446126595386832788256780783095131197810729551314297657372986632587453168070972356671866461552044123053427129100448575157067330497919805468400027383367419093437357915927080322983675207829497253537875239593953562691948624375669774514431186096919093472659142411005377631636115633524252709025401287845957355003212955941800783736016321032366283030090805442709879429486824947663205101048509642429606492697235030264225016258167857953516064901339517531518651674128029575496381460657151353782933823036294475500970796621362925294739841608139407232588222305334720626139903797443805615455491254395314367537583970369610973382177742182657678758152083280152363817154164846719869980304505790537732917857561777600513815318272523417044391352769973105233708832774773045031567569120513954841345312963864882584349257796921251961903326069451638205676284069195780942071732244858599328720836527926022074336067393926249377341101672500263055425855734392479461923192488774145761373086601154249245582492566414925273561359650515916893634863116186707987340695378420327809247823295288177944044857606025555067101044782668797764918186169772883485896673837387270122388943416977626838020951064858262221833212199544548002435343026477353366399102055474852540725643686667655159257337926629606960722856710579784447800382864123910294681941513963999846705862352830092159553762996047066464519413933541660736299839254334304862792677496988182640025428893412569280212703021474994165345705370471523690004368249626948865728620011291895211433084063391666865033778086674917906387883892948980047303150951255855019063928822828980781883377328125)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [18905018274972218355535110178628346,151546839719110123086878624064767288067,20041417615987626012520638660731669,14541430826211124806101048522692841581704340246,151546839887474806052493033145599812375,369967755945983776554345254,461825755439933,28721971866197955983070978037080894,1059665426160448773738092632557074574085586300360581955,45802246476062352103995188881570079893342133597257331479110582,547801877049350558459912322142622284697987793721451455,23435274161908610798460617404961825529834865911428018643012001944628441915207429874673,235293071152584548433954134452302078968,1965592587786707178577623279000786493989885,217135347357750910847999407768607014864478276764726267585522717002752395338751]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 40520606387524310839202057377885938663852567850654188136786356931043835102414176765993385385724031948398947037218695802579172949853771616024423021272798987642610759287689687302116194892142478987436618730927761151679293277908206561820318656771628489817609485198880928439017830004689124782874910516321848142746833631621012039619598069134965880519352788751112415123461001726595980371919246900031755285203095597276813586760651313277094947179644119630458212588879192227013679170541854665655137875342133114213500650930337949787987049374611952909384328429802333139070909618893669460120022067909117060300662117371233059793160700178446177416300800471962349819729504501956961463714045320000179761138686441346693193405749950920391562493078259749100291053517439526018841586597389219232456042167976161805162565836566682285415672717726657348031213542628077215312795788631750378433456309259845497907611402687453645461624006639907710736653708126075963096620682551253326563034283077953236488023444772344312981443531098738761060586000807359050287672017340426252421604753214282844559971012918937307197594778252440178279369608686756480028311657941576796827780379950910017871236531748165640618594929716062204382726971098300928738620681707870548356341472774473351324085108433347121635604386813629882891615158748644628122798584041302783564779816644762254343790228484225545710259654277772286525042030645822621508037512630567138446167598008279176622127163644500419231633190578420089265393893301704750954758134805125635920084018569593429454076878005773696425572175724439227549329555643178744998405777977726457892167554925970307216102986436693960760871561813824633548688363418987540565688801461619617614372932282321133770105486369598235363950681919758998459682540045301298934919561672737962682499979292613011960090855369612803754306473542177940761995320071515712375424921598495714919506522201747261113561398873828263871112445615174118270099082283616074724767348325501498010492678317006372960384319767754138426902416256160602781670653958557611834456811224012241951203725852566375295500429651921700759253353312128428709728838772336758499308770102436623169646747677909988049338947807820997897293692940999979984007170964873288303454280544299050412302144783758787750464191975747572674728309215487946548399773591185358710381700572301826264117777626909679079031279603529557049828615976871846734192675098810028543620624488120161012724820113458654547093452406190216366756878000378086148319163466759811676516628173698860687178036427633763567179273584430258473103537429619337250783650469900511398029264509614242023017018245529170928338437138021185366639734936085076688767401608860643530515743543604949813914430119213570509698580931442537205022928846283954091251783622482592860708911318800)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1155448224252225360049552070475510041951689396304700426,1666174015284822018304257465318901994316814,275667113969011607881376783,275667114005145962584106007,10170141723455928875834776732849864842546799929,375211801872319412288231809681423612159016882169913942005174723982,4853165618719209822296049253235353412223394919218517343648170994328980,201914963991998286870930846,29266478271807027875566697813053491179176137729062843133204032169238357425,533193096645138707280715234337400388414976366667057219520703260088,215354976308825467247112036169812338105,16102134479148705206907889901646509351371072954,71112648682662324097078515992077318631547711902641314568693186,30344891577600328690414754941691334,27278923654652673847739136676928177613010547485614227820435665032745149895,36454675851785141478857,288964117429286178174232010,29266478268513206227021981877202273180431762512200575214675262961682507214,5296945196465226706589387699977420199575669510033025557972,25180496128466245408668583911988520485407186864492488107250773385405490685,20690444829461180379024858885055999]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 6870200837468023703186164274852852460963526269455303006164368145404030011397842512241987031542973959103992466346028728432471879311122210057471335548556198387851181368562559696002178189077306407902259320555666620204038409254981696998253249885299676146396383088792517304405276034234906268778586829942393107811245150189117351448300094144071588407062488505811370402837624215437274625044191930349961066585437211263932624873758934192643116003729343254205102290750679111149489422653575341338269989014215548688736164247235504155000713807646242262531054043569311465359631138412663515351717484728870163503809554240720835560330139627117427561767272251408583118499588610078836288303047023765661400536557926021715681905327123636487657533282513146450686858417043249362045946393883259350556994816212311860083083800440952870127914928109399260602336239821363779672233471305868700077545917736972982995454116585554047492405684353560505715423418507049971748207888844471502721505367820232329845429381465252435951268113806007603319127473235055649257846917384816512693850519420635957939771925317015237430241457396354266584508085633666270057642517440904866568965339889867356649824791727825556652944448922473954414626070527943481511594515750426431829881380565688471060898768351037544827849447760951384916833202637729832517313943817115145044265359524860136297663192700927988870303282159931835580492476998131823572568173180842622535684343478531615507511556202472752660207830264922785504606070100683619074735655778208039488368936093633360001882122071017835526585832000304016216808690244787910230008267053408991613592195979932778615509937947538298384932924593365024841300042213674839741491098089620863031701082743960954973002343334746532411391285547850886232953091630215278304862039084640729694952163840401424933665194566133472625027005527129308552326380380188858134635412927701360772121065391283312056405169066436200221946840065586551155486457158985783939363749686480955094704760908734094404300503723644917064985596775644683674576315560802461803636657959166890551406650091872085714898634221420525322447026101605839837673392556046382305078721177790404455946862317257761298912158845642281468319048580879856289723378559364091046947957233821256678255442822602793401671872546657053486464959143551239010899356927513365390605597265568184386442355664743974335143018377781197143657229239726075940257021191697783153194366100995727467125175092132725954911506388850521141949452257675328232423043213939226511610060562852763804503968144000046405996524029016446730208034622669021036944559949283164501795235239579802731883551678672285441929703065825997991140805633956382952218101212329772297138830226709801214605381805575601281566732612345248786427804081499629101417581729998609496715391812175634405955519469964876433397911092)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [793253039761395746427719114485956474332855605484087092,3329910527859114214149953815545548932273104606228385440022769382745930,1830657577606226590632991281743418351032962754282370784252536665824076146336393045,151546921185473066001986446320885852118,36964062610933564617240031725589752041314653264551140940539874,3478209983596850546300182449290276125047593764500384066095670301517807,772310818138295752140028547573777509635528303747229680,424586179638287420202658995843043583293938948456559346335122417654,15664502253081277770351603426680282510454879963559715312490357719696372557437888325628,233419273094553913018882470596203683891260323060866113818515071405738355288063]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 3577449860918500420007727111811278854876370213469847838866840335439055384800307577082685840174755218850825266039810138487300758495175288787511024670529528608078444821470132792220410981623513284390053156562189399520991019233130230032416445829270352329195902951582412547321894653389784297614447882613403958196502337089255399080088942108931251802556896450380093486116095636423734384249060021835436798384723626290933539543827120627267769315345312123897731875565277876838740309593294138159541204188086518223101506382965146635840923265653306808747178410650355040842658373363191055071977586515777285291590647540021216795022064193728055737619027599452806822991539901578239789660856925919745032013543372278016696073438881896981248454749308864776632006377205831025439448944370456128870221616711903857350538660730713939856507480540010362037608867250498824946306523731287700591490953787996493045024485204289568811486614405452389531068466023570576447062195397016402447747065900343298629754897103850590603423635191883744947372801928135464201105492598608964288798823024313045943524294395963231537041877387651317100482602322520035997634354567779867900239650265194257354258107458390626438608304600891350136948468847275377073182489730456048362282557857753934921764984815153449575417926844871812655616789445102321682610521441764563601855231485785386040350177057646090862764217699590312050880563700445675607423090147034019157787557699205200123548771124804191164670747605288260789103050179049022527707112122318325287730507241669759037393320523364991085272621649675216934068991046683022954478478329020582744042200170291980178879396143340371043480444555334624683164681594101508393494253724726783104191062901980495541639887213961831361798745902619346403562009341315781798432685478021445742428584609647748394087576340410677689405302493585347273654001556816086972206299100145798636662385662535191115077942551391750311305001510310965731731516472443107701750743845605232036915737114575928241972153597215586729308740607611032227045939015079118033486578243016364969059088233682571779305079595254405423419781761136309354223981866017779684334533685408511118608778056427064824599412042720048436704934423635712327932042990611798886484227334642709674024099885513168051958827343271198958334492286480912670516180157929556568860207544280453621650996616925860923784110973024679725902663099174400464834827749356717396709178437255733082062606131836563786562943091850742455164587643985797721995137429829671809430281321114063736932969188267301539491613925293700385122814588614140363628767055487957351967078353149949837119239408638166344549578172137193688546858891796391445741386186136228129443809868542580906664033744767120715850977893684220785377743503473442392781442283599284538353)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [35782131271745878813428374866718064417308902932620287203851753186444666913,122303823811841973883517286295374686696,14996746875753521284417829076491021691271124924115550640279913551069301577943437601259,3329908882354556839065653220395324235779030091268130577635332791167472,43593074467134684362047657864434756882212971906327118713416191]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 4650443116399718792594984435986015575172971424964954834735942284924408666535998523877833649856198876795323163321333844725960213070741684416361345864894133962185665017451659514044637478665620843071099120696433507090587161630925916803370698057774582307004163045981325455120669328963934436047454451496037555263668584707538622738673033364086307963993340605468116126074984935332324113085378522064594510630328412743083838942649618627988892924966084838985440698709441092012128718403004717475580403186300060703800254483576337605498831335729224604251359356270142072579075176741719586596482247716672177136462162637479869440522961705444910938994326835530590312410518120793351848150557132747932570324688147774868963104060507701213215736761543531745540793377626228002713122519676066849531929702851948824704407999367796304524310242668522759177079976893065887948457061565783822729421244223710459049911079378920772586165877409590759536885565977465496011116942304964784452644100022218209712925828761669760579227015366454017271921481445775950687466498835741320982353559099010704527885645945096438021139694964724751328197382186402659478584081332896303490244532200000523606722126464086376331248715916300947690902283901905387649903488961420558000706069784956621337340641430424937825907105336453559546620438382072517047970659904117802173561706687860088711456042279639539451765093856598345821263926459566778151761282286839289860369803731737874845380046235207633020697639229715810133688964636157731328794600880921154750035899965022829750412160677966070441447952820034471171077006600725161914634441565367444511311164071762607513035166240246011219847642923162970735353061525105829822492097004499083267018834532229023888408980240600099819021877324494672497207164132077984819294943902315693813566481522642755167461198397641835592119985044987945258326339973332592281079605446898391580175892876571015457748590442852726943507930904197863347380505145108874724037918863079240020011968822428615607186569865548810843823504425459660926482621995656183376726467016239796401162991310599829343385586895774334726665187743804799673774338128214280016367807963065401096599249283574188073694062086960900193797044703801278785035096656212256955263757436137006022402328936647040164641824116243818678968402845261665189334287312921441206542383529913512527232232163592654755313512514480419608219445983085251896699284455853336101128382301041358626665097765049099482022032100308834485850340910489768808172286494879466794770991130468346740837841248411743862727197630011695927434194630942982941201926901908976393018850435116583352029357493659610917796953049821811337155835875309720107592821006919566503382243615975627982192954170934685887437908624171487225477783094148930316717808352444288580)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [14929665992656490952441448926571094,3333066190340319831,256323415105223830003673717,31584645370720751839893,10973044773851923485301438532914230938726591318,216422074151712182223170394,5591193314661478570976412456800812221070605852513250339707,43593074464129105263551293189166885453849253399629706683444155,276847711392586263004596841865326670224438240001421760705807628761739934854091,193970026822314154220987142030165386858828706711294196484244902715801088829491822362913780,114397519572579899764345758400031671344662464408108337214610742555577712279285917515541503]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 24069825366979601022576080364120586529083882415456129371231398453132446231561374143125932700664483612180770131347487662788617467973918012889254265077252390569576241437719660098692254098368462326527687067423353112425943213167777200842944327977595004615738837385847331953091525831652581696639179763098651873325836500668144069777727596528857699594647052440386994281022440524638047669346541963050124258413826226496398499499952639140879357895615228772824118089785628625911467615115678314114097704794525210348617165356534870178004076090048432790443109758880567922613635808107149646309424124347636713635009278037078581530249559069179241189539117440943047963972207213282618179122436522216743141986865216634630136778556306751152639845923657512080437014132999577267304235245557911439236422753368843202045626356200453338825069080087893678462058950722451520870322267791667717917967965695287471431430429092074060607037496866013518584906109761696857161790442180877970731373491369567099988441455336467173458639827020079562277129552974324513177697206573807377437777132507240593145504690973083698361182880366275685231412545152812846127212252403736039941393187911418021055333346559357041985987312729678553900587722041524147104898189778682172329383205210558406398774161102556578339000100077402706896348466830460619684707751370917647193893556338447312071932995017663545355396783825643886504851546856266443887544902316872416264028491342008259647652440352112045167273432833433251952901926418722973528609332000292949888543129685982313364420126388102248324038199078711138974021944425642881425662181708500054732261781384988189743557257111311861363526541278343306911153154402963381625017688323594872331130393060082456426362559584313107615282095046632821218806663482358911770647193101743127633749654622159384815401109047232472502780485979919775189131960651625629635909315141068996378324124090599843096025872163618940397128433171222963476541457441531629315138747346133101705268963446305637812097189077310397001750565215501884694873804693549513278040256756581011599130526263283252663636571405206931101282549863865783097378147176570121210031662667344807731210032761160715853803550878623240013864166910659751058036447283997365487288862721716791840899225744246826829438167147504318212796204979840478617683952172465430973104405269494745667243490075306609226087242525812671843735010904660102477645730631772316646326697548614965215910819353514344817368321435076608021711587123860539977242182446748246613785776451935525165726097321290791255294761155210540355484594814975548221210550876887008618315563734957659022462977878663307033636531405689005263550410338793476446712556015631880632985696828796487295953240803437600603950883950299552798885234125310654922559923405624074308067475295597117098171002687725253687038992597490902000477932029)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [152212589868664913825300568830930087179,27423927472144377828092074465553687,1339473032652180405805014469744675770625516,736383087960372671280455006069000430327810098603453951]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 870268433265786426589674514330512519764338419907532573011291940346468285020486899784780421804333468827513991123318377275704041859048528716427817013465030860067086834503118850619317630675730451695355643465526945018362445795349676639553971301185997961830040482999590952350996067702642505568730008452575634387259610322928851630344118942052067493537008617247915993935076460129115257220667235450473591696439250966646160285636280116670925343352137123430666094155575309527362166705258568707077541825750887409803976322564473117018040016111530994020926262111319116676522229412381700619581878243282188316575100033997873212363826853929378352603439853904811275449730733841212006103325117547942977924765221899495429277393693313610244131011663308179254586457965331764554699648623213478306481065593738259347114748814660787633203654998026486250815040010189764594087256255079079493188087410288418679233579938606538194286306854293947722060659766722555359961295024390420050330800209924368608781491049488060474271538097872868805594310821916784091364243424282834535441356637165184231706131469714284703922964294807010963152517036150572862837146631032955618665847481430155987343085974809454589912709394580238050480448897732483913414837959019984662426647758103285290887622959991885936714785343599421452793775484046172701250109337291172469609889957330686206114010092937874330689226339482063641893235739709127445280905883672156440007431825083665430811346339947681989271039400640589715051206622860491318469028162001521364827272494978564326337933499693429839126688537399913677655579714370324875528324328106677017711259249436870553422763228095908373336280024639650247569704445601320692298654994431447878302638503223705438803542184731858245008132876830342147039474938296687395536522348678624435965184735451281447834373422557623830974418077557122286213586289036065911308750793143280746617410906611272646194925543252682411403302767799524923845293707033116259257419817600972391426877428424775200063208631245556243262113537225064998756227935562411338024161010420554194386150273815990867230013738373112955345189910129670172949176987282914815736547214066828138062655537321217974867600835402725880254434719527023830266245223723690850879572140610525787504224194472657884948744536574859809273493269702090920623100287739182776755942112176070564262617967884896304113653658191024228661660786315330694952279899744788802507574714880612008868286930079911342343966058758010821178744259746435602791514238502005010233762787868705564662112465884175915928309790165179020774499184187353550752260028415698880562010241127501459688386523680573814177309415784116773371044106115087870890631142617373838478686664134687194239686698831948018697756682681010794425608786374265344551609995632021)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [406868427140691,1812524368861520416271980064408,1812548547968442908704942616217,5787265939829886268118101399961367202894445287658429312671,5640266109102264155163750970433579642781740525105619201724,96467270947911797288718475416757321200754445479613,5591091540801996931922283466195127332617112089194569887431,2099769984470629585240077790920,2099769982257020296394931597001,342301710284476706355792788372840443962240071181248448976950357709,25732811149917161131151395529777686504992167436563925406523213311073545939,18243006018207645028500155149322954540413447893,25401500347220581603433802663658318041215599016158841074601364141780463337,149446705301157028073374223690852653062177144663787,170160981429757319970445488567762710253,9679596107820574721921391313076180475674160881,3262536995492143171039521917728677480828627685995604104848703029276419,231610905177699462484587654958105451506207873557117845300107134411034558230294,1181593315597454734648982850053902785081113,196325974660668930421054877829870587194333978634119211598719678286418278444843,3170765050412855084,3100769078524146808049739524786959865758503240720801613222484788866872,83314514698632538169219359276166102507121998851900,46205059965760631989605367361793495174982468429936658762723155,19959852182778145341601789809717076,9006192136219936150265984694185813,13793137919171639298458722815635287,73780429524024416881424182432428683106,375218631751326371458570438002583351851339939969656363351716097906,222563323003258333091194285812132912123468805520088241938077727007317281697747,1002336098543924745400735640412721503052940126893855865868013908880390628940856053856718778367]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 65681923718025880845509687055590867666383867454279137381617818260759618724335215771307643792635069718314694852062414294616998841097705382159369444470883093972386325003984473861287562855723044703091773407945868593564372630993110425503237977997463950723835599011042701916896560918764007895049934355689619334518636985946944398370082737997554429782004406633620612245147022410452289280336245202658771314887735577472331278054712983201897700142078333463580214202626152170484889436154804683449188022056050641516976761995765624965690254880326383765686192086861731606697366148613875063005081866201998593488548935828148779572378881004609771472557607552473361388825372957984175480557344934420445733559167017060890658736431335353922374780297953225936028863124345646861542393207994716089271661484339861281142106228002202012076645632451649425964297121696247846170030781379199294854118261774778764235925865100691292311326019119026705462911624055436890671446873503391301063192864165024323125088107845257430754752623757889447078159184036414001770413903365698962692406374674096701302685009575019032474303456274812613635259172249365970834030809884132749025974615605515105325460951878308331773821768790977525266843738130653106064062931658456272460498331227473888858419694936740827746207205500812582582788361891261498218450258010693893512953567867001748300562230792625397849511836696161877431710713332770915452904763979258407844306753007186614657364686849812157208419939638412791972610874956044810485911556061746360324152553905466255049451412345166633034373295175272838104576787192619165563016886252358422801075093605192338767329305168556165412526025392245317324079295667853734366354965679847677467083199375699960635961177256432214194937741294517252139578667140311811397752060593676486433814497221807449916074275775665661246865612248956124477501468805194015951317117372156253461843597183613695443682894339440179910302890183617715795766390402199227371221120236841144969531212910693293907835461316890776588463892507159656481251228433592446460881112143588072950799188844645680120060394814718818696987224017420523618904688961624642227340894186855639235714102430177784588805767982336502610621318382454670746688337911036783191383283848596676681687614523505126918328523883343477662322094753723169796614403512951757167528542384141511898199320451579812890884580172912789675831068407822428641346826999770012952768805683052312861327868861019894023689385713012296924534917376903393149390430079054575234547621382060877697283144248012699723299651555916952445420971812564982438526924816045131008786779593487866488741783393718220547895680594733110872094986072962741510405841573093549291555388019689442764005387263738117355003419103005610236286509425633840103986919877490266215077960346345739907727243758346630220801978314555954299173542515291380085228116077846741024)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [36763048235829267930545120764318444292355410906438904980926653,6032626864796119876678238856521114002194110955672127631552,736400262076645608759880822882528675809328020075016498,1089026542584812817515357159397494616518989,736400263414772011036979812285163404770390248719413743,3218789189770516896453159580145,1769579311914245605703747290460594844758514,20210699533515221424938470922804458526964905612431106842466202677938778615,25290479230894886443710928000259198766569001858854167590431407699451736575]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 155704083336196666822730768840595560709353612921360924272378253488253816847882474146064919161287843195473304736962364322894573846812397156606660039990265076226168912583648948737387403624107287184805858866522143321949604245534680186318795250197168070755195878641616011408029459891979928449227848914693679618395038334607671941982109021773371930739224002560934533193169085875089303363605425189008292304664882707290317516300902154447025657862386782881138839958230224472524108192909872309028485830232817550467932453392169703121226113402070897540053724014249074006853369972114569842023392479593357653491794428021841464182746882511089998602413728950227962241728462259588351575066463781403714866730198707692195424717759929689724976844252286511209263434323842916923051928687361430881010392328477162669715302264333896854686976453524718763133362109111309011208908550522007793711814108616830676140024373898597752131751829264069669601564481912833494729685411084975938637548958278042655806619682375653700607021582461351792155856997023847966598577713227320475933676361126097176621053263955982241723828765328990559755206093017328739043517172611125888590196176718565397215568803753741726413647346411525579403382657174703029030019701165226343777441636479270061285222965165441250477384763714101929752770658348935257682383565300504457318411424388764094043661001151822353039169888780296246010436411925519144277995967335366086657718988772623234028801283995693959406973623531367934359089759199961282734022388217967593135362432978569621725672802215169262115632925333687017732507302142964617902604607565432625160211920187857516101477380384580143636076861168640738579974160877246653266219248450265532778973887774035976511733897787349309317658175902192255453694595492511538552593546824950117055638071406530043493213900194549100941021638652545041287367867467385253948834517935848578075135891632329064135832317430340847090935369388611298021546694890564776358275752412651181098560162752075279109705469944297029027273445314967416068483361941926970835719703826408259528932027600602016280723311828805661278411212178166624827173813365810316686068505285598719056413084100709222400384585649453387901628255992438067775943408168502194062462850352631618900251272347824560195350508690011116599998708344582260579991698024157277652204898048733743375993969649034683374699449415770848749974847023275746830767296995651482528718625124165861106732330843754722597485081512267694107864994691911987434768831864156564199852208151887352960920058077518254419698655769516887188637686399945312241099009540620533521880812467378108582446064453987536414332010106060330580158663239497341548317045695177102398742320005780104938957777315097599584229924195368324715334321625982706439749756585213987260740)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [151546839996413529509606486341606470161,10973219008395755421517503602542410426692956798,96835501282779415246012380211034713615465021928146,5640266109102308756648830470659615733874027851131329737469,292591631856935564833125119,378511850773632452836330602116616515899189608591511287679441662773,121636451366613617451425324559013278518,121636451366613617451281209370937422647,164174505679066823880041207908194906940,121636451366613610957919209034118361917,11062438344014789390542681703863775663940465470,11062476457633889065903361424464091767814779711,996466414820060547481502055718066684719936,10259339253750817040380813686355978714408842049,1089026542584812817515357159397494616519490,1089025210841798241746677123020975176708931,121636451366613609777327588316707058500,121636451366613610958099353019213181765,121636451366613610958099357417259692870,121636451366613618041649077323681002311,121636451366613609777291522135218778952,121636451366613618041649039939211686729,121636451366613618041793218900035924810,121636451366613610958099315634743866187,1241471713494167025865794582345842258637644,1241471712845129918548941128779530217485133,10705626420838299420278110211501401879844778830,1350399958206964688849048463486227772371791,121636451366613620402976407558300398416,121636451366613620403120593115120431953,121636451366613620403985389796691833682,121636451366613610957883142852630082387,121636451366613618041793196909803369300,121636451366613618041793192511756858197,152211453717002581022717994064045994838,121636451366613608301551996238454649687,121636451366613618041649081721727513432,121636451366613618041432867157097902937,121636451366613618041468933338586182490,121636451366613618041793155127287542619,121636451366617248803748756320544125788,121636451366613610957919171649649046365,10661024929110468715080245375100078105454736222,10661024929109738379967415017235410843079308127,10750200657405011132330838181953768721125765984,10660752669318210250605830424619359811937006433,90258119248910189581348573951407348720842092082018,51428001003308698126336866799296485861885695621157485543977827,151547002315130824012312176026154726244,7307486550957457156496430086553455868960503507051516293997,152212752127941743038718032191771145073,10214737765347516529386100187750943677798183835,152212589868664913825300392909069644703,996461097096622546792666683433578412929956,2307797106906139859645978899372,1155441645487697748977131294370275839179604106085430271]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 6448847347894604646549419589006311952945212921190538640236471696042312773941253236506975719801031927961844855936552438288137042474789749451736123941089688653044090988950044213507655778597385087156949979639793917107711920855093356968299227645999697023251594314958162315455467081005485524063844759222189084062443913831884694605866865383356067715629390550541279867469072500269207792755118085476681366728236882132333755399054007689575696507126404170713119584146069266739605164603904521942074256129629252158353743568343948500559260559456682230350308915194420249600932274065719903072603598221877565491991460198588766510192319830724916736267100182319209302766812112661568926631649966865456018638145167748685130642809462273063412471398500755445368643684031695066483883358611524452918897805827769015858253085023378936500488096864918627985146775677149494422882855380174963186125818684676144665997814725464652415935398282810721778565938916344919823515097521206559266883752011280575202790919281439075989335015900279142248850238153903630335512811797634926726708445199267798428456449658542599128286144528797628597671304871190770742224498691304167164172832646786602765481704623567319491198607642216729605124474504884968457681186874962186944469760332788500889288353049350889186121975627404044077765771130578178426954712439444354787905466960737409997032547264304971752805990517292000073457835361189541444483099381897144946937329115971068874808763799685593888283695557602427601609968795657193962854961515848554195951846547362356786552063994108597604512004636933235603566085286265514524912243583249883465336676056966796210568936621802219139981157893170231868984429364756013780422143688357940927823193053889569818787536976488763582334212820514374671483739093913391634921789610362290160582972319579538814515322190959811288385296443410122896264870727491120742672223424152592538579598002772589013457009086878956466865343927268914219001224048207324552708804468315244864721711177978615074396974251123344635199608246231094093778448974923669730073022246901527912414213103355219043144553411069190272674013947811983742126324831704838885744288084923372453290443573817357124083640782911764327717737894826014768312133293196280421219236178809927639182227038290167621173044644983464898362082335641728363025227676257601888708668326619493512115907747732717381030733459852154342190608156691015219953263565533207450339154358543525927847463609478872277866145180587759938098677337617044994328772371993925547936565136757863448033711660812252296420661752248232648519344735002997248132728033484749337059112746290534153211706167251579955886699533607159475420739409806688832873369362366981562058596924841003853049046932372063670183548948723844793961169329340477719935732313588570786160040304832964800225316030649711477385629467910481986159144369537526009813120271777639853148519806187958952413329739116161235545265977811988652143556170534034856249014559769432046101535192771171839589911097259045285318309666882045)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [164174505679066823880041271680943289398,18580499721313791682997459826013257,108890035017690913734098645857275494878815772505269,90623494658242915310899501212922957146474462868693,18905473878010743772573514464785671,3268405922373210345559902483830,10973213553907376643900585434862830019282269636,83679934633209810972982452718833057088456104637951]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 178962709538453755453952579069416446018402204752230577293394398673649746952153466822151008901064624830142255249679273930385129422043111871450149325045882430441450443688518522337383108041655655957357784386642908776625962305480601319968505579733314688913673462086272851595735314871612684662170294786031737163353757098242093019482239984217500208553442717475545181673198168602194109277700995051810569172259438104675357401320052448926148056999425881606630831035519317597787307545290035468443099334843627373452733780179907733547216607321341304019756867181556288761226746234668073138854626097059102353738923823507194417863711979949463604049194452423053972128468868353024008440494947086067165155916486613776906914991201645543656242724503825879404297405162386109001466910752623943718732675099112371605297419612661921673482112620736477086325068608680397586411404580358754821271785143234386951071197410340480086161387078693034613582698422310749817429650813477634667389596197422319184600689270910937334970767563437869480556023477455105398379610207389986696335203241699782705092876553339532629305148880996168906993709457819867108976265195342419116129401577305301633448237453513698576872882528428868513695390720688915890898689910948176800948500065278758332385735590817205846763223896847664665272817882712797766055377278128736316370685480345887108959959222722661743369451191185562350314613525408766041294459225004242802000697355902741633584264964025618951759955703268561174869019247007378628721018642517384272418842337211218183446592365969370750471436850004573275475833803520495171509473542600568023048160702007058557782156389641797594767470500732582528072779965722754002983136702272107212318287788157675233194299022370365141415681994693671149486455174300559655936457006692761698460938095440778754324355604443060460932694856187758349380962449612198879167713071913128031625514213183763670706733091633354701059330670024568333793434026243087361841307339192455379405525063407849875047947679186191282583835997537904676604643596304158676765917445868345412035967531977375749441753820102233653293322152044911845121325031181170009227535305419811796203623420760348314210025442892823462417840937374497862773344091698242877350297910155806910387212779221439513867591206899124223124847250393564693977863408835467497580064346296099674061077086373380808138757328298460361653901824574203491034415851509966827589039042951996812182521496446525240809559579149229294697219578746284695241438708576666570018426565163338023695610384923678797354871106408558227254806531032230188684513308076731880263285205633720355123356726423698376545863703515104988602033096525583366736545083223535865686579477581182914278381935627647382740209855521461362071581849736987192204377261731740558644409905919888265054717)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [2268127407386937454676266219109,14929665992656490952584385438185201,4855496680919729863120962073537870128494950277873217861387,2307798312290184488977617385233,25732811075864835859584674632980628544101234107339808378484289807130621776,8965901482736248960140369910443196121736574951,10794862068737617913591147616488289451538675689,802275825372391243853797390318,1014565277595271002686772680521267096262659933844187841768926955929282689758601325320574892031]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 35655807081460630474574349257496412823923103098605890589603722466475983040141735615920221526874902646293717153855827491886297123160373683372908441445687694763612885810981935217605794444902895334412186216313643695620594491121981107325040437605879221602309686767239210799499242280788261968733268707509727132364714116789900699772842129876727871523130683794558682546109986742320497374598101815653278929755067907993714108920810374229490543576571658210712354541420819697244282173568651031453879367477629930767362622652323742714343156424733483928911160261936722469071104246615320147615618924480768911643047277704441585805498582515945080910372031195395114486020832664387509826493254089656735311735382880535349409733807401635258904630295566419941701842938923650183296171505107539665894791167274483631042478160212765913262038733425275194814378744148020741835789077845142610074879847620023560455174275479053257374318656885531989380480456449438432756646602675402374898928789151598943435995495069646347247493633647791325431409420721934201223943149838191834003688150456091862203928526549035672688137094881985670141508796019337621705954859182686892655337021106232397367998957995476058817771191248571930084551231709189109417031453596697354087032228981828651748288494647607324560510014137212340174088320799297344928679414080117290897652051809313499854077941420668453254587275642976750028175162931711624792413975252325710564555618464629700565524280124347689054411329117669956222691616523094359729461627722929135544330506509593192892072480571600455507811593037746929677046757066846355541216619064732617666263936674529856632612038172512870405430855406530703208998092652593636137322077873858708835649008443882170142541852374000289460177431864456950607285484279291790820776045691671315543453600766302915096635454688647653795857704019572644705803830663956769955021086957170591469243435857500324269101197165174185444928598078592884017258315350701707132156803630524989294923769452605284171346162298843103940177000194269860078948037882792828351723971661099167047841761138543542528293075445452337087170010057792175528306593107534783751401269387094307641704019361747673792018183815708979571114480321201908816460777811376793201882693569125550986305186339322704988797636607020240269876767913933175542859957754103183485519970957878930711656622081958137610322999760339318865603758052592011777513247778308458639925814227301080087365158557786954859767872403662265368075736730478975452140680139805355668585433728784672519692107076622648287243869822993849572064024874044162927897837110589901236509034350210922295158895542676096583614852621212996549477951797445254703871178961375904702936924891623625265757187147522291174958222267866578346901972489365615932003544471834397239438479332)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [16308879790329187221409302615456131,67237238201293738924565550601983774088667372910994,90255933775862124063692353550919195144394251893227,10170136274950374282215215409383805070361524716,231611678281126796276420379170764785175166496237105088733077706032295124171258,3188867432400058875,90257896246906712101637784773952583382503126268415]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 35459615450663443165368798087194739925852502170227367105624230673622813440300667535277547292734563232843184290685389423338082042928077844514441032219405796927835780126508736517695746364727831250596736645684420572922355110515339420929044326523259620613077084308850739710056019231810516469527221780049229581423197312084634622013621932838289522830338626621449138704401422472244125647873797854484245532911226749678710418256457112151720757904558189392508588337323213504150292369078373125315132759786797109235980905318681186061942365224662730992173723283594434302995167236654334508213488301582671007334254005440731420134288551289306536329820384001367599382837036951612028741188849159130419118944513598375056318003547475610186172906316549593677932629505038858004545415941412126875044957483526406295385259244011872178385048904846168913389531671998670114704275175354938611743109496972245418868419997472649889101152182661953293592119764561557052176965398898051745997514666135752666136252778352909468761207104647295079908852402313158722300154976076880677475519354407856343723200049222191716802147078972018376587038032875413162313800956583890377790811000343146534372936333565878358472671782369096422138769139186480705160345256697631019351792783106314145758240003254325950027980622019659680638666466835633435116146871493093322348659277475859707331050597927401103821733340534591221219633384921515991814813043098552923330094878441924029959891358182903294565270686913604070183340142200962419351740083458335522605004559656893045113938202839913280995933113517973414857835094999879477852354369763975602547531605230214210013959199926469655331894546670143308620151329544150523964343214617643629068441850484194106401742648039995602410442050083261130337429660772248494688290968810328754948552523945375928211824655351206768169049999801184251273080092435863401838401828973259947122078902726846300278999143773330626490277053160754390194466494885091829867999748947614181428716212517094695537601352332713275512836097801149767395795186900744105425943550642358911324764388605778918481635802591459618779481578942928404326318977861335173292018645396825364073160210964900754079459668494910994848726762065573663885071305813265219398995629862589612884002002545407566795696309422679789338729410753927247209948343259024258681191695779353853292886831318740606239442507808483157208122205820992752131585360840183852470763415980685695793925471393734380125117510798336242497956605457175128056476813070700550664767180131056772994495878193714436785040020967623647035606619609803883883259207721341639361020245452347749553015988765410831322705634303052897973957939790240661655395941198249473047633845482112195561448146916034792312640883313827214032111219191303064210904880157530916794395836563576)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [85142729958805414152893027499949258873679922100865,1822468993244200555712581499716,164178562666113031933184521682490522440,1812543712265164450188243794762,7994044543033525635742968636255794335686926258628546755419,14848199629713575844616993784757120,17606944060338511448400287073074093,8921354437515623216218492124219393756163931056,398961902550824314259045297,1089025210598369696695823238763301195774912,552936338970730376146727001475340538359400073853787198100232141763,6032626864796699875723155325623533205605501979701855615941,869110372383305872936450481173191533848429457416519794105834288371987066041715197824611713246676606450669,1089025210598369696695822770388939949243391]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 1383742360128769015772865754379987372772946042096203415420160697198854707298383438004867168105279127934823872281254873132701404280100730985353455247109815329742030383326731545006758662479914294525156249998884620387864555332337252394027295368942520913937238918652278678417786743189235964581060225560344055991102285921365516530902971823614282332292950526686300086567647652951748473483034683884901253841699382824849506475034720051043897228453068064740925309527142942734055955837543182024774139801578339579453709710828510525782210403340755433484481087768267837565893043529903405026904009474746585473521482549083518328361597194763581026889986060425753357656403823688999600145976285289374263555998016403060148998696090278428296298610412320634944220242824140707699569961421077746083234066848894033400978682229990191206044989109339901092474388801093937089419611770969498509555794880621471071974848759716381222073512052297431032776860549355204090751402776493985748143538107735088797194371137411588836275220100880435987134171195056666374274879705483521472693788185704642186665370495993526405450677504963542406155657246827545588439341121177157184518225783979651445278048434436346303293799566283748612740806788418719875287719004149530025374620187950629119401819046572530980665802671719682850933527274191765748651557479443319057220612788560530554937850347637509066004721452427878659336874269943473966205686754852531446953017087328203608740393360636105241283000120948967290877467151041089456131892368473584833625953669610184220538261775220458902168335115469614349589507173149912366089002683551550002699997576708273023684253167248585306675979109146764962165356594730314532774530085414584482376694335043345474661825960448342224194448809050005776932114360268505786987727780825645789452776958004144693772759359500633842447738743347166302502905240184888788582314815655472617580307176239868345971325054271165430039313421003086673844211518792093759564804376958907047915605461995167911308873515806772982578945761915740227468037291590673631795702010535652708616183318907603943740826887578305568493415273243747517999107278331710477877953615732879108918619704618481259616369266103175424314628940788621125074706585144781906877765816311614786946069043381837920018275334009201990641763202371433852933421601184962136843775527912003891566893517438785224322396678979097402290854814436359199439343046960385021634472365061436468041553850244753001556478067708348965719802537608229649387051938961779242285666919238230994752195087599502632811406373673782942953342970050531282074879681992975114312180585965547489277894125233778116414596438988968985390085651840222411566070734730056435921484100963257097058427954446075710847822257304461726923036868508633731177305522922818984623561057486903815712956609190292)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [1812544921190984064817418501357,1812541294413525220929894382830,132938946189060462881648858614725115121,132937647807836699431967417815660002660,1812543712265164450188243795302,130943805784443927056851556250373520781,1083590000082052511595770848093602484616615,1072691656986164656503212420826489938279857,14146762537348910303667093294803608346403024870573956683974286008938219967443309395427,3333066190342553060,44176434192501839807200069644410426781998344601706703536579234372445044223]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 1946826802852942283296091541650723357502314594976640390423504257558649137109334126924118998149291102184265251339901001274462795711131098312453519837540105720223773175421581509471090087537045349651443511134027004350322247593842637343366559071183685871705256494795654718991325403000883018696604717893788045407329393936087446591292141698607096144986709256277007239071587733802252233669066130381314723198895915195876398075440611841292813432212027680093607787667653413038698599255397383187873204157041910661667233360908170989119720574442160404001869316758182221621203010488115831908519785473140134415488535849168602655174018901756729906962253114396824898369767420700458555646320319553107148361898084567268529937557004204028477449033508320261640387981434396652794187385573226221427421592561431706455382561385438737301630378249200489234101163654520146828864787773344329705284868970063375843961107874503429968284604575100311347490411671919391504524860950604440672922630393129829443910144188830771735413942129278227585133508424458116012849654144516052873680113764049720224902854260301091302971409908923843433105460797241743026990355866988982004012946170028703646754458354629985751906687809029936008710790694913775588392403646430398038676241281072405073344180060726587489205628527796688087600436064117689524187562174000759403601001064068794817570077735917672561193111628375899833945362046755261300342756617522165389042785276002014705312211093454559668951366937444313631432688457417531503272888578287239762217245967933455093089518495636491075710241222513949932250315794741870660649742755973804693634298532893958727003170467138836222670648125596834726331505329690479685366158201545445456438273085386943097423552398743366853477872035695029907543820843437664221557729710256644525172822728973875229605201364832416421363976486728289366381042916806334993618393695474286112017136231007479708712534637370847348826717615098190517821796600493278126659191081292337237637986534900161286514949771175033716843726868509654599290793284167677978555630068554329195106372542790019418355289456179235096129580165755987019626034858508402432355754777510641282085806685416527641411280171443562200250482674581207174526397976950308338037743942755236579621450773634411963463391784541863197213239981323033898035791833112745158588219544036341996193200315631271206251726440903159230508710896919298588211440434754061299571132206098286650499675107807363714476029739246291243549686144178669677819379105943266649585580225193452197067756584109240304473398663321347811969388848126468753690463102470238055420113906290832989882680911647221185960119614600463551673232587691457701926573603521102833352125717576082727051318548862003076529529008660636763807980755428728277045553510138842208638463925)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [221255416120791061070643068]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 381 s55 32256 (Replay.Compact.unpack 381 32256 2619990535936537987309616873503504895882369887486380441485264695909625373250959580688849113247162152736817355462505688711949844704434979928596396324078198080356490782645031567725314034376865851321405175305228447556880940051797431083486746642219820877820645301549999977827856775382366231802170253707986703092514407594045205302992291243969107724485216494035667130470082619080182190622876095275824974945363881934447596249177004003145761676530561252651144831280585231711871878763821818762916231457546979218527341770891867560955447802559179684980979539254158525454043105371195882780460920149924016886727162054940752978449500774944994960028579849637854069242578034052168095243999442221515694360789317109510403228754339582130948580054970577236826995447366253244477594823177368869260772610661180928618767285287504752494374856781600552092277476424366055092451173141215067921727379357238496544900162320400068553992222948027601661490604672584454835854301000790545822241323833445125543981322849431537770447825148462344603730739368133215433783601586062780710344482839442497730849561648942527347811388457812826815147184104526664220158701686151526012493115874500951767258313520779796718495480331986394258456463914800834657436468110640728965226819999886581989423532751374521294105463070604180989864130467532893549297039576828016016989880774049596220044434211184034662593306921677270573979308966760432426323488475530136729930140128475952222528724797313610919457623148610691506001272009778327490655664348699557047308993903871369226343778023144408636851345607536607910246727544435954480523719354382610196024248123616032022161103252547176702821356109739272763507377719151575199677725492004398642616193971872055948511906300486785950941556426216848110985785973924044114772491031076599025738083423152223421293747249955417816023442277002039403940647448412111606970410488696268939468373708273907924389371608157265529321263079289679177528371515305468500988979592267829697996104518377943828667517965843555958730097356268744676785389907106338582271630157914080344184099187484708005752794423754362907200284991023721940725084139384866983017318748496053655307557289860684)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert123355.Roots f) : Sat f 12259964327685341648134688139030103304213676176964648960 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32636
  rw [show get s56 32636 = 12259964327685341648134688139030103304213676176964648960 by decide +kernel] at h
  exact h
end Packed123355
open Q7.Orbit123355
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have bit4 : assign z 72 = true := by
    have eq : assign z 72 = true ↔ Seen z 7 1 := cell (x:=7) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 8 = false := by
    have eq : assign z 8 = true ↔ Seen z 7 0 := cell (x:=7) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (12259964327685341648134688139030103304213676176964648960 : Nat).testBit i → i=16 ∨ i=20 ∨ i=132 ∨ i=145 ∨ i=149 ∨ i=183 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (12259964327685341648134688139030103304213676176964648960 : Nat) < 2^k := lt_of_lt_of_le (show (12259964327685341648134688139030103304213676176964648960 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (12259964327685341648134688139030103304213676176964648960 : Nat).testBit i.val → i.val=16 ∨ i.val=20 ∨ i.val=132 ∨ i.val=145 ∨ i.val=149 ∨ i.val=183 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
