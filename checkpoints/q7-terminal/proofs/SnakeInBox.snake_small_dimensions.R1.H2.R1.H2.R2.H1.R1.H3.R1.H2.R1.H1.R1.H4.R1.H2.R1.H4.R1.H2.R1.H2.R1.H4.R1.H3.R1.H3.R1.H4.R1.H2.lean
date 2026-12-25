import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
def a0 : List Nat := [2953023489,5100507138,9395474435,17985409028,2555188035206958122131335024645,36243148806,39464374279,52349276168,37316956169,39464439818,43759407115,52349341708,39464570893,234555518615963271040208910,151735020720144,46182978195473,310099059052562,327691245096979,362875617185812,433244361363477,362876690927638,433245435105303,362878838411288,433251877556249,156133067296794,367273663762460,437642407940125,367275274375198,367277421858847,437650461003808,94561490014241,164930234191906,164938287255587,376070830657572,446439574835237,446447627898918,112155823804455,182524567982120,182532621045801,464033908625450,393666775060523,464035519238188,464041961689133,2832520458062155422604370317358,268409573888082166671675439,354084893528112,354083819524145,424454711185458,560802207469621,560810798452796,27652165694,28725907519,30873391168,27114180673,27113132098,28725973059,27651051588,3505984024444309669313946652741,62016098374,63089840199,65237323848,61478113353,61477064778,63089905739,65237389388,62014984269,65237520462,292594584795459331124432975,230924556079184,512433896722513,512433895673938,538822174740563,503629212717140,244119770468437,261711956512854,230925093015639,261713567125592,244119232548953,261711418593370,525629111111771,543221297156188,512434432610398,543222907768927,525628573192288,525628572143713,543220759236706,543220758188131,508027796164708,244120306421861,244120305373286,235315622416487,525629647065192,516824963059817,261714640212074,261714639163499,252909956206700,543224518774893,538825934344302,552021148668015,543223980855408,543223979806833,552020073877618,534419296850035,309521907705524752691892342,565217435881591,565215825006712,391707462333522993746317435,299850058390672769097076860,37635862051010148536447,3909566533113974915,2149305720667533018003201462406,3228691500125908584104825393290,394127380098167098524766350,262366273099693114425217176,3565411190811532018876851425435,27423967107993678410942685085503647,35569610511186507862177,2278058739635701282138912624804,3010881754089642880998727749821,103893209349,384867997552925,472831075520798,345288263438623,481627705282848,11543875874,13691359524,44297195813,44834066726,415665598402855,415663987790120,18524246313,19061117226,20134859052,22282342702,52888178991,53425049904,54498791730,56646275379,486042933825844,486042933563701,486041322950966,486041321378103,521231599571256,530028229464377,521229988958522,547622564303163,547622563254588,538817880297789,560818315170110,560818314645823,552017926656320,742375611565469063849598119616480722844732153638851006,87250211265,544510943561331358846117634304838406902213,154873723475083778364616979844228583885,278084965860554613538886095,2951383251211518346424563962321,3030615041683977281403305497042,1011804901291769861645942539893589375908964017780167130,288964117447304974730203612,25976132520603170509278,298636704595842725539156448,2911758293311394482908422017505,281706577456366148781281762,282920816622880516850651619,9655417430976418862912368667660776,24827501724967712157975642519540204,292591632992073584747287021,1775128179374956497860957062638302279111160,1764176004330764938526930398198276416639487]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 92832503699959167593403245384097856909623050109924483320916313987020979993888743003792878358044735092335558784090014155426567144617787720894494494194510142102103054487129134429492658964747176364356443109419212271997911080793411960158679655034294722694223801221420633364149957745857228558283650899406335025863767609039267495166161801789580401691861772709400482614256392391640789602334163297323987935955715056986577219023034772595995041537375761204564947482929941666079026553741654493194952922458129578308546465410887143299013036680225551111088495429294696410166756113680564654986454222994128077318068671357695741872006406233645221589465826549171712554860429318905400481020536091569011819135285158096183593404272728862424959785862049225446400622732872300138258760610595534853100443167312661250476984401847799273319096367932941905362957210108451789804343066573369549829201247774682561236435386314765558257753401541344206247955044013655794808714423296869122523607710927917911224942440733178798286099717547224837378477734944997759907421761245948262193551029872487637544042542620096741980670215505007784538143226304014494446137245907840863732631800009459861884705773575335130594520833439301890272325326163678729528555826339136489326002146278399455914698359850133527872673058646110192469367678533985346312781859310177640170932450730657111772348043087344715170315135783496844121989123996207710625690355130957073822908826116137925207558855525908053399445942951163826987602476001743059733411157404558237585430536864808831672420695347510323263015639664365852868909489257093618942230940339464564172475657858927508861814798004280329010405725962061974880829483253171872036813961319405848930245975095655437975049247618363184386780926448388041863407525041498091188083890602658365228550237943190417268936386770431210997549539677428022996307794377298814388153568692216545965956948408738896582688804189975814971684317657336637519709212289451512458167977704914669109595747290170438000303191082782069865847746571848891225415021400466230824893808574381441418617774677247074972722085929644561594122800570665889768435468020558758751797687602383132843519830282740321883361517539821044311768509964197103739850788139590801022926816730863851721886561268945244352356908780145240334177753701617682209023830730911919044832591009101284185427440640367349311877282764655068850589817183521048689815893719472055458992274673439595151753022090423794421776699384191542408469550157517928399266357258879524918796416598255301061101717615584926567007737331582207221114835144649383315611868828654081794105381745736207942378120240669448720550806853042010547708604435058917010806790312394702614721603768581888095082519818238498261136090445799130087759552097436573289783228251431132829673737003675940301704034710072361628205514671946700620378842370193374564050846955762571177736161370604666238790366200197758995985244843860314180879646386812859755467168715230761109450573027748544201245942521874461076893548871162315781391858931861234799998349084895500415781958141492089888079587551366655784273606049796225386828553115516294786551256348178511209868517793587633063016218858351810425599233340221749930379703353006549744670691897940311615462827423036695410438936627572263151392187089363607999187385892385812863770557118480003822823816730030703075210742040576635440293684238750835706764531705118296584313345874363549213981549698342664747954225502143184715782668374823346930351323586512144919360665298455202516829624679994154931505595174281111992138372806102558355712529929577816011133476044936475337293826)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [215353516153657822325737289552733966848,461800521437697,4125457806428246640,292586910049059594053423730,108191322838,96913887959,29207848475128070496804152081126126,503629208490735,152211372844882291399589962131404395253,8288705751016268302643205399816251417237912629780041306874,87787082491,394139483107977440411194113,262365978258065695082484483,95303078661,444206187647750,2367219438898717858919283364615,19392261632577077708887936091853579,103895569164,3852592724201769602497705612046,394124871142814690421445391,131549688093618123968079016124819730070311291523857,252695014116704481448235796,108727014165,79097585371516005913511207112299123483,104432243485,3218772259791005426656183915295,107653272352,4287675363072971553,3188933410080264997,18661966139872606074480217139221292,435231005953420813896258350,96915919663,3639086640470856496,246649647148736427540615986,508019204363059,508027794297652,88862855990,2020563584686955345891461141306,246649499088395080793559869,2446452440215818088959276290878,238183772210709203681153855,238184510080472146426073921,2961280731619646329477166076740,104970294087,2961287990045044944043670704969,3238588973006864181585641018188,2258255326671172860003532018509,3565394265407101325135066698576,3575291737255057282084552971204,2396940883273500933516998808517,991018573473687861986156003074168037217255,276870874177907632082457576,9634493667940397835771107200228543871192273898,355560526787266587163624590156291928380985468672371338314343956758555003065343]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 342343352230128904613443405824292536428460254670169875847021360468305869178169454725612541248440120010466997239181370572063187980824361674847401911687359664997781119244059910810641936845336155022791271452571183722945575319433867165692246724386942794366201974032126684728225352071973360073474945471972803398276170960982017855567889657810130550944022544181026908722239538816810135129082301104397372439236949276767032407406990651148510507870922981591348993288596257317636751891083825157266396056731865633978769481675533976293113827454378185351766448951014035436371718291721584584690532316253872455456874287202370822694431665652140400338055448660827672828856149127949527879279442165937610263534170577014036422908970730565105643187852637070756810227106574979346200246539909644479851316512417990624650388803194187375877143558094489756411375384209021767751094735803636356809964159959679931657493354683718437173609507280905909831723936250430751642488089848137829990231124800538689396681057977048139204202824971788836333204230174018018196654706759683866929132470125820779538307986848983666476395367560548777027083631266707893492059793904578837265451437565330462846635381777068334470156901394227193757389277566027183496860099228794806213823677352769281911820432629983100112263117169304550238309159983166083384496869314204367639551582589667152046838612108980236737071120452658164117422314975386090814151022894723986043549023186305407600206517351431111593593349645621931358532148830535818763253359844377315899599367500891983788215373720678665808228765253719490135586453216312345151591249572981464036642983736815757534394168405202108431765698636157894727458911586804894051590872419047697267466096983663382357906598868716677771877319555584300257557494298392477802765670761595184474051863051262844820044038108726882668958569948246709818379784527684638700768628432090549225457498564332595551411598608795224556496201928916375466137336346376321867457906579291821453710763054192106823178223428076001433277453670988247215015625089672497196402900722697550750099226986813019362757544682317194149040500217969985559159412368145918773687022314553545390549609060041491201183797880176128033164103416704949630025844665105144987845933747119959210289543845072720428600830206273446674079333699620912545416228486348505594447148222523446970446774910078698557710874664686298335254355780776887713428006313431670556998103211023977661888380271075922971838096548586397131937208061961064970280262498160835616931536106431603671738579251786962784373531546579470242842524226665208727181667943373461522046830767327626706494817048224101710615092795072391323209719697954455342384739156623441245369412311132524573808636018349976348583558975983304420095664209030991234797288072471181411713571899439237222357407686528537621485573143070782143087846320913364001114605333735590452483544098335968285532179694216758437571641081136337665428797930354035854171497586604097317441956416217603809330439829196956778788)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [87250605076,1178645867746066419712233215064,298631538930970957227168857,609855794268313996819993442015708583171274,2149304513069284448745956087021,43978389052778664531183,70455412641155103647765980082675717360,16633527038966778841895925552878839,220049294602658404259009906,252695014585063440941028729,26286993305969017687082648543335803,224658193253807580974907175823156614531,620742834869557687781642854981856970085764,299850058174499990204519813,299850058174506587274286470,2307798319817230951899246892423,120973946957208271847729075436797728136,34092591630908427310473,26123742495376957216139,288967659726572479690577293,4995938666646028311466987848407895711676503438,69792745804098571508407034759659034002,543223976629665,3575291739173518665738267039143,694485491155014903212743691169807416906231172783576544,73449244722387721737329119427152294487509067798003,3822970418975318551601313289717,64679253622016216844904987465818003086957393384959]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10913837291748083220793203621434306154057935833908586578966260863614013455647432908091296033704769192786465869424884538957002792030810495574079555273787314274032509949866566953232494657630949079306340888986064738658276005613841069618229980422097427591315739886875053054360360636104722274800256405189388081430222712301806662244716870376076312471002023955793617692697722730694916281165047006970188984935030761684263154435942804463230540379022284208756533303810931241111817808600434255876832488570035518952227956064834872630538320320319541220451838812935213244137764012234500567937944408643340150919074586200653228240426946721791302291055819259133238406340561783881063831062024981962428242336733900873532152505759443956227372095538835352379523706512798375090669403912934549698340466388443010982033700668707866341886429678270714735631519085678986137422476962249310347119303100254171002087274277658575671382281218105600455349239537591756003707284151941047417773159393783162016298470663655021842257978130489613688841749969530853734822909726823514056985439784622012620242655303586063255020020342692645366781216054255623983346799029314481925429509836929971036208779041682041204007822887884791397034066053222038910193104011451127994635332347499253957044348259976091914006848217551286408679206748792768833879522598241916947640441091321036366161157926579701850795241566263231004738754910123668345673791451494426138908994157911951971977875805869742203896065277687582984089622728568954100188189804477598761883090408884773622037587500096377337068183552721791439047120429186793100919510018482720527063695150383443616037471258250831510864647432795837435392413220956517398084570392796576366820295438548105119768715975676634067220474984659587290876975331602050844528772705600095346881599175884694698418723971587126665810226093607865578750533771473996396717642678528062516386397252221509836185212783259807726712269149517695967750878012962330671681973630393707400431751781278253659263442968846704015967705771504648207228938434192279723303517848177227663988767583213133815259802475544356626329196699018404461328621888155253604396965728851762187847430133613956793332592077335818628617527417161496472834301979201272560874524849189632102931722001315184820961677414984667551347575238706417240438682448728675014060588626207089669427191295412071738651066906557222691497218666588103163655506337140945445512418809187554332149363715715428365649217533943160480054697855606033605274774565648655143415794162234899531601048915232381779377501200236129323337009646928978128930615871567358244822688870467761670350990167549214405276159812795157147352214500416803476092350512732370418456405556952613638628606693272327674310082581872540026720584975391853678664004028024342891352194351955153264343948836355558866757972006040903697452579806417810004962932063587426890554961662283169268300)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36454675853984705746555,3218779513788681003197914420862,11954288460929880201750736125714223109870360295,609855794268125825097876009797262955157225,3260999799672674026,106042005231,73780429791458155273515108783303628543,288967659726592277073893121,3208861486364454483650714965762,83314916128390298670007655698487551218159681181527,5591133446073782427972085333540291176481454838873216849760,682518716506856469984133560389006273799943103583688549,1011804901247103064287500659157257253080799881564952475,544510943561331358846117634313635305297820,21418937643279367284504916893308829,21418937623936111358741088521361310,21418937643279367284511515036915615,2733434475017242671953838774176,2733473164185245202239663282081,21418937643278924472575155316660130,20932100384415843802488248366995363,2733473164185317259833701210020,26286993299924388589009502669805477,26286993290252982032092469272156070,2654235329083778272703323379623,79097179594558823324978157113204479912,26286834833927953503417282184255401,22393929523869916151572675453949868,398961902550824314258921391,241811287485226657859704753,18905186692850428358056268706027462,2307762047467093305426790619083,14767327509424245828821426408691664,281709233949642350347458518,1355839823374066246849919258674951985862637,1176094954986549707261124095448603726911477,745374978345348243279668729059223481867582355698096125,3314948399619020799]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8505816320969517321196989155310015366400797091905979860944637689712083937697854376460903853784869925716074249289439510327412812935360432305473322981060874707373044504920263500384646068584771230057686140576669606305680037724784782889311786916271546817271138753331130154284472632850678786840067081770566199675627722004449493482032865006862681548428491698103055275477836628010557933423942731009750996050464156263647488216207135930982968767268981982272557989698590780913748272765855750835769242863301615091233593174460514082781342465273774041808125666581901105039974328843173496612684134698720683671609369553000730632934450887733189574004809278720141633942722779574677915314380649028646321796802301684104594781217044221548741809436481483348598343575914736555339232640047536750112271701548692994413905919967369854787670587901920508065367105385134476258434663490614369534472026408113155691074843004555543718028312688951778216237171557079559614301865331775313167553506333461960936126436956703600977573737739683295027745418513375995903303545932595123976070729267462853755953437266126326261352880073425725485244613586072032689619375159573725487873178119113847962162930089329245959203652441550584229493315264850209914009849393485449455858866522480708116580186300023744656134447072751356118766548055025772188411912228268281805669123904750952349159024018121711633680433413956661814317882323205183935431106784824254956142856811076627323413523103353378215680599747728792572589537568041807358040815928412340527863481221933754464790712900898443223296487266057937476480732633597841931342533342424508593801740371561441836592743418241911942814328486218681867305938704927732435964068590233919484942985942137305361519021617892348270436033641850897292601866853407163567880308844422652466233664466550577158011886838134147772942601584713377855102824675068244444018876449703152367706450426795368654842559932521977943089439046076033987679932423591716006144879365887433886575486530464117102993147861804287956212316071732967027611069282133367669038538152563846961344220384911177117277514813748602597883890479157482430506933439939375773863076665982696808977922044108645757437687016519938659004135937549711638017826058199099446732910379376988692115858995250288214780465725449678894209273653076493142199715867156087136059072077372623443883866577547721211654253057344096755158953199343110255598028744600923294670406537744974206812818897616740195788432104656617276204682624247142036419230346278790957769893973785043960674645289277263255385960912482432844180752353742501353778600824457624703390959191291269528015356631462963614560068492179801330795299594110865170816496859856194427820094016145645551086365378810281453158092021493343535236641095052268514770079482509387513147308498767603580453706582618426810170360526367998639767199322136063071671155211316037293798000873863976009231747616366285917463747494712990667154081538262495169670554032874174800361776111610728437001492989)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [7945097496197764512806436227178176088250905485984401889346,14541436274053201702067467942909499154259712069,33650626639592241403975,2258264999701097305330195503180,1268705601448164592793256865162167692204109,299847992103104144410384463,275662391080146373890971728,26505806740754088468555150518757874464276973724309994036626239228509329518,1393958760359349805357821641196834683852926,33650194223650679986385,11107039833078890430066403177297345041595275489,11419342833300327140951480471533534078157691121,66506130668689149196114932463329710453600532470004,10393388733563744924593994340061891772677527938,4995758962327370800714675454701978925979081153,6081639794667714317993890232676379707279902194920644319743]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 98337926229060409898008275621929472739755511619890025601951141613664317828701960764484311056838234306979604394966061523712947200029205349301041138349769391621262142057278113761951504236767455174382572374092277925918092925347355489416671853780673105490532650561396344563592716690230838112995133125808065097455791297864978451422076248734193447113894880849846155433536562413348622063787194917931265383954946840063124654041414179721635690090821488719218158569969020854914344028463807820763816390094815734021621551281433443476322641937479797319956004464655029820144998298450910111266489540336785706595158283402846637251132155480840704008805447622023328571778495919944035475253248066433272496436708617397439504391348058168530057678287437557518419772278217969013698628843343881544581209862759978243334578754956701261703897917140607788496643944722298312215615556041104494140757463110301133505263116497456148669975502684266538510981086696865227666299296635680197326095988863552418322141555615858538063825804620803109802396582286283266089629073426921244561269207279423904303639822235641115986683072525287875994799664773609739285148993136938508399396868049148949503107647511737404839748592514678994148014956559031783045079786630702215002829841619953416486879107206092855235482845530963583972700484470309297300739696914918834235730589861837548165732363933475987557168617771547019506552768935000622593634079610889102788395265166199908776975646585392285497468858878372428490307505277196043158810768920308261710874920143840864269428953680491307624622210842073274260142762519975753882348933706508245766066513961241044819013479760235069507710626217551664672684799710899853525251129617599435385025686247112106604570968167152880787962868781532744937704568647073527269391596682527346312098997810368617185938811630452891456114021688325925556441880066808726914055754850121377071273502067609484183497177129192748010504822140460095988378935240269525205864799653907499628590590172778130879272520594987311072556351483424406074435563112236866397495409449659878378296622404291443893973117686153416767963810994650116419363748021673639417237988675901386676615263449891794278285532769177738199964702554724205687573886035898515246234432559477321516106723915866174787445782128069219660403358315371959106881979043403023448687531280082436338909643594580297494378569888964776589008324946598566873629050304332340059289689447046614760963057262125304862552194345300122532910815290489833487982368876978628423333506269922097146152899571159572503480139777263529514703817121465445991705896919054024131540687397248821212876166708903058667941145937912118887212684309208771357215682375682665125626685761198918513603438683115882364536590916036495342388980739927684991910279029767845715681947932259508062667579807212572925760)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [281713366740963374803425825,3624900013576308526412368124450,2307798319817230951899246795299,129357971318349705363330450423425101682919334287926,18905008402887220352096783712033335,1241471048474540640767476646984569240066675,20041417615987626012520638660713081,16102129051912582764061966154180612406326270599,278079799997522262062471826,122303742939721670238233587990294600348,151549598602244432165632188983403584217,25828450356262272015077,3572568148413943829476405655943555339083394760890362641849236490459897,29288512569496215409003048535890690,6057137825677444153436569685193533644508730146408456592131,2367219439636569596457931774725,36454675851785141459719,288964117429286178174212872,10170141722792126352613995459826266729185745903,46205059941821601973043572416944358171482160239405431624375295]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3607671610081044485218713313173447688111718808533132415473511568904388850429374196282875620094087207487942002707238199444468987952532137551166837474820917223809192799712184482294736871975562610511784493570854830529089838568415971568623201736787180047259654937639304717361914405417413247080565226955097820525652095399504850982132497402414972095944005025163122323452769688317699991906696828468436306956655891232726139351593911707265403330406403523854753999592502025104655718548866672484334646459221140933130781071742795985911370538643718796118370418559072862558983261737319063741190394203721167378891463611238485637720108831986315172636550381178312934695852800815625804137706279306001917333146119139026311877811854196772132900249526011844353115407274134172751654673757151733706935028953172946977478328275984102209340798198419696560374884709325813874253800313450630900824562303114514936612130346529594700589316923122654640644249170103348708735362042770799310818690783227516742251635246891120274608571495912056807046138623453590400872119314558145501821752829764841553431009793626462256407976851608931227488419590183723308006707170431357275655077128159870259374568497243639898755778505176924774653400884978915959412658066074520168583008888155971824162578456630776807036131596512085362347294736644891939907161440649567887873943823272438931079134346335348491908850502071489538817534069208635809827682587533284878931129403788660078955691670743606113448383993549583374015756805032171012891654526479715273198967682985158111453946854452326916411467355481067847212061509791217884448152252947064723627894603907447410473884798843260666163584744443286988176804424208121625023783968088923445471109038995992264928669183326381049775620905679145033214446154582890773118726552523859700123967838022464448963326042057550159196589277594720570872411283060421480458602631890996438842478870892721614791451220538032477613987017878469173843311561650561172911363319489406336273735528421179161555908751869563582533686379969320471141600908747319443037594909211840219919664810828124724832160529630664306257749188515505095552106113561979327464267988782594385713593285638526955675271110769415709053538008490470251337839372470174486146601895464610379180267265425846260316422637681231687398868430003911964266914786913125568196734160255660294322206560486418068255892424251268671977406595899694364342966160138473943755667514735131638986240995396015269214969370732268857368543377351601874209643705031917922573791979595944272847657392533954293128491336605703205577396470512922181663959646140022709190967236490446012761586456673344568484567553411086604765991668205623171912351703182108511685013680185756522505783419432124613055313455474796550305428578788518118332125890528655053011836385856842891699991634467919001144819590448233045100344289633263925)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [14929656120571492949003122459975014,49418936054278247522189876667495460424704379277933041718566386,3170571524554137075,23677789081035640852657956788298450442114669371117426416347335936195011075457648107007]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 741731071239114376185179728839569702202088011762710913495438644287392732790734457297002863187931704863181281692986064187389011932601272986872577665877859848835438634645947717385950998193769528881979845891612580731315199156958409112818372584972617515058211143864540846689934369334953158484189228316125429316452128127457558814869330869215397662972415366470222490318656867345342140788908762487602504983081429152563712685820522911637684323387082258991716582696276549372446340540397885169570541555002254610294556671877721367049397539315387682453954283102350462642105706881908149115867039986800002599516756640484683350085951565944892130515548123622208051736880711821671338730458600889162255909446350018620801832821498898936517754141455969471718769897332051850062063787236039330795327109853694978460950675247022905702407388755518154801588924924488784448507655919884505412595812070438511808939982172986257531419633113240209965827414978006781347096893601578097862076828896427963842059782248385245322025766241396733798839825816277375970355346641027677744007767542104756511263933518458572916701843210109943435373570136451669871556430781188746313220641789583110355739483274454368525969703019583938061366146493500408184842490726089355779063584558423322510340838052813154282584564736759681158237559995867400357093022447563402261723018000532241635558606395431025156390952571640611738638783822236610990803670457912855631869146275237226512276020821754967664644006647516249450711745784037349712597201694092737735907481422010238268898403767920366860545624761502329988559365731708116171352865934150926825461836185741537799047556876864971929767274368877600346165454334359595516663271932583134276975807085627954903665068534841018404234360547599228454689711576231720621851836402187237561210148551629208328002707480538009316913452586545414407635961528967085291761390123206576366775233422220149428531212470544126186589693562839392341622680014828101630507637259033706414917420162434473368072533325642187777644781739140442204844991603237603333221963373627662962935087549257984482434294909305768920057102494802086997640980006308005621871444006028176371390432977734785767860181669234263342034885002818526312741436558876256345349808104364186240186340551175738600000946630418176259299246492160305889965728190178625375790350495039701330391780540643821171813977755919523560741756029599070835560375895536523614359314095548146306448997472078837070152162709676312532812854407760028271448677207988767279855979452669808528542824595542231214021786366746099634787394989514677917275551250829611381986480028401224768372444940276179182798770348165501205005780732963244142378172035371282283880752397126715314887072627123439842421136184573444463534022871557739955146458173686811608)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [120973946957135721983806705907242802842,163509810809054067020690171511924236064,35716752074232295497544,298631981905030306191220571,83313711752015362788090070129209147768982835765189,2446393195766008268352508862406,115392833963816588561296946126664553087094448074367495730356485041693833159455170235670490,6473943683332638628193940084024268810481466774853599305707,730232254377925360916472309018805311031096664828407235613249313917510595818658310553591981010007909146623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 270105062384044081173992601718847498572775964608426599263409891164108932812065102248369135311924919066539179734150412560609306303887695182231590785159617552926924504622161595821664840847017729739110355973039267940677073015075583949657803170578283050822777920126462688994566949626961884138716205136638952784638254344908104670355594263838089985608461914775891970211869356448299787562469034920996978990835167535052708862118919026849265707869560825648964085563249574588164846531021481687635059724347997784318958314448081472714418862185227658709015469014055094718496131998213640311339701821668515469369471416642013888490609701096895896988997632353369756191545032727713004990884440514804174202449220300602540231609598235096033074963468123491439690237895441409372221533450183173461891140099161385120740338913080689593258648523266310210260695117604309695930230835765027800371899622697238412790852149911601481497984179520109283019414090297967683469321724232943255020584903369948328508229661984764263572124093958411015534172498270727814016879592723079237267316268373970438641977643024089249068140807496510223193044233298627586503747839066032894464054467753996907829183415938941265054243842627200433143059049219357395111588642589049640891934012556799302799098734937918773199030007679917985037329008104642475042858759028816035038435382667973659746597167761873655907106323018670107855146718446747898006259918489051931058788242728571686647938042846899551614254620768997433823532663857627646694806823653242166687680472608368162137121542693280682591443537727322426725813964940898906547278249834778255667385159010491329075870690598022598161350027621081412455945795428811374762156673066933695342348476384082371434435615327339148403630852131555078899007197103166532080076847939335632455321148719041008864287591642356262133073405442250906283011641775293580381533803170238835003061255446400565105176473120114590157513890371810195131540307768750801359152154779118119334990689018279629698996792674637159604970459482834651104673362783770006125930934170198943904682843265069851814953903118951889864881344611170530990481794295488889800202764879321918918918157327657219245436516587266585782043326654929466045253883547832152294332481010139946654252651403937566888385334880867393101826485267757322184412642620121622812164260710097188014842979698101886342237873803149467635031739837063930071898900547234283166496093207446260485287927002352720496904459561912542420903718683953059597631942339599152628840870182188096137725109700248384302116625611753608320886000141135403370916772305353479953474822985378589036921656523730296940490556280357282129143073463119969309038819062563628585134244588910127346145364006151513383275672757293455276368180294860595592161853535938828711136638157245259138776029720271417000280)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1802652283863516977945513468187,5085147091958021390449795155686744362101973277,1802652284160952711735570506014,963795984606810380119194953600173745807660,5787265939829886268118101399961367202894445287658429292850,125701451807374645437489557705718577303972661731729,6473862860830592591930989559018600446350389419163322098072,375214614381725733460209198031126967104322810519493627254099091894,18661619487643402054406072116355518,10973219008395674549397209107996586434017796576,4050631693397687222789535506914,29694556988227655855230217501483491,1339483004782895009811177276430694622634472,3218789189770516896453159559658,3010903514754395948722992718315,3188933410077909485,122852986155754649301611486801016386233608770262098388436015146474805731133023393667031551]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15491820042654317792433110434949869820373022437914430064637847539834904179787253024213665638757163311766882830521314391028695174492956242267091693251538459278939226146162528498759226733602826530695545051466238545942902026414481018660782684880365951022233461137667747747734362766630107093053581319117936265955623259579977840490828829929505373110245736902053363993504840858109691695424960989978071131954006871527089071196587210210334658190815438444377548318956724608676859255200762038358025686935052289844152101989455802603588810488276989702554161201073589109421158302734139039939665758433280118447850103265214002835475356318811514575061755901182049873689560564336602752232272971884305648845377426848679750398575374507176964287984663607109459489311230308832173705029590081930439114125765603919573772794799202888937402550830316688886756946672855970746845295900606794201106963456303243327726733733962374797516396630433868082248210650478494798471863953108912981421603559282177051430805412966338488352195732605503261621747947639739711242293308372758603711261223070630744347381557729597323679845063897987985451520944269279680134442403070028278161056178468283347645297426112673299111247922213377061982503931006918618708984888264655208541935251800363202304074880206463538331770252446587862924909879412895194196442268131459073547594500977518672246782511423921042995093107959481321765901618161357445673366054209105295603091702710889747965849969404568432337042625790939264964665885320352981241660067237551725073891457232758104550958580614314000518372342969299409657373529451127693208570753237336874172793335729170685419385457245916172213333991045052096588532685694085100378480190098629668826030227107347901066796256984221724191048559684143995728770328487660786460948889219536108392931022364990193279239930739824810797528213619887591050440136650135781463153078161388867944796496498045915537689630444176746241281871895835178342224727017198185183287297813243425309905570807040377245700587808119285994435514131540566584017587500963309526886597901627206527522433116889762153558149589065064306802036292865300522566572164487089491712086991485520572391764506966668189784564272347927497275417843791109414398294443074304778834324898401452215059127418900162320500388605320489206474152674014625415085902216064753906000808528929871358225824384439407946135685233707974015319442722617505285287793689558264714201279727490596175016268553274552103564434349914741029083045277894503498794627628094107352818565746590036304538584063213921489450242194214807348277216151602606116418031748053377669950968084023888725847155306476540608305239420965863356127320284314969671245485776948336806168370004307826488752192340035768642640313682477535233042145018354214803770378703837261392247732236417751694659234580488155812249126246624017823547539852)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [7895416705898991138972450018130094798198219291,544510943561331358847888575805501552894494,90258119504836430336968708273190312314809648325229,688509045673762489248601765491447807809264986062496369,688509045673762489248601765491447807809264986062496372,11062438344014789390541476615363034027596882549,11062476457633889065902156335963350131471196790,152875986842774753320808801560449950327,154869828836452127130164512150870467192,8921289097985722736487838722175408120904721017,8921289097985722815716001236439745714448671354,8118424153895396230568762374563369672451203707,120973946957164737531643030313449595516,120973946957106709092301528113063699070,1350368052840664933932570856078587703239295,10170130832427156936318286631003383015879910016,10170130832427156886798266764686653037251830401,10170130829103843508420733262382048019535536770,10705626420838299420276905123000660243501195907,120973946957184081525348493895896834692,10661024929110468715079040286599336469111153286,3073758121015097208506035668298411401609911816003976096694308113293959,8787484626794944873645518729477849606164750984,10661024929109738370063898540271241636717437577,164174424806946538240491161572832879242,1241473042884521128861014033127541249057420,421299389471680899755292522742066523621247575230079418412132901517,152875986842774753763530659329479189134,2951463059354976926104958706324,8252108825750784407971860314749428807422616216,2268126202298436713039922635484,601690732223906782466633336785477922573547463919444722,14929656120571494119939025576305463,18905008402887222045450243603342136,7895416705898991139020813987755149405502874511,10794862068737617903703345994497417714489271268,802275825372391243853797368809,47409282579086428308445307942391639106090758677857508050510836,170161224897910400072441024402967405558,16308879789124098720667666271871999]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 594593965130054047961322104193768509821655706509677712302161024556973106447854932818523579691316400363459221748041333031420273510597688329912885396937997983033161706516953294792196030781685898612175350084822351668473014361422147705684394205286650770785197752080028075176495220877367498725137772996159664678712972657069600349566152800324183174089449102687291123297083951559590997838212255488603732196226774783251564441385195667249720982558845273732940751389526781092933474215769240286316464558430909177505703301976195289100617591940967255644676214273644682327105200902274183568558616457931731445492298811521107371887957103458072804069213722016447192983911613944969702312666130587173808713734228700695993838801274611361135794950975973895046562041582724688958977860006782628075169514064027456340344650308550202211159276922978445132674918494984004625979202768293540498343173839603897254659562871721604024121981245085740447475105128201993112932550188965281165250344144083117605093592956428549638487727615196202582490457986636951181318510046971843652979725600712690377171038791001953962698202014179635950787988587804954732713730186425442632601392004014040514998797671103316605041830828455252341209418448746903285230642728026766173665904359515532580391513367889426158670410359455191360777364492906264740894342224226152146326128259733840061009261663127187541021476128446901417238513582370814846264111445340571200814581147261341305860726064867404738424868255146823101277974105067402394878989488436920867202559050781974502299972022507989825722594544936354782005325314599798321114094626013353483068832141583498372586423065029156498533918634376485386843338369286053978638624426715762668157178238880357699444925308994028400471536185353458922329359267397553445011411345714868813194266146660475370671640262404826003100636259298952697112572259881988563952815923478419577978709989718145173687876639750189603297794561296595144693222496307177662692524159980843690125389156139644690501993777660371580978153000726581481144211473511075095932904179463250181517400513160314173573472052847949621462838191291148464325280291608652975815760496666058107034586666460689150452006593777577750691513818316525019420896961158369227291754348131624124852694952626346005225057362544328147221056138265854556413782729706287638784733640875513262730960713108516127998733238806030968685664375699280776530718061470264831210888557695384363380175688968769770607778859557002355769036343567553384890646598630083438065154739147231942660850043709977848860769771701285763673642183888354569397370681980204726726893211772744049442723930783900038883680686461523491033639052698862656037047254633669844531556199254230849694411671523744868850962987059124636439434718742952876729840048749947101719616105507903196509060004054622016594033229169263516323798224219184358613216643276424552032827445302768523679279367751641266609649279677879554593972153617147994860432430511196033)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1822467788155699814076237915298,164178562666111826844683780046146938027,27909784144669503071228461379658924,9655417430974500365394354618180781,1971020592869945447064132822193,1089024548093960304652832145942678868501682,1089034517871915406724658406861372127618287,1802652283864057409900797928857,71987207905292986858825996650923874904152599864831]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 94849990581136751552511614753772073071183170894088823396972185731631669317625816914444694138064991008717874293580996987471634019075121139043872910666560450130630846941572843390515423958869084195720941019952598232311439428217452377699434251880552861325955207633461821241246044197248596721859707690426889067556010134708970792985930106774240127392612170193164618032750097477679929193064389961170570713593346315057658075395590271155937080480366914994932831822839145721433311408267333302175782432205106453535797951001358620066023097522547858026591760123052561864237959737828139927273448644467912463554381522540496544460365440921743596712076299395190662588911933382590425500778196661635192017207490021393255159326801508865740932877496851435273501175901451028792557208003096910346421700101925900686026900502076531551516519741103967243686362465994804763443097806672931660143909205407296004060642191151265262456715397808884079257589457458106775442797836853268783634573040360037010767173736774048259798473167383271352770203119089495789816772659351360536809555001475929141205402758226623270504019183265625562874549080402204973501085964931570004670571371918290614819558139622706115991876923265949995785333599227213290615849736530368389529056534254895580294454597468093818478712875856099630146302810767929062546416507869688344654095090953580289095899492836021185098883818451861783120362042632991487524318747301936195287285824863469096473566051965211069924507265839614253272021760404598700114798299727833356706098642027427901346056488732218395848869992970442420236080813020296082654637204870246158307588870990845223796606351593842539031699243027914532116767731223148898489999912364717608202147150247485445560492174548075668182988525157980318638252754516758817364904935677961403619250690746982734124707929604932132118365487810978070547205938505392498893354364564629596063862294751118948554653152182855045066800294852515890806918714216536224199174024459254866341062404885303459738743803201884464647839659989826968936052384291440303303211518646873228589009549366824204869670358209572939819246145108746018201883010014783600714680397973892311520416073677234898121206904958366648682462686359614036381724883903519526172139411065399954308261839073185524376054391638628857905645344107232028602655250343511664875868964839210828810085140946827697931118898071088026495729149162171007974996006296535930597298305556056372951349300794289279500436098644233779421131600124618133588361802790424370404873373250525524697115773906509224114617209826506950861591499311954942244475720920144141785600638707289044763021806268833463770466130957451893514991731987334061915642664120681366071418978902383855462008641326737717554104731060009247301796617534543711487924296181157009065942854202228885578817948291895932158668037196302)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1951213552241379362665746835004,1802652283864021381103778965053,1802652283864003366705269483070,1802652283864111453096326375003,1980924113184228489263325816646,18905008402887222099493439131789127,18905345131041569592283288612284288,18905008402887221487003889809401775,4514151839884357604732830564072438292380504337987092430390777984453893714040223727683205609646865209972959204,15057514574137141842918277807669763395362257848424895761855678299320361836921693087723,2491764438097220298891354044970919508635535408204133209024711224340803458234520326314027129023249212431678584884543531007]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 77440910767846575244339945785050337140997819290520948833916574603322508844394748094342684081643014325997731131843419280006302053885727431802927352885906111013236488012650633502631581941797457153323260954900048088811386823097724097499313370231878070374092514685502455264029151442688146462042000734134896154011551659216415432757369943185824205033218308227790302488180865061583711474786663288315456363182805949822102888875348579591516387042197208948718467857901432075057937313461029924480565525082163307778746663781706883219425032891645562564043259461437293790923637157328618999641130807161792620542646722082268268233602374833713133903872547276176016905301870477393791363387233258634756623906825536894517876583429600331030267328167786018173546627078097842224758522395328777663553696876006440845496871137925423544271521131483037191938251179027566029202444437799467351328350262075641331827143921431190655473407469528242677664032464610744270816289577417147738755166434165331907756478466540758264393212895207931624555802715369601079764998353783424451174360438020978172531649840475061484497764346927287103291952124413603788374261041665475541721154370945439149243710570255032197212603192023005668598557039139358477905655385131642154305258399135494284077660473980955496666459749478393374122373996223663058312866585702281328548018839705982529383795542068409031839211851137064389630517570433570949070951065346119638412256864284713581923738920244760950160210928457898488559791902863231759874412117079401977214461722663003107586773080239029101725616621404297235966249437235694740607083513614161863755248299383047528298890114409066100532441156613899976156690469390447086473006633317455636865232535523251385027571529901217660889547330339010570017773948936070351162097729843871211664928871978787991341469254718105634632790365293480054240315588703581176752616767584154489632974497368512845387459434673967007780607353642130971307716329301449883462063733691656251584514734824055263905227614781557197035468162096225873336202803826785354468761737564628982561468473865252363919780100356460108161203199398900202137630895281501560226286769467749459662797963220136707839074749241296530628718837673861776269519908387097755089164071135208895080501885552001400553865666402106740756172252390140074567862680200943351487179330801348768626038194671477521907662045371117885730748570877722517239530405235510391537908136350051413521167913730673033614344780186627297072695275993878142639874978470628976793672009456523493807910979566520256240998250972738678084527446595523320221807703694489958420508096076195910745095537960752721798312470118016978351459822783391530373298107466852684049785683581077440323971791938164707170584241536101530961160899970104829578417802677328889364883070811497934993079641827001217355378567186949)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [220050327620049424727058709]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 278 s12 10240 (Replay.Compact.unpack 278 10240 787283364690020971487375802523124481000963497329478038788886477433689180165587498063200771055534462337373495505482651047731852569635498768059163108151175514661988591853950332256397271567526618434839238441248291769676838149364175531883555360955016936536571116108311177557063320509735884493247321047321282975178266479536808022685692289143150663521531028472996890235082034210401181086035891299813293115614114829509209583740455666257844436695441663915904205054095590036794185758926740190348869886596957140563879190980565330220743527452290088158319453452623029573074930400540576615989532899974004237310485175699142318114202131365529842499951027407380634750910527677191431764158158691620374728106943053150826036712697550448669921657973769498907000065901025959792654559524832195070857476901728695294213261771901904442194077821948431603107855767016923370495789969798139447559149146469231077360151146569773554248801649890789656768171363947611856950147274910063408382488336702368335918159782001478480229058038598357304837037806658895660524969920068450586718433315072471363315141138258679210379639911965327635737235627204926229317937843849542133731558378118357804285183185634011308996636054889753412963323010526209756403296414885801180355340492240833771831801240022656595263253890765234841486949021487821943578612282249709644016541663161161532313060563720585600342986716115443408300739004289709518060066174991656543837561247908543286325269785186435699836977472925282639132)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert123355.Roots f) : Sat f 6178059721325192815830616524858271580689558114389729280 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10517
  rw [show get s13 10517 = 6178059721325192815830616524858271580689558114389729280 by decide +kernel] at h
  exact h
end Packed123355
open Q7.Orbit123355
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed123355.last (assign z) (Cert123355.linkRoots (h.model cut))
  have bit0 : assign z 10 = true := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 87 = true := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 6 = true := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 18 = false := by
    have eq : assign z 18 = true ↔ Seen z 17 0 := cell (x:=17) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 83 = true := by
    have eq : assign z 83 = true ↔ Seen z 18 1 := cell (x:=18) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (6178059721325192815830616524858271580689558114389729280 : Nat).testBit i → i=13 ∨ i=21 ∨ i=36 ∨ i=167 ∨ i=175 ∨ i=182 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (6178059721325192815830616524858271580689558114389729280 : Nat) < 2^k := lt_of_lt_of_le (show (6178059721325192815830616524858271580689558114389729280 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (6178059721325192815830616524858271580689558114389729280 : Nat).testBit i.val → i.val=13 ∨ i.val=21 ∨ i.val=36 ∨ i.val=167 ∨ i.val=175 ∨ i.val=182 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
