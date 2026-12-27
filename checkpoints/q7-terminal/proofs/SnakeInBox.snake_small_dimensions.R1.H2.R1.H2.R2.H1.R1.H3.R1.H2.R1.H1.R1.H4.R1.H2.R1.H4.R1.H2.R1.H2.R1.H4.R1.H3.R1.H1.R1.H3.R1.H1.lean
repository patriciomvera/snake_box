import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
def a0 : List Nat := [1879216128,2952957953,5100441602,9395408899,17985343492,2953023493,5100507142,9395474439,17985409032,5100638217,17986326538,2555188035206958122131335024651,37316956172,39464439821,43759407118,52349341711,39464570896,43759538193,52349472786,234555518615963271040208915,28589718409236,81366276542485,151735020720150,81367350284311,151736094461976,151742536912921,85764323119130,156133067296795,156141120360476,314497105629213,332089291673630,367273663762463,437642407940128,367275274375201,437644018552866,367277421858851,437646166036516,437650461003813,94561490014246,164930234191911,164938287255592,314498179502121,340886458568746,376070830657579,446439574835244,446440111706157,446443332931630,446447627898927,182532621045808,340888606314545,393665164447794,464033908625459,393665701318708,464041961689141,43222798390,51276451895,59866386488,40538443833,51276124218,59866058811,51275862076,59865796669,268409573888082166671675454,354084893528127,424454711447616,499222576205890,420063644979268,560802207469637,560802207076422,217721826545735,217722363416648,499231704059978,494840100655180,494840100393037,560811335454798,490440980402255,490440980140112,560810798452817,490439906398290,560810798059603,27652165716,28725907541,30873391190,27114180695,27113132120,28725973081,30873456730,27651051611,27650003036,30873587805,3505984024444309669313946652766,62016098399,63089840224,65237323873,61478113378,61477064803,63089905764,65237389413,62014984294,65237520487,65236209768,65235161193,292594584795459331124433002,230924556079211,230924555030636,222119872073837,521231064535150,538823250579567,512433896722544,512433895673969,521229989744754,521229988696179,538822175789172,538822174740597,503629212717174,244119770468471,261711956512888,230925093015673,230925091967098,261713567125627,244119232548988,244119231500413,261711418593406,261711417544831,226518455521408,525629111111809,543221297156226,512434433659011,512434432610436,543222907768965,525628573192326,525628572143751,543220759236744,543220758188169,508027796164746,244120306421899,244120305373324,235315622416525,521231599505550,552019000922255,525629647065232,525629646016657,552017925083282,516824963059859,261714640212116,261714639163541,252909956206742,543224518774935,538825934344344,552021148668057,543223980855450,543223979806875,552020073877660,552020072829085,534419296850078,68994109600,309521907705524752691892386,565217435881635,565217435619492,565217434046629,565215825006758,565215824482471,565213676998824,565213675950249,391707462333522993746317484,278084522922517463984017582,282920816586871526075568303,35864398066821676568753,3062691850811052210,299850058390672769097076915,120584590657204379821017785255318902935158329249979,299849025210910239417864380,2278033350423376699349369295037,292591632992110981029728446,2396910654813924886359117566145,3909566533113974981,2149305720667533018003201462471,3228691500125908584104825393355,2911761924663645854868837699790,394127380098167098524766418,288967216176001799005835478,282919045699440449958613207,282919045699440449954386136,36602664210308137226458,394127380098164898964639963,23853292336130610137235170267435228,23854421418456275657709227801252065,3639077842228515042,301302427095267,262366273099693114425217256,1921489691195675020040532529385,23692162141631490053393275460751620,3565411190811532018876851425543,27423967107993678410942685085503755,19960287941298751254302441825538325,9456664883737351127681713165336096104111313186,96914870564,35569610511186507862310,278083342348904531904106791,2278058739635701282138912624937,3882325049794409008070263050538,3010881754089642880998727749931,105504739628,281710119807759430652727597,281709824659849853253325102,103893209391,79197147440,292586910049059594053423409,384867460419890,455244794794291,336491096281396,472831075520821,472830538518838,472830538125623,345288263438648,411259498238265,481628242415930,411258961105211,481627705282876,411258960843069,481627705020734,481636295479615,9933263169,10470134082,11543875908,13691359558,44297195847,44834066760,45907808586,48055292236,134154647146829,415665598665038,415665598402895,415665597878608,415663987790161,415663987265874,18524246355,19061117268,20134859094,22282342744,52888179033,53425049946,54498791772,56646275421,486042933825886,486042933563743,486042931990880,486041322951009,486041321378146,521231599571299,530028230512996,530028229464421,521229990007142,521223546507623,547622564303208,547622563254633,538822175265130,560818315170155,560818314645868,560818313597293,552020073091438,552017926656367,552017925607792,552013630640497,3842652930504078980343488713075,104966951284,87250211189,3228787004822648014279708709238,278084965860554613538886008,2951383251211518346424563863929,2951383251211518346424563962234,360286017987654852763095425,29207848483590993992054695003427202,288963674725447205700964739,288964117447304974730203524,35273940118061768184198,195415907434041270216235591349547635081,25976132520603170509195,298636704595842725539156365,262366421232184416066539918,523421762294160,3765464539717800338,2307772928242624099794636083603,2911758293311394482908422017428,4341982469310321045,281706577456366148781281686,3704061686203349553956886614423,3704176547585766961135075660185,17217444018808348951567052540803645335059796388,2396875594194809223538098639269,18580519568249562790304785380905385,4125387429094134225,87789048274,105505788372,9655417430976418862912368667660759,18905473919114664343314282562425307,3087264418805415055873806531096264670142151081022158572736052335940069,83680469834771656487755118875311461879383300739583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1219385700266122445264889751945325599131298252749033467012416037456522032183286883854936302257320424144650210038499317774806509238581109327834545560231630301825438407921825374542311244926593105738339626564783766250349979616775792048786664873295757815559027286213094082866108546119364361459305649841053437934948191592249142922157017396608763589608226602598674374000677598631670741446483411584401810244115651935405989456244591016376308723457753852432836303050237860052680179457926112611780292266226951584903190688882706375518144605914875785245571928879767853051598537765925976233837371568804434504446856974951980394019678604425105407264601820813266449840850321982117308167401840742525852013549623598571123804817699044811817189795677194766384942525912648474741084668865575371986554598561198283215557280069180956386180973487199088502639833653127911294816339985527903182593189462060745239863591202705683921544838623664591763605783243398113131113361442017959232541167203348228753673991960391712708572500201944534493790487730901876240831448842011845830510669561137240345615217176381446307787068052068359920985848822058601539718632831748987052841205765089468342623422501677063078642604512710292603946592530497908370415234546017888059305712072271363866717998756821764720778276788433576958881853056390247374942839495098063133615612655458737566346311973777685730306087433012641273285110892145195140611100426348469041236448243156230674375651708869833519596062213791916551415408031887678900973644571856714009051871835444881843424105587796356851951618095651151751169010228765812216194294147378126615659255875615605077439683942986504760913166941720997623053419800353570941104362348200316590645482920385953618818386815123722652252479953372736537402658182403491999237412904227126776245011754991301699823817309214749288033904620177900394556954962757927006993256219578745601999341733610919022097600566452261004430414779087647076391508757489620092672525383325226010603152585314088148501633725421280202045748960105801844197436636816686609656908187674956484319756540036559049414860139474537730348877938516580248485395569274858250367136882349207259727479846423884206944166122612332394088395997493091824672127806773429662494560582310597616229916971614776296993365246066985955425217147564661134256033512006473695348817690912032571123936597159478952666894324781306243596142847300680198772600060494335791596485425123090589951182278986280707574261455751427806086929835704305177899714884948382128170990896771698238187151212140180422788236553088757934360711721025756621600766633145930852832492896773240712639518426696753743722925771051761494168177944794330900955530075833427582912724354328733953680209950763742298911332158025065801289702114347136172129040171600012235612929730301643683441131936193277882549654449411950023454141180266909457982845797760918143044851545784458210127075678255736559444428820174791600049270854889833630033779193929178056376302674301170922390872072791485380072708355378971958763125182302029545082559840506188422183340032592762378865394025229283140645969263383552821647852815210770854627736335360089926679578805635093166467333579002352591590522101458612264670898410241356489481176103542511409201711601428779978855976723654967862413382033339884328155077486804350418701148530751018616822359401359165302057531042268463370700626333305176808620311056845757983643369520741681742777066449726797894976010130426712836098460610452176444708625445878066260408396085375320723132831715321151569550577827678483426919847296822687498716534309866802249063511528423050101583284165515816880956078484321731964039159930355280071905633406034171254646487341582022644334912601020726116547853834310961592687048020002600955106001422979982783312958463814136764406159717282311307608019207476146801842072535347932414964912616019254065394282198721622014491222747220965625800781969651205453422450352323754773409808569956993224323842118195741713530307477506)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [216682743832433363006815144208121401911,292591632992073584747287096,1775128179374956497860957062638302279111235,3765460141133337156,276876040095007368611959367,2149302093151934221578200552073,2149320227777602607122468704966,2278068413257056645059750236897,33796921365341534589752,246646252515606661991633721,276875301000062981915251524,4125457806428246938,3842767792478071286148475917216,290176733156181688892986297,152211616303100418083317296383404807123,108191323092,96913888213,10214732314183424685806481876737041776571978731,29207848475128070496804152081126380,3909592908510598125,13158686551458011154482321393511439658733671417,239270694708249153509801625842879828986,503629208491003,503578741609470,2099799001642644184816444118015]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 28529787372335996799720153591962328855213242469323764813970255560241216827172498066385628932766785621996196151750668811948745901724799566116329725093606432881283279371189808976589648028581721874300762542399225420797607566248783690673167245322927504436230427698854316736346750690850229271602764343864416968335667246070813000137991911269734302647611093986443595629857239729550213371056495960072497111661967229754746060017186236087254928754291863797627138598109745823090652226452061491309955755523020666700882576140415373780257450515291275940860737045413580304321333760958869196438502640842000673535048068353602517625612043101662588786865985372892496159398463015445480441102319844696053215688903916036171552635016308081471795385467821395504560922569951156376657201149954982633306125153053016888194523458678403701543638578216201323150039555008577142449951532338092373196229096222814228409275646247085519515421043150072468065313811670689339011572808214197301082992736653059712854619090051787749084945100573711033753858070172880046249894232803785976117415419086004333328678159517499241227242970199192036191190413621185667195667240766908776145073592123014210996249122799980997269911989047925722026836579733895024006806580400423438278678914426721898920778134925046485978280038507632602691636673616479525241425656017056408163202163511998183889184539305102992389540868073308031273917114076450470715114657115141092553424619868817308180055675342707362088186868588337622603871343128709609652026321407234809244304309017370607719757627945557706178251097952544651491230211281362852618059731768066763315863130476015483826930828693883282843094065750254704728515052441578341312827363958091279501542955503819130041060229225357328024806591416639278374730406186836840952218337470726590898791206365145180820623989948244919416062653838167983618731910521250930587143606968510479431506919279776033346468255721359687341941135040436066254656615728522444078800854163873170352400594146692344014639875101927134252916077611119468974489046314656791249814279271552781207005501879448683869528159557957818190027581572644491154565079295535173280248911139078083282433006962517837094430739875552738898963623539061020392902710707794108817143161542331720164331445538287436688680853766786019122439564826783428753909465414669557177013440537410629435495877279154670786965522824006455054654737648524572002297253998574400586151965206484522523044517712031258642667986860792917157173535168035729487196770429788360169325824152043147207308170963398298795238098015544383600025074005627586690196624379748263866551541228300720654094948616211311618589692754688824000196706862682082515127146853724933105616232727970253452960781708556176750146656925598405099455643044860398595196557417350697694496374476983105206421274188595326833050895517713)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [16227878910976850162965448258753538,296878340314190,2432069154112705616,296886931231826,296900086699092,103894127701,18580489817793329826002697531692175,2188861027780374527456269248100428677321904,282916093679888522831795383,207371981652914478223081146645960987835,16682209791848640604795649961300819403163243712,307102580146612405993411777,3837500130100778216,1246915565614930732930576072948354178880777,653408613109380718850742864530307547272460,87787083027,17606557808537521260940070065706280,96914806090,79097585371516003404537866698260354382,10214819436437268290693252796939093216468669856,10214732302218668882478779036736999849804174820,9655466961873960432356486201775591,4305896495001179624,2050269297972009024694733280747,21493220388018736828210111301286843969665933185584671435102095098955208909803265070591]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 935114780423573579168034238885835232527896914361250413151339523034380558460106323468734607955675514883211478419492276651033111702752808246026100103378768685799486003491368065225848084524915051562962037498424704208788913659882587069713556318347087226658259256711396545323635575786276489653909457143917348685923560631133626663385060814770777812745861370491854454929841798376345595535332076416326684700848430064834752060275692596342552636934952366428947767656852358251439189410857046011486268435229663974489474856934654129033493077316260010757872826488229498286255813494338316534575614181262418338337386728453878254321351583744272121981678997602909959226382360856445872281693540273397645399263966165273291486283735704610515979054217358363870666324584994976019207009568473686842895107770320704408714619406394443608391120413014685501422588366421265578061938842643622606590475402357014346655850180116738159945073680529723762157017903173494815394410133029233722414155475415620458626408786804201219888469493724039417795426589161115439279328962501319177643504953195390607454653189094464351839296065396920474814926074493405488710604946631147589128941854326878027524535870017804942156250404676685025154848568591404643849360875130780678183577068268206420131878294568598071247957381591136377774814307880112462075177796792796862141543627475138781042772318946469816893097187239995727827528966089503116257149891508311639028611816753722907774546032015776026107394344112184392396623141546675980720189468621686546241710427105456007441022829576928678050617962380284916844624388060200457627673861483609160007530706575514532248752183869587214335296941132542522811986805158493551375964057450677157035065411423497540784023258462871828698143174857080717174825778544907378983194406306206166996874257965332110654155293645861887033421740862980787197027766004253796731806287847640503312874969402529722291441125879211187896640845481301616219989191833741940402263056907104281771685854843973446244599461967181783783293354582435166496039611149075711166759430408460137596515326832645000637503560277189159103187516940266416043107695475980404256726091337033231300676754236624261490884002009999953216942039381910108398435624402561704987010612204035357841092596971645020442930761616082270774873019057913659776948135558900285237073205823826335548358845204115856344392380465900663328192639732623424022137996772633598077981026293055577121276876198528740056617514099610068539414945368131108710358683340473363077800599203392140076933709627536056365034449954050107878641270313630160194350863185871660143774941484647864402243491123487569424076627489303309873335463629540201277697560538538756237413788681400775900689525553970048736115570633284216221288961951046632440212871796072994168398189100996686274295909039637349197238265517282672045970210317539396)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [71112722287342327580044739370737847274466378145821271175501334,15740754399247557053280957216495198,664557956662821254756223303800290781334469414423238243,373862678500964,26774177241236719932555139135903334,3208998097785976035963387909735,1214270393329432000420995627227463173674615,118390286195049105831721116607815130152082954393208,28721021134292413909112796619019942,235283010780315527777004643835865798311,129353109636087126929859053154754750708979993974459,394139483107977440411195090,4305826117666019027,15984460230769244632283489151194838,19960089892662723806599128646588304,152211372587362957491657916896122509207,2149302093890074174115677345688,299845630631632324575074201,33798236581391956023242,10259415472348303518875849430467515348904220629,582554617067518517689897349015790390223531264019252378062620727295]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 11358509635297810652705862289375698678163080132271676561801361130627091885321830361265429937399252776636258669537721311156334371573555499574386737581117344513367285279611383262825975265741036256872339114765733674099573511647208322971687702654367931280034832393743301910130414787209281236403476237983496809512289704342066822363222867684378606946334882552975840930919384878086497083740718269273944642226333255244564629330661401144116403580724218615115109693535752258490733321302661374301089147816213329143939469016897564119186199180028115659476356847219761038432234422603410506404930555295380577431760643177709338203345197275088408697910700398927273671112448824925803280792870637433500299963951725811325778627085704130482816611169870767611117607804064521799296050633242753752833549453265915259567837120596047894987695876557636617418705808667789394676106896608195057630910439701894370179623701754664141603049986471718985155095433630875896053808719141304347591433106311792306131313423917515109127479498279095983354903739532495450971619396128480420271960443600245801979733693667432735792884814013981464973760490844796414865750575188572017843545069927266847088730982707757112635249217443476984689487365164989623347573047222377468942449657710289854862720709557445419838422259647402803208834840321736165241264846436979960788021001238482379905668098403254640161069529479411133335756345036605534415363129384773396858150046967097109623048720502932424276136211459852633808780551455247829997758702506365257969213838908129351824767810976965619488542707217998560279176411147158535646205820620105486885853372493222714122960215742970384912234432154543988349979431261174197439591495669889162049515029862777389302690731649585284253688376609189820352902839749047967102590115601225981074580507156349521860496977569030725497582327404887919410623018035583623604788568883392281931325016980698276333936168804177839258838750522761053843771771344287190134507804470728483614403123292123689476993884990014762037838701100510746830964306184051171219033812524146786810201105430320534844571227126547352284018436038788356053316823751390661917871716395445117611893902254465131769932474224350495505658125045985486509784919816701498746904946770389705906596622379070978259132012884728219901502216943557199717415849241647283549296409029654489430324087928101078701726025005230111705028630657745007369530378038099074516701657886117580720887883652719750052307164732134419364132464205741099649271698808873973816688863336558156611984667734992726253441029027116006868469108212415574703946133056139373801290587336472477230803027323582575874889432985454771252162833249591503931594985223468087175760732148313785716500397093026750705850851693236292623903347776575786513616839161732599618409850057534560846383628868128891085873335698248573242727481736)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1252362078625911925480123217257731152058410,292591632974065796194670730,33797569756140768762002,1011759593269163425205809768882314933262838035816978584,18580678042711872778128576422746265,3693384939876980890,1246925536123151603845387073221257893255512,106044037512,46003922967074035792161748112174023115229739832660525522098636,81882487249,685505659764445976072801693194085100379694263309965823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8413869346719463328490635592088622923487278306652857089067402058322903672238669791143176271223337084414591221989524848791066378047869225534459856182417914417224628464245575283123368490382590091174232237339523286308475194647704272572678585965336842282561611232683731888575296502368322381871710096564987012548583636330339940951094687397688473493145731072193217810166577827790071353546600976414117294574645766897110574765329101371857253629779670209060649361729297074768904857112277724352756127751908560487059276359753225742418710312845911288792970937667433710088745900780697934942962533516747600105888112444416519412490099068858923097582015665477424760279914130581886386559257671020553331521824629648273049018103387535890576027894463249315804261504736831726826424276255438589745839376669540281341069294532149834582274357211839883588854498299802018697100243853659394721050350974943769907113621213590489659298544752757494308155529554716551779338489797397864156588560065199854835347822355031967450726394268106803765063478755450032080535515158928354582601940252185450588764663257343570351267295950121895791909826550991556498923031581628862822302201806649218136347881919820305748736933828021053548104618493519285155457840347705952159840024708908200115033872815839531774280252473310383511833007861576434793419826253001759613295319148089426823660402370246071778831368155362218536911537990853702291160686357896686578782526482157176277570047601441241303387201623888036153549611800692246881495334544309168285823241416741475953740216287285341535751969279348077843563212876668281482021862136595122859888535505861117589298323590189810373166096969666066764544964980040246884572779519169546494230157379649522691926347145292368451881742408239724613042365674007733903228789584435309860244132807138794828737037402398589685813030377533731857578185136510834205477191289629323042125345044494025008923655966836519309507530598150996254356278149297975503175852653475127998270524980122812291626844623018532498389488767341822561943082983148373806804874453916488215214666370974929182800112839555275454046501926880131944134624347078353581502452717977554014402659281303409986158168166707094610383096799688145531441141569473682479143648684277964404476666364570256944825861781636004653140020582218855813866434221465980072246119359067193315073909796783872628934015703729729006071029456646320899241050645228018873573254450919829978633611780150478391413536331548065559148445098257053158775619362592780265912428825798954632174409384873603455383342689726875766667933003066480516443412756357303466481212223954621934529857583795158529556789561806815014587833365741616476060448893747469131960457525128430568233528888499357680744260463141477651123002303215295530643717372523993730568311273375741892785343997)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [604411276397578976568728235540548854815237,282914322756406653020871300,282914322576209866403420805,1965623159137847453118843971575958638566035,10214830335444897056710745292813853906908486406,2367219438898717858919283366663,19392261632577077708887936091855627,104967936780,103895571213,544502301713089836208141569729043363928850,10214830335444897056710745292813770344024775493,2456335402149511085418923465542,394124871142814690421447515,2149305720667551032401710947164,79198067590,83679890107964596688574435112056253621281530977217,176132364908463227563160824933768043478,8827859821046749052235386943173111444293435297059144473565,2268129830108589148410068835309,25290694935156818516810695847793358303321342064598129340184485913203710965,4853372967760995482236999983890957928254739761008222720518040752167935]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 51175803815601783378438604615251014262002081379896372175820685952923357554602606264067233965720786601173082210061022096652417233456946495845227305248995714787896873817473422604265603546889721285628623258809773179729933352704275158485826359633241013280041017113063491230629207520859372898624917157652897792756886561139855470514164969758958384052421401052185288068663555962295908797048709679727416385159200213366052476020613051301213065089833607889811802568091435803921105494041523798154416560884316866697114637686329439120549153024018920678514491611489113566537869028379164262821609963967300317167279368843597472338515779427751933313377395551780651228399834254437184532006941832928805805039505409875968919130049443613692549046725374928940620481365260617489404595851342489291586619060403328007620612673737805059007159706457093406666244354185093743835406060717624029768988594672803702079672952199899521813016093010571768352717169170441748527740607784608013117116104834218328161108889425265263292201468315362427139591659221263317743554681920499018503000448485375862124829258122176904794374907942688132867792522607905642679181660604803625558385332454495961821031102974679900944864197692861512974310647999247740194460381683899063791617892430177320108497369426549828401008733197466787936098517127756104423843304044874347936154687947040827176826745639163905422579790020168314392978290007039045206267550879857503709606277423275943541003875554645737128947187748446237340680149450132127011461772589533848796455448185726377476029855160240582426813966704048651563380744687904090784890167820028435464259931741624655560743846048829553664326914031003380461121633608381431993662488157982908786969299606592522443003576216094564762978008792270780471020320816299944758850604747243483961737619675713455283337464747961911661077846024335413572637132778437282084657948603074790982783780538499555948009648133503317249987001106120484963304154661846481254253862996617324430920656330017270214004371358328047354523585306782969627768646695134821794700872643530289357094218993320558892356650493794191911518736606835665049441760785627110672465523112122703081394566809047640132216412774081130460525931170693997923515108248988020573646512228621030721288417169674906832625094152666716886457321490685968279801674469767443187144756319186602742719266396107532789608955097361921040679742596399207044026170990526458884350205078853486310930219138799808617893605101839164263642691897788915374474128784020379156980233475257379329451843549267957125891889257948868115362701053971270829522263859424910992854400567066642214431181054848547619308080033964957729755784181465677532207086912498396441745683098392692950546783654506324495591166087177430353189591151239176126630493692818591216420689557122003812919418558510421800350329608189)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3621327318456441957,109799775334,4050663126945079053199694044263,152212589858761393363443574046624062608,3842652930504078980343488715921,129353109734110381270786831779016045784191016934552,1980927738928345627981630282909,108727016693,104432114934,3218772259791005426656183917966,3268295905991518710798022417834,141774312392343552522980073931275658466577875082671,152211372587362957491657877313703910869,23690844828340290921125807814483417,14585934287368992501576166889426403732021059056,77942110811913492758312492204636220593524744485976888849210879]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 50599193651730576753419897533570596132341392546064914247760533007897050216442872130584704022902082405499663493981682901258031110742370435116894035462220426474087083489490682823402338505311677764244376717917033145577908398162592121262697206324586714025115199201350003752957460474890971495181964989463199615057253379263244261097148051736445170486532174581802202653558282803585068062465918864877699884149478697701134480599055944087414172087115728924959158604909224757602917217655056651826986256038598298334453667984558451141663694238901796534392725332381068894228683709580390519167597884175438255445950347805495742765817405890345469853982221231938398177526933779964655207910410909158034666072612788750721283421759958869385612478464426010540205207966438005228987777168519628961632242539192186075109612803185440225868368807205484570562532902185707540352807388749327131691454484926174156806792317850773148148972257302470164334874791166255763784056829009403035798976471495089990248248809226950267741292501328776325094379490901362920003907677867705393467913507854622707766799083005839049517728487995715045081410008779518331804115818057748146363859824314546999589501726658108441179579696671223286195779673777423551491902765580639708723089620793442346463456660097045179408353509714705450524429052579995429033565931257939645449452852373928640039513937062459509033256815955078628862638853949323462847958732279628241410723450304953327412164489960667688809087468195669611586469753664553067240561486302930117073487244924929213578987317218269949024395945530344765217838886249380395603371585554903302648206637542721418826165489258548184986263653642005993645103309157890829837338305232113819014616617618928942082470751189099879809008242848005902186641591919816139248609410734044033629106939353485403925215968132033360911802836620410870705377272529117001518638998916693251372335878241694979772784512010101881215172344876755521770230528075246244179023699737317538186012232503263904346947749062803097933522692287907214572096145311653914447935275836963355599011508528057352354011359427809961313220832643377931303062885103183742573613671201264001425474977773279475995737543700962778054989584013297056624859861283370832176531246112474258318068736543488482124292884182425501056664528666006396128978033362197992429476535679430893653244533597198840030168930687515064689291292838484077085890402486452863065598329042137646477416115893690760238747331082253727793616891570474544656821404727830239714036656491722392659142424305726512581293188856546186042262340941289999235103496971815489806596372784450811466879744528975425155023945851042047326275549919043188406169787733577767436411724089539263362529307183856951065429326177865072559386781735943503807455088016842902576765976621956226824051034084917507273952133491626924838764)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [23692221570006929876630333915536912,276876038923869125825764884,109265067541,152212670988399807970125269835629207096,4287675363072974393,152211372587362958229762003364569685569,3188933410080267845,118390286195051099673714793982805239619575246626379,1246933512870478719193652330525038274420307,1246915564235677347771662231750759300996731,246646842811403803204689538,18661966139872606074480217139224199,609855792564373712666781675319540739907265,3260969009052131018,435231005953420813896261328,288958951854499596549299935,2367151733444378655951876857568,199496669756871295999647462,108189163324,1802620848399663368703599353855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 187183406458533573954058476698826883264405224628045174490501472728520056870999655756511954860397314979357022015154468046333048451987011829647697902551120901249248520583158672897124852139087118208947740572220318457715250288957941953852271972373123758258213672919185619770853209227270236382045162564609921091659845173314108819074589843063482038574851927172327419952199883727983834552460464282038288548041058186435746941783974125683175029248583454278568537928714373691684912672013599760939217898362016580060494914228326068165527581595822952147626986369742394740817355527645227921898748310912713282732538111779296490007387683613974868501470544254931525650338189795670756346344651133910218648451230582495461318839859598425021717133161034994928756890534504795922338755779668020174423832111672123700950531579436266796592416602649331849111437445853119899745006335501214138436334545964603886835491228976644542865381383263655541120254024172893936385855375034883369500496404450804148522959399950607287750609038839694135296212042864976254743673194941153636551062189890999911504024917758611263734599372865490304942749145242422968846272449221951747945480620636034597958229763815151903267669226427198579103032576655128828947197569869120014281073301254232254044476264917287170369369801009802354386279518764641081703400663395370648959549896574334984908944842786379261446394898232006058110359588562111525218578802851816386366474148137548231311994008812215616564676330382880687046999190338454490776987942608487568817437081557293387970541930665041436859406725016846259019137205551723451151355289961909252606316420713369997058219856898468926282961904900791727136829506722297452935325238101030036541544476606495180790308838276813320947954066064656976077083635620810514539546208653907069514762901569932915737092592813404254530701343714228855854236710850766686036010109500244506871613784624958009692157521654006354451667249647263449962497179782365375934253850745415320902864319381455548040920287445097001218652414044470259868921216425917277977328607978359961938345277710064065611769118323201049078846689251328278869576289309863153586974373283510678037490130635853472693076104388048817268607471580514019307170109678420967724551789090083389216318143450371707538104865358632594210124806399694304317426900437965931597674746889557787842020184083773189979252425121021699426617537720191594688065420285946915275979718245911044058592687246417128464425825736204872240211314447329193941932686084441280028293375731893062525481711509213658943171626577902058801984157591368793336358671203252911827005353342380790050474320030957382234643153856673828227857714172884244412731861662042632091525382995537556282549001132100532888775347048846247895494107832276096639667059629337695657219919413534924353159420337756)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20040823328601719793544215804485636,1600809227456254112547734458093960803033107,96915922988,3575294156582436041637713092653,3639086640470859870,246649647148736427540619360,37887217126206441812831572287729868909,508019204366446,1663993327320821089229205774449,301058098658525053990740142,1285060425142518177196685589749985197695152,4866668632933335279268282183273362901924336808067850351223528854036687,282919045699420644520042825,17201513783193225106105634880889223,2258264998077729777039077155208,8118369696752987762333095756663178269399622123,86238945302671434918210882640266708339593588253173,2278051486080783541588917068279,144237789940113500377171482270798881276,1775068362087489550576862963927013939913215]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6585930597193078609794335065261784574561583020667432664010888036502456893552050220747813090761447825058585259737655717297110884567585750925336222194990648619598625660620131784378884648849327493099933214333851779354267465610278863125560109617027046342978727086274691573164831471194046935589349409688561559739814114367477990391589598498638873333620715556298726540106672874488559343983737322321385873470926513428786674827151194681802629738075120079249686256606118640254797336908144584127433176276565369637329668643559791428148486774599846311013562046938624913299519116177254750579222804548526377273935365697733008316666668250069526360835813043981768189171817755194852367387585132251461700892996650447583148670741356997330424934984769243765171005785397455750621794065398962356939139649110397066297176323113157567187440047407103285364782331325901117081563155229519972260888133232318518575236416236954504039561824586141916065290645695346834708390313856344854683016386022071542723879227253736129665228308837350018651632353546701070999101946299890844606065692716507346939592916650846785270804382911301811735958008179120168733450291460559712831667058203689016757340773536579154480336499696560818883997628048965541346814488459435522169161710385256510757295136608656237267064650768011161932808187605145458848433136054804532630195510914282893741838962235289705774304658016513327332009674212316705684076349043715141434507321179278450386865384281019085074383348050137128118406971211084079346220488500076293113895673147681929093612253686780472654247430350780778083069970984668379738996407094573642362851826311907153679958266672315468037963907312216841906481067434128384691075730527490549310005317369951781807879513111022673862819163681843050336660695081119714982442467215298568677062634545473088881294830413911964306300959375335225546811094046360991011625953706611610896045186482523644023942673153558378690333487575795222735691234519213999735090576102176235349812743266596671810304435967312394999161318241213606765020419768512621260218904093435395174910594900358620630674018212218950023158799795862810863396778168094693840479353848615240275646768080447936210856273105961578175820762262348805611171707717902892468196548393509348339390180129758429340623111633423672738171922204414279096667726264044513777326489855329178844446626656825728114253884575065838191657047987125099746579718884933626092740804587819164599369242984271509215685131174234514845029483056721417161013691234923234082191450891842777772579300074654240719820673386856160825948919909583410180445105388130318595415549890387408736629430095128633605709079270476412585931018401040471039417039410123344199915763901307447284589064686645499737685466115387716935667032958816728504767993332194185941034099323627920290227241101349047559456693706)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [216683149668775398526424862748670337540,1921499362602285973672388862469,15740843550275412486029811476144647,436437274829326711536165555,74445287366438788073227895163492442806,69791042022270743177541075179040613048,508027794301664,1980944667726472660983952548578,31316892232347226367187710040515301,3206688293241660142,11481879691238051098864190910807869653671805515784523702942784657983891314636475284927980395209465,141579009281397310641899062450952774398,991001291643434076156343312396122176267137,88862860163,3238579300419571511054569907076,577186691254561219306671186694111450309509,577186691497950134550491231781478465741702,601696213077912652584444184967660339143009901782147984,2446452440215818051571854418833,2020563584686955345891461145493,203123447143657589485970328,246649499088395080793564059,5100731884957135617380410101218959729429761333460300112895]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5347321549515851212895746403189500601997860021900168323491348457905455330556903851052012621727714840961386874622354757209973780118508512106505828735475850335481720995552820514809480405690518485440793580390789811581753214419891399967794096133979665957542529989171201779912948596190868993424565084947579823532823503039235237500274012598467313063834210946312239412429334848279293656737779304123368253279552176973844575433545494914768069351254900343414891862491043538564493807437821265025578600498567302533817682765379876191588692132639962478818596794556944041303481313855951972992396575812650603975047376302807162183542804601167793141427659532967860008744306203728818767485466380637388610580434944317858515336196758600706510276662539824133695780542451420248166146949968122998942021812885200109994034059070315351836128533725805936971229364279532496904838122026778179453532156109885796056204381334994833407940719370112859366349088095760879858405139589884873451547647909294190066978344006637052612594912884444563371516275616846911035697047470862609755574925260790528579361461720802997004138962103433616631489014296898507028812504313048196134843469582159053344449536933525867487871377912195353879378182697793743583671117231573787923622999216930417082248377389207348408726670810680954247538416221377164338998349832669588222861093939363929248726403075386437036747687635916179094883694145327057750340289560132294329139563331776297652598967008214764160598807509096219087990673677755326511024124043684919130253664580134267340449202606556330871982508726164312312806581539777852234100578280307114568419914918928358983603142140696665753528364804921623327884686869756581051757753905267413996278921508209018242885453316457033105970446866896180446245842527401683600139263141699946435558960240973509295369348110085542518519869724763923462818521336924597525920109980754274172764135866298281207107894265137293199099817593428216494615198998723453930208526546038285244396241645490955226912820803089322599603950126579047320215449394509988036564799191150179880443513162339350570509371820231921518066524742737991352715098281028326083271313263439946308957077032224634478051593142707465160122147696348910036776434822964988742446138781951670190555962257210240207672523610280899498346898934216169958077561392697276885575913611600986430305006161990021328056793773353236827651765141271445531667588804939938926740546619497670146665896685118915330324344451302195442424592051519888651299029035535040582018080383026726438177635864484559601705994953065733596180305014760173036013439172733298505405362353357133772108181313201633871541662776136059295717618410626027579323149397072925682452269896426416860542952033724937605908154064609862111743266019876947791463124240801888164373637148523892477)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2367224269879125369826830525446,3188858627182404622,2446452440215818088959276295183,2446458484549317859571072050194,31398210059410978135092216036861018,238183772210709203681158310,238184510080472146426078376,9501228269157242238093570145179361510019998895,120971837358817636249553607203827655973,120971837358817636249571685374011548977,2961280731619646329477166081332,598703058260056533215845902750041221336980000749036876,1951173652671187286876158666067,120973378871479629984190125401069233520,991001291643523269495717222012077119546739,991011925873167462344535538331823131239866,9679607006162291366298472639447749257678988740,67797605765930421348157676789390550477,88861812174,310099592947151,8921370778381612030473828729626762018472240600,210803188737930014920831965920248679511798450163500286540805163847196805867007]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6388282642092110846412243944608194626285579690436793256320773032477301771961389746722022925100257979618765247343522972386568598824571614860324158376275092291999892172156893247384014647737258076062684517886887642071531567027581007537654449980334580720789421226942170021789132029745938571749866326647352689311460497269950377824767982495722564414267824008829896970271520561996737750778663025516350110738593463307423281751269562151537855950593863901873659283211796428496802990749767752435077034844969668412703971211880552577848010201117433681799468885542182552910923783785507552111761600321558746347269320627279261378265008764888197350152500273017351413470734055857640737991862874180233472675899153250486771912797736698740949624991680611355511154704375849623786013930396368356698273016820605064253149181365588861291474137642838818290260824777364202636585264946278057703769532531937726878346111782992817320115070908515511822067984857116298061649981131744230371185350906644415497581310348278419234723394406879588185843014477933452176368091277240659800932066075705567013148998750877213959654871804405517301724991000988921539870970320329141523064599245661042213378379061083515706753788926953040542311405237939328976281281032834415285726490078507016193167273887070022260663439564857178368159808774149150710249858031357702098199151358373711633070525407328567313102788947813128683573871148661868223023872755320163532174431357636145055956618857124445477884140252069918146522179127987183602248414442322561635826023016219242739220822032150972452221140324028123934062902505520864029526642122008906603229202189312664963444044088613844583384491096145364636447363957090654128848031236549792433995404046634197529587199220280701968897818454899672956163503977806474927010822872227309535046496035004979849460576003227635132744572298768674361673923586827445966864913511752521076969835732992702101169262413039726942156738970217601492284108103275908644299278000641691682821094286805351850002345066811337214288000652332704415484766225153051051886204751172904057833182072864105456534089705241415566581840468054743220592859510803954822290997426040241980512988023191438490205448136929840700825021816765585487701830858172670592991602742129408374463578438102648026973529163919685971061526159955935174166478771654825947442847020104094463599498927908066930740279595619839578323455752821102795062446890711259703489565164367671129693704240701969177727800502180946113593660734797690629615735009543271058384554135625468567963918128840606506981739905962662097796609033133218639678925092649770989629531234270274883411562770457877947605428064693274181568731128940211280920430830003450077850199090619920674556541559916543670183644123283725344657781784963584594895749786353168283183075112717337732590743525627928061)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [914788676737612063520936746266162009253427,8921289099315032069899604387442039291579115107,104970299223,2961287990045044944043670710105,3238588973006864181585641023324,1802620848399663511641990014886,1094469065396609578128492994265470973683683,2367140848684296909324392048615,2817645206883008623569472544837124055846464266893960229839994493151224,141408401797805798409345662415126330397767954081791]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5049106248450308799667458540216422610943246479870146378070923923616542726623173158468028866231825550854328024352658484975601252309237284942820669485475645540806462137313837335769919595845638971110902285325143529569381584637263219309743326204209567382369607639214684691447189636368493309713871134666120802859888755218605715271319540429909860520915391548371090848026822951418108418448765449145088865977593244352913682930727671449833309139298982586898443992313048126633423296061240045580428703508179112373579475073041976265647872554583892693417926134516374569472067935930713336746508931064280257757982116567357160221590170015031428109176604716641835844356398891870398831611847971096818483756389792092975558717554846027897409683293388134774424903556411084979427035966616267592426858679407261740087454899194701164582866166373294907293927067465486957753502296046119470422495739776408434602724377970522882896157068775717379686541052008731808032692551153402084477367050173855792052480222637524864674496599241517505241929978875334122353439487755521579719522061878945244916232599861993817742617955745307326473235938697899499373228325662275702118386056232088104206664008370031935009642209337349744420608191671925520601297755339140554546704420057427389038990783782739191268152835676569263191665316391802697655050548688311683245609436056689086073657372625859080037635938996653771877324550067335603018810156345925475274482071621750598731299640604130224816585028001642679713951475039741933474358453888934766641041706486583664511975354681651728568506679591718209936212845382418884618804691421901828517311205145494683322183109384357249337021769035534382719233365949234528819640012345565515273958630287777443952964111475362404652721501835670121801456218077797174765610878300873805068477696722361588272398624401406240849574226629411522941260444551338469953236778730827199577614772550186674786404596227488173765742906460071934618834445008280606685883988975320658475633402476858272195192224094415129139112605910929358673305182353157217620791407736162885252822760957007517993067998790306643475579890605116696670268702695157023339551689854968482012497747067014314758507835696203817961179272822339224396875194582637297232220504774368458592627973821299192429238485197784397355307766670856359499218007317532294915309436640807401774632934636187433256267327267395117679165151962785955958592406147555908587462624940858736369026447138537648797477541733721492023635396862219961501995555363404231720845767504662540863336951395866560146498248644758604172941664542747341398939887158376451214088288899110624889536970455602431833727849370043502022558836696024740039911685139690024783894491442368472556531331389015091160354416463368174283548216233026595076001003880972)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1990827629661174644070104082579,16102439382782965874954212630538979081822873751,2258255326671172860003532023966,3565394265407101325135066704115,26449272389840482984091314104248564,1802640191950863393589467195783,3822886994239327986807673792904,120365155612944708889484265151690688662916839304855144817395311097477228194882309819935174,376860119233307028858393724357979031767211248839396709590039177727]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 30298091245814028683141703525660579642087514205804979383100562442866487314934289932897692265873641473979990145640487146872374557220517373318700684203476525822108418036068094522411690860005231170309040790580445455398593452476405521995709860485914343962865471525344150494770162931481563833538095758911081514383783172493941421733493523230697932465928580506748168842905763179725446673919230153569894217285797463007203785404628653638054541257685894737172282902070777431654357090646697201967970903347347025904919784136388564161815554004617015342686508761207839772855147703270477162991275155942229424899925778598575014420587100920561558844707703595250910635612038281693191303739992062067318260945939338849817667209836035234090490938915981904438329081267231979921197467379128202935091940645595797473180465197218215657222447096772621709579594546542172336464812830674799666754338339503814638865460880425664873371527480324575626390622495095345046759161059191284644227452155706198686080894047323030465746086014260756124475151898435535865785426413050132986194958979749075795521869490355984381734900701990496581805929344610465083004230968012217656492500198276286359754970641636659308835670234204628332159347410472174348894673692729181202003251617827455272337563118861118852441928715042659797451904422195802223427097040042400046169058725477722746155032435221966116003341857849844333261148740272177384942440358944646782233385731221771849106042719461362982591508511692012567284971439725015837334609851870218774115084138806073766483237787855020881852377786623383670649801298849579574419800827410047712982580959856226252434461379741409108983210891520841041889638487132725941295435624288087417723232876341550301591565257150447342510154238577160017593634786760653404578761517839257499811543281507976687061123812390588028167226616293842122960063941705514866384097371089440044677325711234558331319816650437230274758843109518776929163825237344067390494424194647488964846718751317555764934009545175775659548511259401790221425421616963552933567749976833556585069206011634437266944484083158716833354770542795577047993050704568591152204517238621428544228541559991601943972035197930314145737349317953011281615674897698310697545897742811238125431194276196839213341564608776117682932016329816372868124588171283563841205204236669476893148164769713733036887493779653682098290826795311295989967015021233460246442569921872711065210553565655740625878487807203462691262639023357256159605841390580801496791140548245327226059026363223318587933635234204987479438860355131140819241085508242385451456495715691568873677302037222151097380366768256109234424978027535077356021165175642601150340414793854638039979479848023048647144115789564401423092972104323021)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [220046490283162032312330803,235767396311010240947759677,16633497367103417061886044936481342,2709793904494646354488895778732326449270085253998244667617251405867712,3575291737255057282084552977089,9143877273572724295020793961384865935975918275,105504942790,80271878855,601684519236093004730520540591379306906271555986336507,2396940883273500933516998814460,20041387907849553199985187104041725,109263891198,991013921013284875581729849811861324180469,238187018351092676570622967,589722493709769204718230774236266551413399623978658815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 68583025744271058362102265379531146915146791731334971652224110394584210862721346112199221841985716439762930573247436154500735950203064834279347001143036565156191180776569884094513656334997292654701558716081167778583097540348386416875823224825189606812835329538685364411668180510459680056635224642340545104457692523994817273209303348032252763754074950983319981047569256605431995355386685907460776327854052612855406836415846334342729963304563364963220608821119624566947511303521876194259628169460955539841728285284745978401675221529377588969854655630102488572571854430901144355610958831484639833391464214880918007456433631395574615331955725567965200065680495451266424378481967802052965085957706444068884270801481927430626630323203871785302855316522390383498962224200020042601610187515917482988456130811567096453459069418162685743148308440252902604003881968094616288861292110174145108986508314921509881396119511088150248285263828539762499372230754378279871609977542485734929657338707636361821637283850646384372574454586535243550548176820521173606726122342812423697677253375589835288325957947500215678012043264039816198734192596715283728658135062707926333341583148206791661901381651882492132095455039167704291346146861070921292561068639082206968665651728523672647060251524857644048410719571397187618841444188974927809423416818189833142377864534700771458035711841720463091099080219564919916397887286453984895511990808026979867047306799241836618676218710148933373289830435183394714733482448135895832902978066092468255415109054596241392037813036237067455551392382028466747122947784152201913745712353078152043228831589082677581020451292803707301848157091155521553328784185405974812146905975906732794963598073055606078208364599935658354935995500969872767140384415667059442348935208650342734360141776841972325917770851667078226707001918898877214313146411228199165143047306152919486374579450056770749384535569855380165194824981784491941128863661245587791792154727985993429058830051038863766179742692580500333675167961166396335897852203042500669608347138944237214128487017823810437245067544093380459473869537038114664240713543604607277761373540101363974870277327328474224716232200959378332061196797825174138825864942410255428486566147299316279866612883623596602986132742152457191331028024368294189671364846334577105690343421360379422319647246477668895523998968668075514167396416153140086688402350114822504462123637225357419910010383920549121948907066461636449172401085718971493423194949054198071421301059724067110901467556695941563951847659767377998945539331571970984545924401598640931867544400994240995454866192361839700950439594310205302414840725913030447256031008766768183057248453486606897743376973554645318622679841280702642108751408448343390043053175711960649435133)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [120973135482564387493319619974254832828,298631538930970957227175101,234552418391893227044318398,214005255818370427542547651,9612692084663831327256901895043895042406609910060050099398,609855794268313996819993442015708583177415,2149304513069284448745956093131,24352242315251202370764,647972071904853103229900819618457462058192,43978389052778664537297,70455412641155103647765980082675723474,16633527038966778841895925552884953,467872003083015801613331675,133603397472060951423561101649300925671,109263957224,8276025394115401534195717943569647,220049294602658404259015935,1960147406843655280451436709235893497769217,58858568944033287891791975526537625101314753398489468314529158,544808721651544391512692722533636148742061931421511102,66505818360271667663492987487605003078778776726975,58657996026425464531187465824338548762000314247569253520125382,601690730974896254012690050606030697649256731683335659,299511762184825632660140733122359234010096584021991699145973444095]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 221966280366072848159608781122220036776559447246197028287573682186405337591112094332901922638743712091031502232842769826077264005378725733098705940641368143575048443315899652973872073520546842114211663115855356274956068353841228654711029076040670391838736556981237874586335239003811727735444639198839796968512213236324474194471490730650018722303586160100692087880426167440160278435101940086962648436653388476956690201491124361087996276157872997058829334327180520971476340921233338852301721858979559835127780767073774898262403273543822230441685589947976426213942294073984378791058367577476390677216711997229783996062291545021998521601766438525122439429146404136010122613078314828897472942815811360471713800382128347015333789760343898254460504702516404319950655368350083825014995454256027714056642944300669345736974810297017632423701396432854325969626022832730424131314961148968333683004363292483253607254826038789049515142057614126785638222160040246696269587168366049659882286267675375427376483150000611536192740298245867623092197466753455261511109814507102074015604957421407489112294945936109265488581415127499515278147739657993414997389220422535404030106194346585335303992074561087114607981551512263249899755705158868974523140343525274291437560402289656751774948831623756711709612388918797246655794632173061653724566954341711189702646975546983657490197242308563828258177615439288687951622655952872156882187176588068741602378802953802729270012837072149868399709109161029709103604524316493482676957021585361381954960175835489581338946369989013419182917937177500350611252657410905269220102258462772512924206078047264700131935910811436754654538974100382999408295701005364900652205656218822568970302240107067183723837522989125255986898081067170041019716924215259975576998189282426424374852546733398253753978862129601824854048554023886986514944098385346044352969426143992215367670938160812253827214330945162460080303791746890971746704311677947985313226131171336818289549208436260133532456516331036243090517342966019112549265819943677356522868999098376149552080071065905188934312914737211388515932441518211653588653961472972774686915542378805180825153109844521329618982625661296142682036711392243163214892802871095649346654295293227762324383039189725463252064584067407468226838933630197310352492041671193869837413563310136735099261026508885296432248480224490407236850238583783991061865346613676599844409908808397542015808568018623734043198737013238667476775833171521129898962666783536271257269273300699348469380478482041809102327566820803552759578137617593254063143865764656968273514146456976941199013674357628441196376742032472546327539013317227785654729143167316641243315594068442100753768915869089239615101051205354021573217399513774460870193205835366052553626135007291111485825647344485373)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1274170061470987930426660316492701957762630,101698031350579073190467469011219394255,36561813181366721001968523181432981263345982090050691418763051,9563316983724798020548262756088801528749180943952373100339,2134320797911581731689874573277234311933769,991001291643523275547873204176643464638309,7945037622492849808759193059233720425062214210465078718310,175517485319670101957183974964242629174720161932486287725695212499058037370745,40378781435054900124647070880273182150770913051838173833342918,8118380585788729321563318410176690546379599818,2307782599648928689904576245707,58858863281953088212285094128356149252999561488581911380176853,104968990678,85142640646929610317863446556926094355860219506654,17306679629487579632509717444350713150933446626,3950015631285585507732153262443784385525326925126432287130137190215669,7160399905568934866679974389462327738772063603376758730747,2307772928242533911253317988349,1726880723565770635574910494625448431978277948977685199053340531003755177183817727]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 646541669986077815565766498018663948804260969966658091984443033309174838785417064977155713537775333762256373298937305415440066436141201897087026192062726923552776826647653946599238184338730700533324313932563096241036543985538851299348414398276740817126070834080527649210322433654622558712094100338426262554154708468905456544999669197375118147632086576603018285292321204149868715318980379631135848989366382943818031643398092239522751147009030242892800880441446704465838110126194521554181514098019017370661129225164862271297883460518205813425673524986523419864140730341153459136023768934497700896602534242361736060511189413813122392769860400630398740756747333555923630952537192878397517269605892948174522696427161531357738500112286763301955046205044696650504265547703029236385021668101907119065117851557722191304012897607604625956973263679858448369626248544795664674032954494887352795654910385234906878234496144761458574200911400354616013420757746036950213660038366778983862112013190088380934907785923966612667054110486162024386087422992173984584382445835811361113010213464768368869101228661315312880722346059240564841048525848273993329721493463337270082830251105499514901013772394277851639758244540804368649192498855415744272549776865925871736866918789713806650124398227263494047303332782306540259658549995441860273737825823322535835277187702558457423035541181510453866812841915641618178805583142764279490795396294786566227854537161056380948853429225359404141973131009205081259066600406951919776318141798445806722440937747107687795471386019750393419157445288885934460903357945491902043333525157592254874066844718675804062974776600055025589216060019412790061105217292478733283278707731336904684293656400699718569234612163311089739542084135782802400862812918663774048487268588216631845224302457449222661737172359805376546217805203166535915358272474325610193591058007629150468539891715604890632656736771173463161582155088538000598066115441731348921793692149857784574286761622167806327812233330939679021252135915160291252418885305343876067006135195628580820189997914666067563945482904145864478937139547281679595892486718585302056688458028713314202180078424893663235897795394500532600416998636693970461267777681485981973285193697201753064208492916975548823872335533722277626061532706471677860008291326892962662830822719052252005051651562460322030148570200045726665149388348976808077571007363771555087180813695756879242152740144857020484591063710854948418747166511125684250890820416637015085369480401043910541814222958531964458101392655330897300977461970920062070402311678880403803230009159900075036545807998130042730314399517496214357140504150171783226978220249888882970859054230625290781655826022251768425337209095868262245101662336429521543366370671662188447642894038662153985320172453144780)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [18905186674715212826199315438645371,1155436531570104356872884400310360255702052121914454151,8118282581143742673290599125165363405200568658,299850058174499982419800410,3206688293778600283,525629641797980,210378478413609324678426975,210378478251426954016534880,620742834869557687781642854981856970092897,136261853503215852272865463124572156259,76006738821345273271893802708105343056955386114499,3407083014133257589453761556932,3141177737353738185591151636517172302499712759446563808980640268300799]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 970220458983265019307862053158067221085412152554992820507458345933826083284844480240672614336548053176506077397434812022816860343923501282046096081903315509754582978832674323829657315683331132055706730198294567401698512643368300055467739243757078728211170968159235451534452843209658702113233545886240649404144021258541230497210041996498446513586776621306050991515164883673265142110608595164267202178468143389226042855683881138793746119494160963159789588943232857198499819130271910200797462738771240237118799724835872554691439967542943142535125370171001905411739264458085918093613766690453430233361127086717365672056923579929546877750971240096351002322657852428751227660448906458113570914269783553048404068144222164961704333981136348860093470323724774367626932268360367494196443342643680723984012397261419326611350343061407617269983789335027915252848656538463695764633798929715334603736078227961663926107511928024002118596152176677816042303375134156457477387093183327018701250591848861770445932485431833877642301879593340806987832746681754147029987783744631276648695437190606578683064877268503343883731398409926164845087855543490062455907966113525201338196035061325550316817779207284261187279097937842251634960594330544717830155599763483273877136316321505103231994448256719893280119929392707618654205517498562073081466568473896530450787126276672462548238068026465270328936803318141396597919224229729974547866148844615096835488635998633498289666556218709063243310459413850808850198487968261822593867273414805194170726892206545061548945303112389507588035355294695146491604366061941010104359234265803598455093937463638834459046161984735621634957906319096460186116228636572873333367049219285023084821562751932791276249609914571202247467321123816815434771907880827151431715259138402739805663251501757205680738704615616754227888886919681305564665675397238793014226423558533672710659122079820003606318550842290219989033309043380278198885638137340193187521052135515454243015838686505486603346187898245232044466757142359187790371887393148856942522443711894935562433829381104825298016640196092050169815363470911511942031716362190891711562365881858571487859959753627435238118499777301560573310007041633377688584794153146579159860023193144196407209628072887828373898010683360164790259730320522478273221416030338072246224666869986476045405941017145036917057726947592567329425043077636198470267833448796313271387135795355345908233896948632372932101872714822020484887423531533036243398432988046164927301569450065290040681212934602977226784584305079761934523960090813370239144477729434618066670523564884220714265289296994958224691674354054414407549136744464704901608179057896456159337477008148400122912521789622775472517345505528257021975721573752258873715595502552645093383319152192593088940098820)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [525629642846742,978845479600976136044414218725878341041645311962395261,299850058174506587274293944,2307798319817230951899246900024,2307798319817230951899245884217,120971837358828524847152367596500169575,1067246475961804862637849451917577376248764,39173577901860657417963355449877813693344782208849947306177477,2149287585599232846682451489735,357111050433109038495588311572115678518115922784519277404422878194,164661756124753495523464507860265779986692090453235567924133347910749283038207]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 143251079517627087859712758836675151426911007774202694882695642569168655223502323383403369553350426820121414708669022235418229853902502498663397199040512567449619662258718544565584709846838883835155481072382886340829439510163415634561826277548839248229404558530264375202446174839750845056278515614823499344309476556859029856664880828316564912519805525799018712735422574840998040915077138817671641210530040142469074403612312256009301057653621597146429574418857820548392042664520647808068949186694804169654649976157023742570992872608702384209975267391731088170627805207531073875928530606717033694834030946338933154457504105657843819025817678188234462950867929253369688371795101868775583594691107343536864899184619263696745974059203900972719390120301055707560605509382825067425943221395128401363353633368147375906596489685276096863288657580051806264144126661821623038865460318739692348149926147804468179872540665227845462228132999623407150656848266843907002570351842908421164183207469575464500930255621381557292348568187201723266642567275513892957096522051255043077328790008117843041589887543823866583570904321776153568669510325297933082114384552975652293249316965947751433155991858195542007362151390343475551101323949404620059745088669568866460464640993198351626957785384081277700521614303459356723890888245028799462740785173385336439178948788541598928371772827164184035326364221887304382298345094116385493193836111077599545598662575565006894166998032005517932990580097483592513885590206411042163017255071382467213228163647018468272146174089670000706743346495384062506511422355287112675836918266766456392613784830885112158251454456056115508730885426339638286150205470294010927955586288134478987096429017008421615083029106297318071480011718164909954074388196811044396769357437901238028790391586234773638626727883328366631284983344419253127732217759617236241104532039141562032771832188866181866268911991743245276152773888838954951731419443627496751866592518960957225107792108351440988111840933573780031575598730999267257139499375394686488566490697602713821930047318223023528052874456825621538001646037954153848127363227493744654357706658401398822436507300406138079943433636757075442033338204763109296938941770306582505946781084527777145359482831163959550310552855031423497081517799035814490421122091420058558771673166779694722135500739271553972796176093242195630525734829052879687423900108026761978915362114522399684453836677475358800649557642167060565804206092458275412196071592219778619487420712720082498631982593085469975931109233937287195125271411261028281788618257931129859895437688075597172590354142857411430548544016615235394930239367043009314269819994813560238105616349294547076591566653573643550793037803449897006393447395022735041)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [117650633351044933053767892767346242683,58859231134771749995709270796540328607183912838924595437450390,262366272757401950559024434,130279110656911846917235097809304696195,21425474260793728087786230245949901143004079150309641761335268707454367154,29074608868498182747571,8965890571100954026172906618808868546403644925,17282633485442978456169302061397503]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1851369594597704198184611327601998018307860749034202902822753756889532887029150102854531791779391590937829357814462829035892329884888911226068403969795344651559759159163473309421376006499673977981624702855018921571434424573405403962779489801713862402138078523253732976204509536102181020417781223831447018599883751332743016617475647320865476934277382610316859925775867809067179178677222630575096608084320889046593615802416401304997846554126549646612427750585095181061046042632249175219828292674874621767367252835841126573350489734920151572414755087280129570584898489280966048234722970611000493128730857064990056428253024837520861780170347917063406493839820526445973798623988511418838687347257169540753442266421495411744223994213004358078642632500517249964681608504714165725533438294065152413666023160736107197387664107189288626190285495969628335002629894670529413393930465502195483080456745240574939679774320770609611351187371539416895740498712047574435788220587459563126731567102748073286538943055439338313995427317222092301671522404496127976882442259334003068934772754555602725627181640371032884975739391180968901823715426740218118631989277413499580960736834332628858846211672212455493511521630919405246812739399597607647854834551917690198230915407565940820534427895442993493280184218421130849753010472622805123556857322784330381972859152765771869306456159972763271578662899862496991131948549298956695071275787459808936508329944234903760705333093331566647327056319316769232250633015004164065867037068373882532567833607047342016062901317663483986301545094395925457262677196809623424134994325177070394195711627465129229226887660320049977752876909114742940603831250210510824919774258777178963402648737513420611574672611305396355992859104508190652810478399504161707904753554827535713266450076932528550342256992004540803408913025976536244028514093631692119679097133233092291777778288394117705494426089148119608202493124089323242054661214057432345879285991900727599191561906525731842413624686668023362220704488476304033794281243830511440934369693744419540724486823406143240477267121292237398239479431963554050282895037517988903381927268919094150657038840894774736436853228938490036738296612454164352813592270265594293976072403936075227602726874136638152525124430904760475563028729951889092477303631405855306620713676108482224867113060649830975167747671146953195779315096342066247350058664632772134500810089926560938997762466897637939107068514125115517762991526157860531329547999763695003548263589261002286191019684263818137779160981197166640616055454863902553020664726294824260928041046901727969303198710244971940085341985147307851508757538579965934433384600576740136138932972120434875807593981973995807606441371785145457672678426920473895741621842672)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3188849830553433755,288967659726572479690585763,14767069990091372662005901830928103,4995938666646028311466987848407895711676511976,544808721651495369581774047963048167257614622327748332,288959394504290975447463662,290177471025944645061785327,299850058174499982415574847,543223976638272,8852274982684876166301605384989881742618202755331323541327,239273453551752457107313677977481656146,694485491155014896565143170779838533253719770649868221,877067967078889387724033795645865566582103668532197334,299517387154628348884723040924075471837424617497412326706750339047,239269558863598366089446624063407798248,14541033327220176081044045016264631905234958320,151547732363030680348168959081547282422,158861244975334781503872687420829054972,23690844828339848145218240549894141,2892026210363343173808031938559]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5411941533830265992990755091983558635114461835617105822903516505445306493277439122560933924159043931678760280224945234940678938875131309569031519613623287680907737639054510734018172838581696542650265106987062648012000193127380237184320085699902914739860057535482127108561436843437875764236596085867073688778475234715599324718349041045401300060650160025332589407485239578832333562689723488866113581583694039006326590323450303544438864605849489635766917433591203867480422130916409516882477848365322397790409961612016717866464706082037715425555696853942992504722084059833101764350961917205721536729519687781646713537106786385797392807455303657784216603129207541741138859240473298246711886398380314525701075691844735478970339035010685245137005668814702745136906628011891687172242009922915458099659867744548089606525712858621346895401675808837510001418156922446902009250537918059573975675325820859617156621251310010051266406117840248303917609669897322157226490750581173092481471411810172007321351432167369439521189577887955536430273173096824061370781056893817963710604139686057548689733188437556623065393953729317806319289244190049491982115087394574782937208296270755743368166724812673520830237949271509643067836456259354803753236563987788478948300510344452178998138429554069281473297382219536652738174024175960978243695697853211570210543906860710393446748254173800762032103974421908780310891515073339538216548696866107012605910711928209783290380828238088906202308993460800931924065589419025759775578044946377633881632473673645323200436516797100229186805290289829365476921339878367331866625222943278161788391898516149080535105648389549672931542155238295538036864662812746244670853521901432201423747023001005253756286526378182780496479231512551435013246909260680806315142747158079679663937702042631081050817307490064795283617282548496175069585363709516152280494007582875848971038109449392377124589394013304909337675606984258314192366753448020193427675109651891759440569752114861816603554796966347470104784811711976784645692642427014564692723547304014739999822922824970887538716440451702704678917682145724459979068373828055817874166463214041370531356274890623286955986914876708405174816020239976936572147429918009221518062969472539790298958744413077935938322792031065041892432603274053600278394664938730135068592651265382585044664861280534150525001161424049854658198712913167801387490244270216626236607454386868754432590728349910039661654236782389026551497029097818004200409588291602066611090934381699694239072675768435896099731461353031323307803310469934076518146512069524884821791289470032960949644148570201159503073499575033388917529861439831682149140303590336315041948037126993355361855737867571228265043363063562671462522707158801239732088352123817665038392369)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [17217416776943566368467940445159462039855544417,13024179701569101190129015382299282037492824209,594063706687362705275963952554440088786165703017747115081312975004,164844312875151818735133589492362328222,1155448590475313509323267528250540800118042782177900712,282918602437082549750675625,141045078236721695690489368126746421116887559649533,218839925736836665145342207,97928727983751638531915680091222835867138612607232,10348640241182064234594760192398442193649940986,282919045699440449959606779,73780673388353370322566106890211834367]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 166434488047948512193905690597035023267576663384486352947983822175182015957816707940233409535490888896062300211728619796925357575438222501978256298117693151940512908483516273557759364555301908212755494020267108357465846746798347836852871847716523476933053392817043884334459582990630349710776763419571697518486743080740394350506040323953300653447105320486640751196946059293243003209510743751942894125011235563701696020167616301313043317600601497119826390171712202550342062775138634352549710735882928880547003834531437662496706562105428484628302876169481213513744231550615723477625252371293928536366046335566115399255779363533737027368397059556615334837434805808882707404109213986292053965158547872681857835166641315466808312065254002071106963482219137249178033172706039204601658633661419349293356615214063598693577724892741180451678841043447215595075728596104911828238956951949769062959220340095979863736974268845996785968445716582022171548914387045316264346976694587802894729468471101984079054349983091237061725630046853560038672765884536916925821856850817477500139204488973186439897044981352250962857831651954978378511662158287099231670305869437512920253061492522176467250157009544450334891683470704870378510703314751644304741842316691030123706270830636426653664288986363161798488025634795098583650543673236146310127064650662116719009983207211325325211929467601587885106434678785172055341908212987793001627119019525266636719680129355664980115169666113823040693281531429218417019189559367217861837083698776061183262578614816099629956878525058452335453420506728347234551048167574239074099642680858888341892951565676183466870825925509814416796395781111701044921088196633303743399887777843285825264018792986363116623641658669597774663608557216823373474078133956960987372509320170523311825010264310662258460959817093015307164354401171137936900531647900981903829903395601599547915130696904828607468869752086737594769682320755513318147081863698970161365346978962931779542316811999561982893199972002988086421880613584428739646642523653620104173885532086119761290668402931933151024789616301567356994670280989587246534907938920912180894819643147018981151900592251521874482970123527752510699038853655670465014775215694376921600368522553748171935611327009911322290879762536276246865732268042480671481860882464739136031532848680008506767997600307030138920616205334326974861916957726207643068938009185221901729185019229643651082499546045380565605736955634104252822934428324327847029890934963963937831903172236549079658089395589369547519552515463159057022319539222382641654848484554819034227769690819885119697354489875023670624031992071336408307373930235873419715578976351562458049409457194504937553155753477600455582166180422798099455594608760868030172735910713690)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [544808721651495373569701632217846981416686755028318720,141045613661488166976745129422874235292115451066891,119125497391461894631145164083242851954028365199920,36454675853984705755697,73083824749664261557939381477215642355043674897115,106697737807737056041009004632053116556147385875164,36454369606993571494621,29518375677939464026846,10348536785373310300914998279739229984011074307,72517542320234705233882318427055674900654993044158583383964420,29960647259322869431045,10348536786037924298807456216191133514151246598,694488048158426682344938485373133901349095955816266554,393318378829778079267321351910994020065642370698353791283675806531,2696313931160678700763669681724313441258870083990658390137665124481885,290177471025944637277059936,1600847780747612551633114220447398058244969,74445774203715785041210160931260316527,77539665216935855743318012474528310178304285542262254887844728,13114139568054844349733741322330134376143371134,26395095673694319941723047890480576399901243273725223857042126486775544768,3407072133801007154179487841217,594066117952740348974559093324305629473727587238535568476474981341,326596382605147585525379560167870888953494585600548546560342272544427060149231,25622356215511754156818418587037780753089940132140148044456337691145419775]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 206083334945035777136167788093718866618810886415010672190919009970489293297460564663157249783404902359282477171544997209891631136302198049973463369164746042384519562511885202665663198122097210780751364038982974547743103876259075405825723419835972812674047460635067710973934107010904231354638881618466883157464487138673498648233746452842436832700005769310808405331732516332290428740798194904980739851082496919502582059422590357920751107039719981198054447916717107361474524695128365150784335678423057183638407366552957475890266770601768437836506828492489370305645508937409292433628867086658597856845581438779548627889679682353749335384889311341422639898340427010074921791564070506953113351869736862840599467848397804313417118518376530026874932098716943338720077868629485913449950358378370075354565429180191075148435807415720310600220456157195038806945854573763763099721219123146379383323905219296259039269535959246291722370925048061915009275778148815935795181758661517548279865838507163796232767907166471780135044055445018515857180945014796430675633695063743187945270905664236054700638925650036069601100247182930019404552431913676121479091245024354291660760203783458431406539389632762171961159701341488557974745370189591494917057146278658630826690241686207384572896947473630284560351180456486902968188857781363327370240436475370174595033683997352886908709789961752463308815571401670589339508963658717687303111713087447491703647940299226513263573255065676234746020863905894049207222190795465355823048721197272804930382336501978453497250979076940900559393419834658066653599993856283313434880689843557436498910689085032214825170005384666221167725745010028115849006695498737256273079543828875622858709050853241337328719780804832434017698018926210624206526773817790211736041247173558539451399308447926935199182362490489666789930766212387066095432807883824506392328062393603831734707866986153276897096519510381198967057813218312284109967100915431740551090869010608826636982202053316766663078596910648128438101216893382413715802741605633985137758597769521897358897310776369557137631247537628624746238521837097582362437501633417506183113874692110160385455025202392654829797633333011505759158399304868794310313633386894720876452540018913119426797132998492508329822790881333448394042169255232027699110174827108362613042814765396429368828650489470845039082361754318149520234966730789322130306333659045205140192312384032104851724181127455823317518273695484555893831607643685248283716502125114351228316570563626961932062098534984642652133700378625335646140868591906957564994445382938571513054114522269847572349831331882761979305637795645185444146247072824886995827567513497136452121321323982209050907256268698494290264964419748365141607355871186266276057372518844509682583377892879640938981580)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1263249117847882400064747694888611907910907,4463073047769050105727513641863617887179960043238767115576,48214002135526701076748594669336937281433920284763860853243204,2101704867669137846978218495288962510437709,1263261748191169950512055651387890958089690,3260999799672683996,10348678352807159379702667794846281402147159550,279289316365175216549740031]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 125032325946410719532346833694728641476129772475593050933668069412309225889000587607873813210230581050081444787797620695723534422982215967041379775551744770769987887701572223039247517457690798171997113288679413600557078464464094546454529945672555911900966651979899907159910594562323480135977398873504372239145023976522053894500317147717732771108065013096021179221993337703770492302057042960395115316632796409974334524788102755431169128333353130349637520488103540366803428189633204127579533695076939308624444527694490673869415091391022334693463641816246879487300379993319311625578285572974919069836189604728740262653341759990328822426804965008226167198905251577985398081998840111008901580429867221082682724095415452394677752320348272204263976415501882010350052690860331617335561900554274335459500354113791454801772652206028366208468307016204139615717201585179999933957029428775326927146372940107841233823395958036544062384402521798846868732438516683657172492670121836357012564774585518889433911091739711720838726555977093122805980330616824909551792257067633685405551364049374356238720477957214223240718849095291196649673347730823851948898388334640614764576622817313080289662119980740225350885487810034037484360901056069943928468792063381653086839431589852732379055675823446570767947194677773142779049578211962955386059886643654680967037320686184327537834282364435097052864197035316604074309173012211187344711359126610173721974110789463039407127443784060381270068569082312981014323686802769900045165306287266949109547677844403517179530412674392604885661506957696156979428568204820522998200845974368364420503526027641622489864250609870541302913798566712248252874778976355635650042261673331429589968657430113961222240161744371634105120951722572767166630212627565927009140373816596564772851384300159308753472244258184782694195048639733185134963955889878679937458775675124430406035889632453477229128925095894885655270283459602076092217951887085373984925846737418372382850220126976410935533344346818878194700134197230806421682933661715895899564825891980194248769691425987501149125821395062807852722483284676060985853855964325684481863733623309390960459153856965458258794959556420912982410898203498620044406836280880849593888929467791739454896875586900127744200554843693703743718526782434153555097576487640338309831956290665773777787037114426292461757852435163850879250277845961446281987038251888756889438531285353759676785615038931395904381503196657197923872641682952516819757317349657350048922222104210171763439745885649012290195487932185705698213392405012753692531285513363242727451574186769023859403835459941960566449404634223537683013596755010477369040408739715829132628617330145705721754041139620204464837228978376676)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [23435222295194926309473181196453206217785703996164153112784074486679688770290079448593,288963674797513595832057580,65086851681077737096157994878440648032711573849434222007598834,154205214581040332039117610601702506342,118389750906384279386638521984132551395519129632616,148715909881000514939364982262995424053379729899369,18986375760852204857925516923223915,120973297741841216116296997259616730991,20041387907849553199985180930031473,3228797885154772342164125073301,87788208022,40561398749307313021102612764498886786390241263513,1285061751449510255869698384831250851774363,1726856294695934582106978824534891359993248214444745639065569827788335601804263410,622642819652026659161477081653629754814533981342023671,46807661681471920129510446308431439247257720926029667002171387,2446458485287637912091971895295]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1659932539189722535286836118954284329665445837747348634381102413920448471600993574517731788880251730101124415148126202502513530706806383417777462132689505887248776941094349093221572412064292341188557842134766170833859708257904505544606419542912413441481892303193893604071782821124558673406530151430104586521560955562146229097526224697572566717075503546692363368803946794847499678530759489937371776941431694009007166729025064219401574664553472001620634263985106390808027573932128685949345624018784120701608463140374185165979876305827142513236001850907318079677493800208086378066641358625475379218883730108907550734654157729830500927262565654919546687680223279748079278629874478682161229328901293344013481577178230697425840470410975400137537922190780643313603156023245976424165674019238214345078799276312151342845467992976091229784637109056394999519190426229192473913878359244377486543084469632152557544873380320548077737214247045640955039499741984358450396584877912591393822128281850415061643381272036946830775489358601794781310875423319701710797507249775716674491659288967013043956267877803019525028845125246812917058547323981654999176743183491025505263944389061273685966240732343027902879785181318052799047013269258276457087320244348171679929223054257690394403865167686486302618135826419083209716668776633601111573618510075611209537524360526272602017352261675426600499912104633766518222031148736391512918228628415996846166886922637001247723868973730049396266523646858380446667953991467023365603465972115032068567730699791645753106252802415640936499200427273863730943463057491244119425522158593843440059454248633233566436978731122764502071245977154383186430650768064361942679765677804977304657411160971219959632475800921933674827580382483184456901727926105725688641374482453825785265187754509333803051258886376034990348066380151034557977255150720297536606612923283267232207592881677404742987104584341091058657075834647003468468001876561865741213897390622757055916769417086803961174049700047781661714884918980641453953812254564725443762521035415543480099959685992866610880519425247209423796521191575512389777862926223925577345750621961591509314095079042994101374132059455670002518765061610278285855982718456821067487870439806902307686761971556839076037948988345608957347982609822184666515601843251193578747514759298884730834817265420722383596838109136175354649819590043032318128209185195892021082497679490546579266173379749143555780437671084336207792394649822511905166597740163556647412813308673778482853977713229382629915750868898649781510889538431675277359423495746226776250534275956184808873765280208580458837562937331180675757652216724753794403959210550177761231548886872887671680133364948964482654262980106094578440083138680406806552888363451180258813)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [73780754310006977848903078885227577410,3268289861362420637652148994252,288967659726592277073903954,256560476666736677325478653247989465502,120971837358823688404923330599361987052,154873723306696127285232268221658317295,120973297741841216116296997259616731636,120973378871479630722978693048621875704,5713828875428899663504885809515104000437869542645705392638,14451873889939487229814272703141180576851476991]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5360096815614346902682601030349868170542575590741643937910470050610787471902553003988873935499367547239588129914997769781903622524588600050544364223033909214160215783184357948689775854316669654365602767259789078142202701006048129646952195451364016034598918687982782731912831968945919221218161062803054943621091792410434707843274855894406837381455065581734445939604819938903297321216560471288240420555156935641456010856397750360001171104072315448170754397243487466300679699047350741706283692683210242015056115597631873985491325486117664207199583023188509222770043634257471954311524021856761581241814661058688647769649350936060151845238353921482109966778048905890797521979369242811723346301074393954732848620667662587864046452832735825757079143010995476577890046714098887673650460264469358776379855546016083115903197888930313173267019595359406728305781210482748681406858054653434606753322629583575829249883546923734910679566191077208539247948864436871103714367729566301277808192051719640213978351744442908831599904351854897873973355522413862454171880705325365304016461490082420511457458671841256182141034073245158763525444652606283458984648713262584967038977267210366112606041974209743127854247446876704227523793051656980562595134003875201632524641720452091055065089000112202842387396354557208141942084350864456620531218129107082048181015236256688727169286080534511517094963789800727586658091258592357132309522649036050990256267222471702155045955205050420803721156890228334320100674516355988612518035430585829031581324676379946148692079527492422886127058548092726352739527058884411397468783783974787745891522334787721809276007301258941825754870572504888824503092921379488353614833202681796975969355362004412278983545664182142494735459933567715707800832932766007972372212573635608696276676484472847209671429825407287579711892457146913884248737519220163471754912209674404454757984978846393118831137363881550722963852535404674202473112270821544443307529112601880104579669863512967397217808411702371178426323790380305096870367443364097746165786411819792385078216493963765804318562556792476316626499469359650613957260248871763278477653924127622634926268157880673251635189456816138786174169668810451638712841418280077928465165892166220474803879688176474569160251928603010146854297576118593216076912885023578548012597272471723347278085044163301320513622093290716012319171892318570436820293154258800708158135196122772432804315228887748399068229808033596903269573357067132104786235952090690529353999870479998154734985316141944330093228664026738835160524916208797188630321189177872454436716013603815663899159693231813866585195734393620550604250059059698495823355123252739000128347532424879298711505508047680089164264268401647262759331709214895200352377376765)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2258244445452181419596343329282,14767069990090782275991609182536366,1246927531182238410243010900001680949527215,3624938699202536194545957683888,120971837358823688405517827740407448254,66504970904723555856892622120718748448179712508619,120973378871479630723014853787036173005,544808721651495378886613615380480063388446562271642318,13024626197233527348755981272878908506225787599,13024626197233527348755982453470529223637091024,11775784466115812452796130536077303723942167249,1437473689711402887304214865081778772853458,1437473689711402887299492498598909127639763,1437473689711402887304215153329748989756116,1437473689711402887304215153312154924565205,11508175523733444975090447476336033681975231190,1459251761194342948961738841342496110625495,1459251761194342948966461496082130992022232,11954190427704057437933252575904817086506287833,14451873889939487229814273145863038359302587098,14451873889939487229814271965271417641891283675,13024626197233527348755982453542586817675018972,13024626197233527348697952833537406305839891165,1459251761194342948966461496055741907550942,66504970904723556992945292776281736307217526899423,14451873889939487229814273145935095953340515040,14451873889939487229794929152157583575095984865,106700280272379384140260046476792620775404309332706,83679087166780641633058041021813097773380200317703,71987609318685290246794049287968699142318800257805,2367224274601942263196746629906,48013012325264831908371708861698735274972980532377703303103256,398961902550824314258932507,3704061686203349586943040766748,682511407615871154030893693982324243207759559582565223,991003950505192748013595269444685141656426,1980918067078976781186655994731,10214732320828266540990363334622447684144350131,510720043743242433889852653205831984444180414429143940296851136997341218081688443621641033902163180831743]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 63400504502761692393280247398527065588959464745811577048580876448571295602324957047324859160984242551371674581559097881810539545524033041580029307761277754566491648185425727813354668392079352141402095340541925974970186255048193715340703983621575820830272882499567949589694557815119672942306006535690378288541324597479340173678729020952900317177392602018993702054279598249337843023856816762325495744842510054367153855569419384750764440319450388890804463244170134802954811849870332021709308688731721649516126182487907096092326582139133903410267220950196259252747412515802162211742658104224897352783433953915435572073455067128021542928838408203371011845258772052847757995735455629082365116092849337870559868059013764587377051969576697727288975614668798231117366961030674016610695693068773991696031162314254554135680273221790265204491267060674809308537604761845513023582707799534980274631846348316350155259205412672875349486791773244850598631782877654346074340339284603478469240361777484580104911110524936058672232759058672041139053272533378652482583323255006025814661391623535532636726809383476236023830289299607506104480058059618620888920651428341873810686710218122149483405871398676160623811936928649888145829071704763119520493876322386506249308884951227555221488442238358886171591536900667546826617437274734900627171304758802966536489874044063306282070968397831287962514505176404455715199606382972091192229611003930581647749654880483799698208139905773477587228789741066967965803264024043662147914666538199858064277190111357435785389929096250125994745873019532258912209861386142116852967505977159571197207442842642788211463267969078238116730492203725445262758791616495435877684464333347294294750420024554539039382717545132807262775716677796360008637232178833156372653551009118107787642806653523852584646662778126745446048597992311039711292917855414593029590149340007537759557544807563560324763329736943336681382588044757959052380457799435537772040979662164418761832383954030514466514511931108494456900926318545193404846257145410008874093857512776773425378390311433917396479479932171625717885824558289280431349210234594806390332590353034309786489530521916865367546513130793454521465764203148878132731021750611980458873871945608105402405068192649557483909549769557430024012838552333029088369507589837039010994922791421140482627636830409039356746267828257729602120519463475648432961528488581955403631548489203088736897824824331429138579277903783204723853441689980974280155053737526523231014227615465786779178468721085090827774196745048750238453750941088738666425566912640982138735321438251717670828202004283277018621865134983972307021396450867409210646631247754945843527462657216937962234742767764156121038342294643049596303276438683979324939879616232244156610754706447515290348507042146148790751640614097504163851192607131588469290125766011641544842750)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [286546265808071318334227661,156867889581239044610695030744224711886,282914322089616595336217811,18823878733037149907118840359699745,2307762043039316215410395858210,141045078198529645242667043991957550738930003166507,9006400127072235997027843235333423,13114079655758793593542636891650184420988634418,609853796125914654684709537496210761532724,8787484609512709001422912837027792283979236760,10214732302218668882481198806477287420361983457,7209541530158653935576783234458410454855489551323881817587,2911778842984184506757499012596,146229303083349387072233576829826105789452145010897833916835596841473833978398206662723070,1796842445561923692952288643982637547308543]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 5761845591268472317607554189878814502922695371866109292882468189414300801232309210736469265307818697735372963224607625257200854204188189077471675782499295304822354176213554019986897945373665861344818452803486778915901034575485441986116440931755942504933644102822072629184805634598510398461968615478434128358641177100263635071126047447490254143504302868924325261686570399004401035828478752796129004716947702530906387227380347233882889566750590860788453002712419823632641165350893814033458081659498661985594353119933526734703179262510647951321035939896118218919884813575366724160309065854366356698767705372157250211863029788587276332238435822909866604721936323773089357880001915555260643327796891098570367177723900757874719548023319533690859321059805745479098223091012381218924619956109133724425934655501297497143946884571229933361977034448290464913369831792616967510446657645775450071472893361909424509664522623841929890633859499475803850480757185675823906394795028031007105180601650536315427524194195733688314415730163877938340894891534534548957513717784428497485154547973869034193080622560255888556695555285317643190918970958497635420513146950186624879422403042306054303706744054705849349916253346221276099311342989074658408240980635420285819059056724460977042698733745959566533331840576801320824924816885685498777130812592365757330816064340873960128209820692246885727181985992839035081127982771774545077115486754588121341431333949876934560810944406246417533113942716148769034794096022938819586139476687738481181661763817942441128257628339986855801162394129361525175665852783706987012947061622151388244807979313108099136236220336744571114819851293155379952492065290885488830495103188975779298842942908421959641258752302710702155156515852321638025645253535303681248405636470029819923663796148361600510252458121271051381641588227020774662456676038382656787398532885313791200172064784343513331032587865819373329234813920311779300779468358323203317360099808236335576106963402458424075512654001998162968468516182165907004180987881789130596049410582698524589197233824903475457846590864594853855377528224053815349091116701596119145991024525690014566156064640822144598068597582099207389242520023630981568595077994422446537059790951637584546900037052276420240516112688313057800328550252031478361940152295141291923410795059072180287945540874007522942400376669289986750425304946611978956445892428749075522883218602670869360025054197050926725191777432708684445030752534828970655340030267767171484956750824950410342063448258949024067474283615474217787232003791100060401386100338176839571809571395397200202870993646077621448931497828627220527718508661470857505494704512446418917331687478298801329028219389741084165460272762729691946843528586898496937286979084639364103357339248)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2446451223467497819668452918825,46807661720394633385695837372373208324592002967815574585034412,23853213107970162070365619144967887,281709233769447780201416400,1802620848399753695791166277410,2307762043039694533173063075620,2258264998077729678079272568614,5713834878549149883101855092396990841924441814530070693689,18499538442743052019320236127078224,78660290539,544808721651495366256269852396979878625453169055057903,10393236287062796258518357941628703790309328883,299848877636953254110971893,1089024545984361904353352045897397798717438,4197726532469409791]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3364580707158218275446391144838949277887173383273027257168590318368910184738243772213178674482819793258788326355236272482489617467406684455735799605826802324514207491790228734998224016264929778691292937363533797207800717725511494331979366902537868145808823522970783627847962537460951390950778200502771421036741624997580597520963409847096434619134689156445935547166393834130314005189849326135840291604212507417369129791491824329895485328616598690770386762200595153154192135800793564956511416476161213118364915920711664440670639715111288484719851188868939617060245266811038748592746525997337842451180954827358755496692754606966232454908700059319088237572244632770055927040495390816867462659276039921878334878474955145033509863878952233506938424876602051592785097061067585411332535556140744466485849546038892643239730914729235049953924361221332285868841751986835009311954267431350996028745934930963299317552891180500190569731697400358342735827885243246793197053447050958687658419920880458808612610805155734427815389069482769641657794619986245669446411065957746042284118046050664584441636349190108363258420360255888071233294632946714211107304088809750881523676636974467580082191015679179634458647823892180951302967737063720151939566571028446727232560181427447126207444657716357455781973032776121385519850160330408078337694170908262657159887629203605478219169596792217526778896322875086799265130645680803725093109460943791426469178981645215205061301510552373140643910878601109257450512625693557495200851340629692520284490966230519960911864344299199163280657701571327537805006558738236686299035602893231434579749297737976078123131100237101190009807812380039783189332687740239097503325277768821856927529668033164408002786117098430096034865805202981560087318822661967588269675443887573382725755760596257439330856180829494743568972872414200680473898270583875051172109085965369287278729741486716789546016405293719121873190869463171365630111473357531545541816418456616822981121556918249399215928736646929716026482169360740844756610196510202999280446706541232839078531012407047313940663961017114968470482290660399884296286826962771802520465382303750364985588844670290219820939710882110224688845441188288355675830774526342226119380113284545559959937629424894386129137642281212552099764770668570567652290386821099986891913483828154040022479038581352683224791253196863512442762065973232729072870621860759712205859106805306473205120105340238035298671646561326327177035607708441094368831418074590970434647700850650039149454505871894245510990765419448692669835410478553907387183754630401752014358694057888768374749281547998194610497688233266115529293391899849562253989761466429301811065582765425378036523584302061195217550546379192513384729965959548511148228900231866469988115009558714793066705615776886660859760882144248861693)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1600843122769691009142176148514191517632515,1775077670172470359315650341518717323790681,1726897911454016799703092709903987841209973330500675452877460595958444275431328255]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 688390973611103767462385602398805547907456139964487465659806982694137915509513906244446815044072921267682429882878007150454780717759544602068877247217334317684119205068804351884187453762351672330373978208948243141917871472270757220023717856297339316191376364743534981367836254790177713372858246117471504784953746508325851444410681758687137746799478566687695295812470717069007477967559133293257311338074629034461116752988424063556253072084198233351329794017900905695619785158074688927954606948120936436024741439641899610809507609712252041455607640579646940078383382557606577593123091116290770281634967664868624552359803621041435697591044810251322989935733952230106202163661778102785781718162259534806183365599979395329400803971062670201862226219617767810519287341254076848043129510625987156777132708277421625431849260816960311769476605700489416030665900635735797169625684592684823546876375511321538730303277160678972806098743539949380076473405800523141424824183230033965789244304497421962815306139817945624403904270756426434134851978796674053454318402143253346109561924587350779935027032649945637582712966146524565163686590513701501163866005195928129613904458946643332820050091946592346329096043572508260590795295308403849494446571410792714801289850690874951341198001846895315792367890126169955581260608205555789204978368135575805593840896521625377852930017195891595591484209793925056517203476731809608763568210899632472550920163452026045907429618895052633173050043109408259256717544307255547003667682603975264718472543218449460237571110594258437964529614499232233270310148272380528433631144534294583532497469953596809851547157797796316609527864592857007083465354830172612188502715806428410651097430641487999952146982129548799264848544643012408538905771139115650894816691378838933199211967431899763989441674592257717253912289070822420624051157471551225057951512438736208159084092293747332374225269006484707551907039778265442101623380401027260849813310140571131060706720395749906719294136413012101084821083795533057424312030546984066611853514928626810490368556014496749395235246722792662193471028506462451081540012173782441925241514149029785457455813878097978714279906235907617777187801995443426697348076075007079647546192403119079574627709465353838747039008838378355163903464619409485569964976129772075769041133680400831927603768455495814327833204552918935768035430728421697808915900651486091825422483201325500904051010083006365861639230263967622162193638620342965152952171070472475972792571054871750691753153251698423648211132171507256427686335847895324647465776083661258361546313720522452210692987594529606713650699301785475189616474936473035599802402574976466769581443048022401980682354600332354756382412739431886868400765054296396249696765)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [123350309392164436164622752145255456188290962269651950329922651309033220543337969725164058,170161873994429165339270841783045409309,299850058390707948902664737,14541436274053201702067467942909499154259724834,1268705601447907073469238045295890733222565,275667114023160361093581478,275665933431539641534794407,2911769173643825057766522833576,132937566648481677333724082977752238767,2101779314090922691793496211893946139364021,2112593905682544798815550374456783056095998,257884998252263769386663932245595147010,26947491528907895904771162334633692832026257106422005495850966634658482962,5591193320873618754968835285889899252254305611543109389078,2258264999701097305330195516183,292586910049096981746993944,298631539147132740732275482,874091618994563008576423098794989907375845149031975712,4367991883970635846227713521282055278334482959890281563834103242443557,90988870312594234022795332873027928026936244718442,87788080009,85142640603360172232002829262218522243309685459961,164843176941324615278849690179581791227,2258244445895065527899312606205,3936560348154061409808300430613191926071114126146192902592133927029759]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 800375805020273974207267626655072475273992645185770110961085245825143486065174653094062501617868674981169167329353752976153923295987445572578261785948050755124048618513269128144986750043323437840826504849913173996417172997912187163639044003478279332162523524479241908094751895593788843989937959238546089702374119207488722703573281475118296308981683336848398842278646807471507642586291907757810889879505567130737351000586196829434155237070445098805454062558425955719431217742509857886343407546162751872445653197385086722465274676559858036859937615380387249057129709882391187754931258089462723898130486219827481832146934509628595100093974059305339440769367957308592955550141224663770539533714930697835656698987940151932237646554296548400996812011894722007086687872193523678589554537931673082429994036625692566889530423456473934646813176372473851556406345718630441228360489270276000513497579926520615147910438683816811973820198617265917769041475067511911989237038076000101373604417395802527971406098476955283938297300236753261941267947420170700269466991996353779573807082333935679136615183497086146066669781556669068808950485592683411059262476587951650305004680842776059684035018648450007577786898093536551359686512696385845173410114527766058000429148172056579620373506993428163959280211222577678800037169796947546175545407078457101699681509893138415573210666624563307187519666859987737849247813066770294298096282444411330534530530295077476732056803961227645913870918510591912867853846363236644154971921003915594506584228202696656661851267697718867330985802055899696841258635283774942480093053383373734926581250911475264331002284922589829602595502310240728781902896514371168435052444334180574389408258744332733626363974094624909533359436207473666834987728405124732989791370002962950681230264979469156049900995883817671662485492829733502277251629076198136985935356645160475471904573705291058685441902321341192666613211013857327548898149895964209334833086920490568847896541056093126201078433373602190727592089943751797860878516234906907269858178614729575815356907994900059413004638647863668979802828105969872797792649123458797210547185517861136442213897339471486638874806210140467865818184908454894306879605402035556941834521957250586660942365569036474066642918994438775754944915673941936468876918553059447306869689878715745136144992763103440376599227854857754584152993967173272526849074114373243275363690160393425279157019043815143105903500843799853413303238583556859221546148161131286252994105482768719067880757303153762892771897515924929229858108941527569164937238621837671915365224113563762206659411103647245043465455220836401122945268933466729890696487542534211683741436843973064908160796332633394514636727777274919226879097304753365282986221366895375120773121823488055044117422485697079312566718493008183928292861)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [299847992103104144410397710,18905186668670435811757063106219226,1132534162887086922190709181880068913450235,51427657682384000801087401464237305766382902643195175634488604,2258226307728559094914793753885,36307083919984823586079,107429782265651923389008034044117349966014769745189,299847992103104142262914423,1268724212100508375970707573157963080682950,11107039814469698231558256494003413056278253023,106700414076841933881643270161603629502993873260005,224373899155449082784799466471987602424191015235690571470032950771373008178687]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 789646758277604271517899015965528615798242750100188314224629780273552700653398447594432788588667411032528702435448995279258679765142524750724710470142255847757848971797254232919649240909089415885211382994405299959821135062571700934094208582967616188564538794909599078457242186156193173944295926852974556915452438380273362787391661878444891933989163850846127741166110838141521302226244769365865917944233001173425841475384574333428626382634429982314467063846307063454755193428783262855634851754918431332811990002161703030633277742519148413654396779310544401173105345680099947348144237585911855962473925422721908927049479311502390822133582011912700985071220856495697791393049107809133156604897813991561744599883128549506217199261574184716060030156205818545815699178451016391766014658015643361885555299985794111404849018452043681971084144670591270802419789156479967783253003787949048310263744496798034281462292917515615359990785583145003631409641706785876836840113808991232038249634743373885068881441557667599099048875052694253753242402948081146804034041453157183565828350148665563070313206693783324602757098564021402345182946343427866468779430336037672045230702794544100966899599593101897953674513685866386003023761628184137640641983792570931727645059623448382452326113309816446919858412149722397844280172847163960257082607434965775527368693681555867099405469936317038906102676174817097988323609532316852843000129872430315553751986828411380647698966047530584581688276265009973159573113217222418759848938028315589951521993522548876718229960352870670768588641225987442725402488872256264485500568013716380413648073517843871490223903402291584642703465064004260664348989464137044999791968399963998013627931084995844993354878123390900976707830927736501836882928603083165971826383504164034124040904028425566126931115471556801520869129685800062355730860990211249127536406299230073363750886860267531745833694009985006566425626948506595881998713789723079484921735910554406744294835664831536354914344384180296667487818543165287955359063832292947277152842203365815639138412859360027102725614977616981368837812865624886504809008154869941919299273102658296274236518907365397785380976678981734924057271964936979539470397190651521476489174038226790878106353770160964435904299103449801908077438005848152901704108163032305250329417435281357886333069865861387761723610506203522746968352178081403794341053543320038833069568943530063167990754452175713169057077987199505252256939957815437042374807474660963089492120448064886479560870703083448227678557257682363457634444678738730796562026451691482412543415861733451230696409645153805146623120652068947517452422861914813182184670037193322521768237865663227605710441067960073469765704318386957276713055823360038830872185041207732)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [18064594612101448178709203088964141668628647430,2446451224648341848697612750343,14541436274053201702067467942909499154259725832,9465434853173857422356344691111990341481748444761178000909,257884998252263769386663932245595147792,154871289239246468929296169981889236550,2258216636322002177876828769872,3235572111908458035071042420838466561902736284102240963519209668103788,11419310164863793605491274884684469730076151419,298631539147170127620427495,275662391080146370400767791,23853292336129724693519632208973616,1355839823373887960516000819660238587711295,8118282581143012328227091491597531218910400337,2205150709485040060877588267678224009613138,1606253743704188365182048958598311957450579,10973235361887706433697864405020821731167195062,15057514566899252734134847479070667206287623072511543010010447682590222876745064992752,10393138277100897666723683052001163317793542143]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 27918389720030450204006806751328536524190932706136108197516089924025374436230016667563787174207448499782603282760888261030676801341448247002412342613591305687828072977257482501892760448929877871296488719651410274523810353311046433187069179082401054991807564813955265591650007798032108503550922471514934718081630793228462108013046916566823508106725761665704743369425972348946848493369015399949762730262928426336546182959231332410061521872501188613458125649491275160695698976965491067348527560489326746183674985460986529738290342650935514494162407936537487563951048268245807660637107911808258422013999376161431152546622170674947533272104618738547919480677966236614744309850158958178087930488733585160419604149501286688435427403941757462339664858684457568204349499365276341250963562710350060653408472248656652199464566570354680553572250713749778386405068601670404009669760314168485299505577819307608753000257196649324789877688933129816894327267366055571253914884735631683552006270291181866708674585991148157382577335550235643657513813435473146530131108535929017735687536644503525186895299480485878031270626522120514910000898769134168281413840951805359776030826194120651102815252441370620879264246760524059055339351000335917344807254767696617175034205326341877441539081808330456905546258461272525386067607741634975633975298345978358262925004494189219085267754968671765034107354384781535117064395995465329667148310859242120902680531908803430693646024949094918390632279256897933147600108451435393238599702441799245943591819219589091556754595148084121634073653263154971951110626505151765099157531475559677194615387361676618041511790361002851679485719400738085417837183354180694611820834261096562067110282359358236389556525185558979246432658923130231035813636586129944840428197081017705738524721639327134284178702872829133286167459618762247309901570663837684523929747382042489676506473689221110868729948025432283700981898568947034773196917272410667538328485554782983860861173108719533600849201329358155981818695779395120562869706303931407292577561840369646903286470947719956702671134364179312630725331614272851053494903095173268793352637703169789918182535170099535153123318403918994550896417751275102073812757889190810643404049400476599616546732864733109994397315204032524508820633478389802522227824477395970206968154698828751614065153556292968057496422965148817080798835796640672992636981159955598157661198906589888915377092433453353725600968249313398520585711941501813008268784630646535861485148243177831316485300239916810444683046985776868650580226820805111391043739045110527404589367459153138337817111896516223383273936068358376110963377952166869034802829216104181466044237099429457166560969719356197826676937907697980165942058113502141960570139695479740055256041144428)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2446389566774615638922893643911,880078295210365871242674872370273712323833991662883056,544808721651495366256269802879378307210242172016349437,18905008371451756498608496398848372,275664604347089059722711414,736401359540912886960324850258498771911478600456688055,35125771635355364315616,1845485298292365154913514245024965810170169355865539289196056395766966694323638783]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2474048549583242572670084832916148724794536517946637443491240214106038138914275030345872661381693820566593414223477434477895158803024967225278445709552294724530329948189595701617530858478336083720086285691787308329721714169378829328447199782960249562753683346523187924618936720350471610235645328745118704529781520688360680517520999420097772252788930365492818796113268811653377428423967640091300290640979618679342017585903573826348021453007835688053982940053398196780306640669254260365961037595214212931582899122422602350048744683950352123597922247014088900444104459381789260307761814788144105869106361094482711847403198881703507926147365976962668419376048831358209484526626511903711859098172405643292442642824034792085421897608227597350966853577992523939112228643810876170111964429197762808702045569074579391681036411995248198123314766746999043153937052672233556548075449072150897351999375095855995483677500031701916771719894900301133049095648803708502123792910012980926334483623548471813461297111559010442389263906361466297106427357668270810338989028270817683342089971319158152642235475131229765679972952304317866115479698993450084971383641173345324519081450343179971551365939148059700281350036945758531239364387017000084351799257580271763433217109777746917733411650104207156853864512976343051569583180501771460722881760390483348802267362898576853831858844045143806177397964011241450418108619398379930622749429942208315527090388046125759359697019613795887694056190091160045277083028959846053492227936321365664149522590533594695204415585159988336402315978958297186168821222076912371015167053455412193637997786446360720014986227802144473229136378774995066276479036588510526778193086153353390056254614359154417423044414562475281310363062532590375946740012934532389710563520146787368950705543840565341738671582817482816915046061893131555525946283430550237444219691195592149279896949497936860522643846818252430496525281223727426167177504464342014151652701941895919012916864898770231817763950096537575626681221901687262730308348818335293782172379866355131508522883072798976986752560001803479893645473549547053372147258130360246534084544888992853940341599406591792317139330240333788878951823269455284044520801720902879187926898601690858592726810253087794095289119420826393034345949063123786546895241356978575352734568571345942133144862451094137179073194374544969304906764983857983519891907160022103294790407499939956954453219500118883830245714858566945554027858461790053340343739388704786373607799649947073962878960464534734216525098827203026573169195011510951159678301616421407840718114609756952421466657345635207289698094796307090271881341463912773524802044656557030350528229551614143063060428535489331393456485860436286570331402010537373529404030913)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1350404611154284180420484125818252733764330,1268724210640006524662444490920772753707794,206278624513579708412954568675658751492899304965757141198503613041411915010852,431035671302949,7160405896265618162458722891089867479603045893090537132838,257884998252263769386087368132755936041,2377133842644592566745471243083,2258254117744488417888202707792,6032620891275560084262973049850199619284172826835224318918,1778777293874116909423332727294962094359761487640139288990018067613429046500873215]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 3160325126034731834492799754943031227398327398544790749021667336946336651437840377331669154177069182350929048922644565509198086029462228480911894872024646576552562272787888034028661719344497191686155930424845672136804592613963357082800709948813497864688382195630287421493312725589841340210755140483226067693438965215914491249495375043683389545202956206826166877001044998380369202257340518075724449218789942625208745233227726447329437583267779224539993845651308900548309660991852115766988900931572524860599225829655815338889023473857420248646268595286405601155442149992575121018406225513556097942571374518171820498327461629747607581886223969058645450121204629027647480343341845749175313072213481326373754781450933092921868000583602815977922017052214826637099452299796711290156010511989909320460002141551296426989825278174308254316810699658480889880224497011287804526539176702380138895528105042895494234791011543845609561076726584776978714331007123602642112234876647034610261591737605868437997938504917923003018702439553907826926528268614447333886369825330724505406178618848815179886258329808862455530346506636238866033706001442265839426220885269110720629294203965406262016825391174277186107272679823355801588483477281642439231768735362598450480156263319050711295681688066349216745102591011013382656607627547459320391887682962120208863940897521737711905627120804042754895125116235209599499545201040167197084408353905968092885583843181920568875312094492975101756301304128917390978816853915434113072884836735282506054893420540894611441764533598044593618497972779793106260820275612403244936000481382405491195751769729512767683515724482626177494556452693452721454920563581091769537081683145001490042161776969011927828577285110686577153779265038145872671532744263096650194006338479942721075696637890702216081481298719511077795436325256714795166431835765698507773653766879721227765878900545877712818020072148459110983582066681316023153381229579603223451526715652115949644346881473051898942666464954954466708206428724718894188861958425540367630535541567529206251941996830252774228789274311081513764317210648184290930709962907439126999821976350918739909686386714300631837008828058885478881648522042825352075534995409499742348011352263613236828989769420823279246244946068768963977717043617823757124363653338389564449532170872584698571478838882140709583270899251541764354164906246238093456888122904147589375194361194866127275280927389802627293927596146078567514998752373443360878934510297410403748793431143386751148807089745380029358034166891126007267839589398532557468487732368002316342505692357112988651297342516953788653007606166777845750298554532864797855598339157265471473761315534103667843625200714476640373106243613375947740474341213448)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2446462108965737588215557739740,406487839513491554261501073356674705193637218667883729213179778343,281713366740963374803441042,154873560869122077916383656472079783397,27168414833266434223723741512615067370571276340717600537368073036689102331,1344956769564393816985924347662743726740991]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 825711237160729501844476497516482070078666297573032954523948948912734365135401796095971895540719883390003737547079298491359777775577828096062525537798582388266509698204097699753378898938303937307329259417537431773835232284267437376585032813440352546246241493410774652498510132423322582749733358465764306104113985153932373638568512979646397129884346958631809019312327304741919302310908070977337799980557734810655337459553702197197382405500861847867048820016414647730710862353720351373002238129847791267551404142738732904309564862851929751194836112467629087135916674735614056530253656898125942753079062866860583077336564131998696159656347884131695099253798136219551832625011438619856717908041514524659690854688083633050373016521250840929647838880045835022776368239119792027280571888597342327761875992678532712986317114039072807725422127466793712407771227396073107833451785950747714330329727208643422305937845609531460310737873870990178490921913584864563461291107350598111933763728624197218976341703113484971784534192887981878669373874533689580762201466681371480175230129523766616042810668801057404502577859750228003931791637170011349851738689028061414724796972639871806532254034232889264268383391399044550204397658366376243175950557861920621718126577070915543568722284693339614663404313209645866788467663760505166087815474163568898500566648715960647352989477336728073565720155020293662194604617020277389116100618098079857754873513906395780493483390245179512802805155017369910010494476071949384486782679209246622973047924736485504074099750295817154082255490195323179108688287526253302647072157805708210384602601677400045369494880115732141545671466653597897048377642638462488315467130303079965489142802568114937665546166910421357929377527096025378365075994315814271449859778756278369067840296276547751145363166906524668586225836239646995579376305228858345890797251385614119631389304512852262128671615307575395063421088889547860594350489165373946027827480803043820505057495725342423899579484084695810923276378367254461386499269014775335041473056391367930644027151470620873669167887628713359477373300533688211257435345192274959555273914561099551379532928833634131004131704080611859159393292586197053530132094031415535963053455922833820327964299216470617236526632035728556588794258257980715174288758716654108158678977404755331537926087763979679300038242015243998129396100368371348093797738726961927937481071770271684002296601715468473029337763861397975957480580850920919525906683957194000978758616703484679366325874479549978312070110186187202607323981144728026168301796292549547829164098678920423540822121793461211686246822867323352534698173580471177452203318618567020168016922101119892580608515823635683823350449195409838022326614289602928990381841497333748)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [18905008371451756498612894445360665,2307798319817230951899246810661,256318692468524982716225063,355441753293967835296650884,59060686952400166752423528333521854350216536781394981031204510,36455143913846968932168,1268724212100508395314258773061900790421459,1344928187997754991304077774434567372068826,6106159713090298853069900937224887449479134492058538498043,1029729488033644450005592317179628882973990344423397375]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1938901122865905178440378108982887317568505651024302646096922102788994307499504492383010021061220661259455484537965956600518474825380777353921642526008602575158030596227549003651789192921178606983286040504856020969998091665463514086815602807587269412840038715710905561620808316137295882598809167825225426100688910458868395434579054789125323325474468741869545525285003979499682583093947926607310282301235178286387734259971825617872521082179449978523708621045041867598673591432883535890730455492675569653951462746793366488597957531527529901404366975708417867441475277296781772343501081351104721631069384099428163363872388208113631042334065499676418843189125732545724533129865352337849542721628424280706868383630252065217277564113542999220755496895420723158210208795538375841761427271110165988090316873661756068472305848642260081409045369478361182751544234729499618901715307622772141934033736540729341613990545596636368557484763474352290160216011753331099933661888930039550698286547210075033871111877183938916044542372642655289874509331432513472636490045141834495861137946779526967077935554123627146194531776844162323877064796133526698398311818947092915700016839332939749680647544111862497463889725660194919859253457994733373420275804449225690589647857386358753474138514464944319344151540488025088593657846936610837528301557916382883124374584240052150874596824355185098947849349708060220632912229924531644519557807062641416264517839425586398525705852398863303772403672037415720265405060958609689589921495729823832722111785860656517801795700440955815442892661026350457555259723542930990082281329484500179912108661068063841722459463157457467461574627720845500829901890027545318482981352870354798189776488238996158239937488490900359092753134163975770065595090099317906938236608609698502466912848635086859582434388626836647490361838696594524946201942736909584703969887099507073597539379434014416382607809181543712424522581063550896719863931454324858088084847597930779379219279383641135077000407264494902109997187014634371131993371826215375763946391800812572346416384771600525443551955987757628392486077456901177534043477620901541794333899526666356118943581517916538715299389553288190361389119094853254234592246795713704458307783896360347972722835971845400783060750540597113949920787546962286320456899444557228875028774548680186278053040646600920413126894183509722279077868037321066814834291228958097015263125060239792532211665029607069194118659967874880525594532323566356394818869308102500803055682782389829419464566396073635341880572913284899504685318515100955141797360366327851910880987176305697867997130182456477010547383402114669187270540523213879143344850488159511876762070529999416863771158058482823589015390644627712260715659146825268121496083806499258756)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [257884998252263769386663864069431449673,15344154189571833750491386646361545565360904317,10393388745527527202071634902117786982287956229,10393388745527364804145521288791804615575755141,544808721651495366257243635873985515837308955221252513,10393388756827263240458053528707279618753190343,298631981905056693668731337,697471702858860907404672625225191453950799987606051285,408133544937939577130419423005983653634045779314388128925064124903,19554550619967972547907962041293297,119869046470469339087982229368643955012617815086191582840193965381713628970624295607949823]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 587503316384414190076306943403554561276293462080193602922727820389187943280507606402197302969294142905567032544212973103576909033177708006703185706833003430243721143128235086323583277379468393186751010870256435088441880973046562208983445184584065715792443725087654360472959269065698501850532667794634848299757505816330659753609106491523539288394981443415231805225946516903900986044133314293011635963721425864816898843970621268032939666003022363795985971881821292803247275479233881778826047878232610725221099473456568379524659859390089868838201085139180012555624305310900084168341693084888184230820353151137311329445474376338204879759772682225084162563843422508298769716428555009373754966684959439939175155122926417434117843328246049708465997843556786302848704778774654018954890333133912379840873434192326546403242625858224002607110303370833069436762797352592552657190887953863452836434503121031280246379596913862352357895870197297885769696155006847476483354008138087901517706645179551258627559698749221671180524942937369404997498010804816565952803842341191461648282141435783391244697938183773005265972923898968817051893500321505619643159995565346360486600147729813463996731995572314552187708974765624878288426853178635698562741296015627145644599148301430727214237398529591268643302295758742076452038636816345455175578846044458889129886485877953320209813908603001027094994829674881165271393701492606081572275381081355476850475668129412057153022109049746059499680224099134243009759818676539699643184055638429149216192380241183944895704550747395844213504255819294602407265352873962376713298483436004350689983293714195954944305632578742446011071762762047780015261220793921757938661321160762549039634455761569339316827560958087997652274634627402544125479253065278016350033263475685345364309435156260619840233161139365543131317204890989924565885131598624946809068852327055881451384587566197151442622001713443334753287682518451629369478061456955509072387186466107646182169267942840769668112069051624324990452526751734968590405852810636697533365184460092837497626347488020011235117698491918607802940039637869187784002771865831137108460301293462781368650173304985383407687698638436826315686279390124600157480237643264532221835844016812495609417788800005277999096703058900230421511920503059747661603741327099918780641105408281364430336772896659070287306096596932417433571288515756675754552869599995627511653454481403639588716697473544122865270703329658887915943159164076317614272625534242132616122110225708763828624676718176006534353621170019825902189735813339893665072191654994200086359428651873209577772885786936016019458089244688857693704597906859334242882939048611034438665001301348591535921092010606287613552242687872468784099100820377598)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1268724212100508396523184592676529965128418,85142640603361502839202467226405879550113856314209,35273904087050425129828,90989450159210595825293239316605033562437889579984,129357971318349705363330450423425101682919334304731,85142640603360170933879082517911849114870405946335,210803188940121387200390980212334712574619955830943134488569842382360518319103]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 163818221003387126246207206302054231127519412880498383768769946655207624697355463997624674603264430453160592015978134737847669143962482184164729252063191565471827851956352612142718678491646016699210773263260855273944775413195414349954261520174265493300962234944610785570056007583488713481145578102020280873446652460153900945165491189279867767997663213976873791199201775905241975058228490820688745015548357432138118900340598609894150204087541264387436446522545791121759662212969382350099748141180490470735947445211150052535957618024631028101663086472839739325674696947778258602378582207376342775979160110469446768212924567855229949449401647160954529662721302588774481259313916473011351098705823401081124006665129890630303305277376242915770997649760110961215714666778403672469353304436008211955754780877962829975786198251335856950638676412482616985008743652192189608092650289825710105196524331906642763638297353208695603511050511351848593803259401493746117950592607303056358039042693609789415166872320197636536766533392130456133993120080852113275541449092575070684264956780099351965457643046187629175809207974355890623622288167639192049362603221079103257050435187209574191887118595471019288903874903441142829533781752759693287720783810957871467288820093862839258044786907086693246934669919816199757100439633179685696065244006721862081064729067598753887536564670948362366796541375378038356346465352269599086574670491641923233200367556562589024862474640588117409114026395609394074733696162971113395148347040111143493579417795254855408186756550228386348310049007503632158285291852452987796174385597964366994959418210835136663121384795486856955533565456687024119499784004529389979337958294864766877094824576488540684194513160282128826821955534412707342581625225341815846617331507924006114122061936970367709601254183012188645268682929502556378233427838240260326271069061310996050528906182048942720423684773802719194020634471837351293040578353417972278384009516277819546307004586222025727096856696912436331225500238301706305433146160697524858821550341571582337133630269612496484667831442788992282959707895385113777214594453782585419833508600568252644075875218755359668163113810185238379936595876270403875083606780647022601589194848700039270442757644954532159415506774229431337884048343617999320915782094145350140834689847029899343515704641887595460307941171082669248409625288332987810652761618423999402220046567334882485627595647444878310456968932326954806390348993681141647465686372207568740309421605197757803659276075291207620433846166372646398206980349075750244128304961507370994255374107753322728928471806562556845926236284310172975863688013180642403637044027410035442235803032673983686848464714388047672358897703031725256668843985746092368085492)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [18905186674712703726720715552480465,18905008371451756498714049515117972,298634047345719865560456598,154873560869122077916383621287707696636,298639065761038972306578941,1437473689711402892148773445439589123120639]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1777977510428542736476088934180904517451701380837573499571166116196340718920599128605629917073805172667588423855570094417415456644001034082623491585546595222543894006744806473746625268017555064086701272249507895795385804331999378427882308645092200705588815194683281139808386531595912207475179169955150027131354791295043459398341440559152343059831359017083583479926055954076819433546465756979690119932167105297859289504282187019541929718769342504641100561986135804355372672021606622988119594861567502769633028893458994461792979329489576699417262404975085203749000685546557004963952845778110741089232285190457650536864518889141437517624365714666041978722136515760491609178969043399101354284785681202034358688570605388291431191274801762748942407201775477393719947595321839898483530724667097798326000031508802313851736993843256524615934952937346445562560976236590743260480284605545221136654644195711175099301197646405438291403863884022926365318056039884465056639982599684267078079928028694810581526991621778687385087881665988526221005819204959508422708000213479293923104799900795942135765172764452588828179276662946512626276899250697312793938591597274000694293311702234641815340951773718289000287133395792115116849628059967829668988020732204634704411820729491978054932419753136597285686008401411094374262146850290612376959441012971765602442370304243426828091893762829281796984920413523486757730522300890535110219764293046815252025963470745074980731757495419489577504571804904112561048149615507868608534502652319421682357883663367016960671773874700553955335087604755183017874663678626606399117578288804766045662934406499743457721472839031733327151780517124616122382788564185949364397921131573183532022673929477269624123897147325235249607883882880612611672834461614307224523501977611499990689006856856366179664427050299916173471176349034431679022524892487701165246686449053151785485593140663468771439828486592293465351338031025189945781498423737372035905955845882751270376970769237043331972937361701800565552153898342737460674564051076839049663612934181202701324561328490386276969669042686488621986054034904772161796874923489206486947248762449461677301672497475418271172404239446923896787081650683439426199931939789021404776600026630414192560616079099146853021316987400835831452589851456970238806257534509540636013932937734701580129672621935004511132262927921262517444457557067526987976866726524798611027693032737409626964542974366375779031161045565669086063475245854698969644851718728974694076725751778219134221569312413602121561044257445978687078599985636233331882212587640354584247890532982513202837417900848561049289284613910576144341368290216649449390232317462976644436286636894494747049033678772044347519150771795540113300236983345113092397731325)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2307740279718231994450722709098,309522645467199111530765931,18499360179378723090133949419642484,17218135440667372909555976945483306355996712574,17976502334882053206768992130590042262776012416,2446389566479467733744077758081,2456371678336679594406358769282,20041417615987626012520638660730518,1241472378270434102300036121512643985432217,1059665426160448773738092632557074574085586300360580802,66504970904723556992965079262957507388723989536548,36454045303848259215143,235293071152584548433954134452302077792,239940420309167405102462468755646799717,8827856821313835511173196425132101623011335968684820160367,278079799997522262062489459,275667113969011607881375604,27278923654652673847772073443380936581999205039050637937807124523569733499,275667114005145962584104828,25180496130114763023910529566544877727044996915021226585584194236430114815]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1467368751342353622056690836113462119758785413499876477851064780439816080373910326387948144492779140015893966836880489520328489062578656907843689514452884105131840463598864431793889826876390285897322728139408969593595454771043630310088664038732899843300532875481004842415481531815333658429877510313214231472523585434142549081401751939982596852630962781968865497267961611149189395095452651605904363699850091524007485113270419075106788595680421181068689398676595018853770132340223328107796679073116545441068849050769456933301775444728974627995893600572699051961440602739180933292937876081762175434592456065342694745403057079751838697044493995511167878515272966877589242529881117646930997665651178786033189090862099167009252708026506105687018608937287508403042628955387186812882625063871488681160630681201205528968125525613934717484254513350907275460063335860952371808800944381351751209546163102977628576559189533808614295681307378981115149148208026833602846915731212556324193051179838806199221932765106684535353555708886810363536710386988728232916768084714995511271972181518818340857965226203428943971996721332973180356711307594757367561651542971300542796903985312609980526831909268701273921615715980270679849681725239871804526878091996514757125426273175370749799033823609290275512876339731733776684781612290818223269847719427961626460683941483061376510610497961814072183438371643994861110971471636165104620338495096708539746326496242240961700018378683528517021477688965027526049433675268487032949135195300913074424258705178520270758429232196788481810124641086493715017830470514656143484076609819745570283361776565850826129585014912792362591093460253428456147530441845380156109593395700130707954736895855548753198789329774170108919410649672069368423259740820914562026174316121900876954373270628731136039989919325937470803638889663482552197264825291577712433587617110581994755396012618046453692327849955991088920914060995138486037921184179516413783602179160599815815894275152242472009749151358759235926050571396202434955036580490702870366026639016658665138472010838292808672190280957593353549982479017540257608638796710877581849408966557660736888854433336026949224288626829313808602365555033769818579342891512615393076441910676597321489487191903821721760777197470676308867539344519733349175384381184309294415917204113317412694988585251007478393066878826635123754119364234458470702001035581021464652612294885412499860914719957613516510619697425312848953485416169366130006322843322780790124319951089894004552881430941531236266226582514827725699643951806923603050982549310437833544520594208500173921112526274210117727169487162815923535026905326212401872118661956066220615534645955462189746210103376965389369064429924759065573342471634626950598940445800489888407729499235049904950880461539018092591026399961750664)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1241472378270424179436170638498333335249053,4287884272430538910,35716752072029514686713,201914963991998286870929666,65087047930314783603602933214463188055459294024216528909000988,215354976308825467247112036169812336925,1965591923172699382599372544063853253943582,30344891577600328690414754941690154,3329946735187093975553728457218056937675415660741424980012952168259883,36454675851785141477677,288964117429286178174230830,1241472378270424179436170638498330919002604,3073761412024015685496731628579401464367725304355104676778489453797870,253197824750304111939466242845142270233400052709116719415941400731124148686319038131841299928839498098409464487547901678750851583]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 32270867907867580388494424581947592096116073237432304029249341106346416406896384996303157619221616771667300398948534225025622213307446245083480839536863026216315840242609289301926004300750442139005011720066072268363881287185645473889104238041353449441638272107390362662172122822862867099876207870055548879420493268323582163034653466078828949547991076670263556393173109060008248890716108165529442603764367223110550763959032814463919972416470548891124127217066812615938090797929622480697390164911422709690196624407027602998818039080188967009635312576572978636254701287391347288954029208254231689652977418951467251338758911906676790950604982250419824328041994206091042130638249581036680568722404270867825218645244318889760120926880973868608580082548996537311127993187042042788844922374958840327509127414961497209301115544351269393602874921131896287427928123070093707527100923326778050594382066168800440595015905522636826037864749692798428574411956303125587518116960787209573526394169998748661608186114743951127110006308564674193885503164165321996358533895506488342439191030221365757583015703214835978961761461688070015203240054440600374779495165352344015257891973822220165776253310197742987547820691977351303471855648804412415676444342927669082860227984141877827302195505328656858969324980458910398016989174184508589984404440065830201891463689598203994612202127143901161715643044253209250836410106904226571000919567859864755240028741682822353570457818263837611949541218017506269516005304400003694656690237842441574741712727963100106513430404243192112902040111713756237782114811323830125188672348983467783574536122261052546302500475326181219782792639301237919535826373204628341974163352519182021333127484054913344438492270799521404143807543673394448399808397920880187219784939636179382650451574035932389447042808037963185775469297797878893019562048337563490567564964003643321292386327817254675558605782353177099010078454294986169152142323037149540628629944197055045464749900662634415838606586475799924516252950720085113276191074526946946783544719570847299643204628348858308334227844052153004912504916863122777522375506456809680295736027330065988906275508134897499628971712653145809414513147590721662698275729837294180231727875143711493124538703543849366104045665653959854249917877521473556688425159698652326867829693176554442721015822823353747036905967817654497608213688254023343707532195941704166733072470526951877323928825624722596133670795838461804848329610568746375832988458589599496032344026131938279140693593804925417804205585974618453751110882440111909159830581387905649333711254964622890805281114200346873243094463829641736470502243962978808332719134060592934849586374873633628226999580812774920222433869321425626129159456948437593661534529038567752988)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [223468942578885081663511563039455463076750473943913468351122784737088883712691,18499380026314641789566583438861108,49619533536718632194717227171531555430055685776444705030562709,8207665234350912750186688109696737797111768011,5244145734084005532895837776985339902674439936732084265836994372002815]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 91456709630527076705163081964192225629963982991409825547756919606906481415816191114198007822760841136953211240332670453477874429771638511850739079619707067434880106707225902507544343855658863501300540936282405767210806418559585506846819392943642340914827275350851526776334643336690195172544911533021703228378091980439036067739271834870052545017732602930069843694593802568941510696524750709186292298340957823833194320580883585139223689553859651556400448782766485825368883741092971715053012521686327414413163379090494935922512540712544990413960496656738124051490085052863574735725527984129757230870339914764531977049915687466796985777485492060315831222486601490603874595452317022565346197183904559889937413496371739262264883286682898044063551085159641803570571426391733444394073292426179599764111438017000050554141075126719999368092355263054364349221592184173431733716765887679378433276172874480391603549748118435757862270948760937613076929158853988895240952647539819170105763007256665726768876292169408267305464577988479151619700743493715001900445862885004103939887047090400954643999946922567205462627767078668345824808153191557240369247814090686336709892866416469481905916092096127044736264818281689034070370788807114285679039030689841120790772574664809860760224487707072565020822656743952235233824162349452907593452085969971552057589836033691130752517092515199306393718885529531923951363913928937874074590894246136300525766550397331330064411950722018239045951803706201089782580660177109910849842444134385155979718035036480917034154077662883288643947737844979497863885212488239536600042835711503003663374256059897780125676878833749391440294802325772591273554490711470184167220444196721509771472018794257077934752009222260676942148552333987034477798869530961534091426850437758918886288181189955040587761457956342641264040146383504825028780360959289550707959188907155772412173775888076182235352638522364260128861233931183954494000614389363152455273151275763692462523994316183930678281353563877101022496200928516357973787228985801661199081598146829204836245906447465167491615844020896732596176872127117417501670089188663195520183567043083498604122793421228595712182065745534889187932326305704798804152642385063866842491830848509322957643081805804013384046363991330994669239496176530068331357145583509954455612213036965006830833415888337711337429507552820570461164105695111806630633641990535099308405481745881153058012676659296745787456302293245866434088614220675981832034409236449522674355779556409688403485823890147940893072496162264484558717457740960765880490809113567573213257470439744989284173488917823549044546711202288000706575851611684926085734053138339914838104490460769080416525927792655083541971428610732254629727131639706048113900284637902400253215614747295821)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [489630453722307956897539156,239945694230846410895832466784998712406,1822467784318362926690266015101,5591088547646643672788589114016447143867930595568432735642,256323415105223830003672475,2089866464451782619200746677696,325846463844006120405462228370888245291644518983702183053703210489,480535544617465753715533576273618327344524973675864502681148614143]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1425691947436036224145754760328100697733626828105549289798289499070030477980447995152832740964842946371362669486340373824993543386382856129279426314051647595772730134476202065903195660210360726148207235699745981146427981894354231211896673282947337529578807653587383300896962546346615657610791227340381358925952069240729608477638549630941334117484719855559815498328601075984336840610613159181763221499878404935153151567917557796952886678861652537205253493670530428094363676829429759582725477602049366328532511517513726487227835397059692197933869382137290952177101688525772320036218831484676659306175366876933070224005987673387970720724117924630182281600596074038233967741682455735910635071690243834266280168768952905510629423468674329917664634180895725555221789424347302031317296716833281416705577638934199427130072482646970140831328340164017278138634583405144137544672128491089379303071868094532241416138501763098726004399368845733610179257966833730825477220022660194422941013399039923357027455355957462561198823499384080484861315594235814204807779817056201439911458590712695121983639853193771866684284781220530304525089977171208213923748409310214419094589640188565126556110151044938166668631730592059357619717683710496203761825823035398432240437735899874813427521958350123592195095373274101605000281054095221657790231326378123271818571569988209159061426733372909363784548417080186650000788653902042623284195732590641605293724598117079852761424201388237752301949310582345590948386106732698605107799273591417865761435268298236966433895479909838267980982013767093005280808089063310491255605279394441974801579734877472120696196547918626400943280691089537283146065208187263640821170577113404643613670569856141062745508129539822775040608689804873260777227923674188748936155416645440067181834137274433557826900690141254861398737407794886166806527545810673016229910882251101552252786194551451237412951856993086617908063325021431804341857807250682813699263505270630390883861045533884147864969753432792128575187948603670400629848748235427155929370998085365267696451292792058254129655340099734313230685824341048014257899936970090367211452957209718402970396021180400086322163647977992712014266321049099420238374446996950575279505327448265375090601075667602703973733406097977850533240165230681912695778236932710557242516410347143342279510942349383585669952215043870490310777870300830187753942811821947656640476251032272394669138335254522280432386848575617719928972496756422121145467982936700563763488332437698118918368537836697114062804702674836796649241910685067111977787716991620529809234537966322717695844670538983252984698654866083064500080990267804488647284179780813072991434556889014782187283190369924730909661824946334827409605134641100560641980930874592955576852552525)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1339483004539466488953303257101963526432367,235287716933247457323310316045603006101,2890378636454256686880792112005230590984265794597997560133869197050375948003206922,649587429480790344859601760143406579395754172262934523,18580638410493334150810983159326717,144237384291921427343763003353422391295]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 81362336047271889819999067505585469525347393062333823145604090017547371225045153281419949105064053771731015761741060340785286855075473556681447983148550419366197033077904811006225161610131499456888388846177315025335313968078639641844343120498537452670235068277233461085239290300826867146980117373949731903199875305213800508455140616575009954627826317755195660510445611127525313557859107233217945857019366736504775104110246826226101728962239038269467501118945956442732117639896452086238368015530159328986748999160237148411213829696753264121813227865097654434121876240564151454610714016150596456974228945686217138740612554270419887747094654626831031032597627904730656648952199130106986970342494270241315261957492095085853743596751375342792708925699640781369846358293379986164026443327364789226364566519341320731945800714870841596806542545152008881447886396595535936233308770084890666855477775327825719587082734582601333657345802893472429052568518024964700380496595889489787021454339030365770311481504540825439981231764227820891963156316958140956959364729525040718944304343331330269775973818606454423473067038843994962375710966976282199282268943663480554297245432467434920417378705365432319386083745197593002480884264336935606462349232380895947158305481696240272359836359862195954660831938476000376275770565069587683966911609373272791656101156658035009368911032909119840421101040696086967391527020662579679354026502191819810657206626989932616963484267896940009194706389525239405899561168994909608540273259670526503266401827684673796055064698521772429741686312654623969809118655928213163713998425276113260868097624277539236926242139328434778757024271147932437519977174118741672788045279482243304349078939613409866261674132910699891123396934594815138857865327494464566298096649527372446604330772389617573068166048872911504307566629790196709469989255655053464751642955806782814373167725462298096274501155255620781192925140524551069054125899056039185585358190421507043563618353289017155943318651821751184130386055855903008259521921211353084303804845837566170943692596121487815775621618515647411071729786862768904549878687652023542807318502101238158976181741486853663465702973014436265473151971652230876342383434004209423120539528301332609905040909062498537707369625940316347539297692512825784859499039936270692138693343683574232574219424929488504009949999067955181475285081150401929764292322308779182221604947977151709526559761640130953153949780669722486848960635791928477930257032008301713731010343618571203949630545185844550836498012468860143802962146710891257616631535025997873621757652088330458285037772790640153461964613913184492421960341701486282355558039974624733004479616284909219899867479020703271136835635723438472262819701545285384648464885732713102231054200606420)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3347527696463977645776765052932,163509810551534742410493562790601058588,9612554401343432739262875329832857693463822460971536050481,36454099353640853694779,2446393195765972232917345364420,11017809599121790897997745381239110122932300287]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1186157999725947275476573103163480857828491376543731527138608493535547466623399640848729355713265441156622739889240112301057091331415894699414066821375781600534155805936299028228034932671182529485372138026936850301977639043896551470375017384940872151139972864750940279280189115783100304510617265393326168348141830366449829546620538614941987635663408914736786013678831807567532351915005639671782183920503897060891250398951102634732923972004608124479418159999526257015107991076545368961601287111793693421276451899402462078426805083446274987167804074630845807315690005780479972521772563862211421221049055899637927611163856042862209493976267442362984713954290957934395922897055194766723471345858309295203038689998637891820667488897749379134995232283740717158157199821243999575935617860519046701142326841983695927580801627081767148463283880646447729315455212979353233650139872174400453966643958881688224872972894200666965085481856179477506372457429224829192370767921548114596713182297019328817030822677175866690871387842013629122918088371854859758637685974411213318485928000241930724260154614943035355811674467532671503617265981212416878606221628284045323247413011449734886326019401003925142649965828196729501929484568587264112586724613484538321811962015017923218450628339449608663260102139702498925613572733337020450111816621850846285729099573394895734793921783456849301880986716903475718875378376273621543782812546263465318891504109583754348981007664089866623937141846837384454858177547958820523296057939158995344590661702040711963107189890806064641122214531663584350918826118569807496127223194708428481903273519793076977706195832891842374331170882294836918945714736829261174253493777038268818601221240393033469762222527392107099183427205603610426827412030553681563764308691560370350372982382588574553163988270482865161811381432483912749092490203196929358245897498851020765047197522900608473222637692851249578141456037461245162573285447123410490766332743422927674054606599173391169304990777326368907910444056948664308288933292655852299674999638370824546255102001617863363577753020271688886774869355660377021567019428427655120565351522354738992806164841048969804401439227778738950215727456471076630637566783549514608450953581727373245697138242236436461323080020509060512133138570888866711007806691564497580615424581098469394088069820423889770952453938445330723802355354086342428042954773665871644759019730202237370858464904759251313444661695811069979143750197526494382855131913533097889165075270925650860219110840000003977992976792240128392472225872074926265634987820616505703568551710304727405505288366240150020906366396054250092510342164108293878648414192768481831132324598911980830074628909582793979062899187599347865329662521670089102063441635608627618760545751314996733)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [1241471047663066079100554550819538977974784,2317672822222134127080195320321,36454099353644615527228,72717824821464655297660627227202489124245100260221,36454567765394089241475,1241471046364942332349311379440254406847467,1006410169768100295492359708355155249472224454281842235796200093966765482384005819585991601140,123351159309804786798595473259733012299329548019090261843549132648114377129785061678803967]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 204454760092786087570058122450526157521226395348527468899538524430214133478627984048970194095509855539467912074909985228860364826551219399894041541642888415741089770219124727407232441412610275870301252998943758356797813444502537768448842679238575059769371459084833316162980740385078547833965277505498065793854810356278317443702691333266966559511782525745923720196381046909759681240119696519959708716365199608685187518090503246691043462134072595585824779981344199916917124698272786114634904604930670229357181599652409141742220586232956152870530058555644328332177023462789044210404081142555151014101209966545863906687594335051758800981287761849399790416671708243803350777694621764241687815351880133284012673593155871491414057828127032686427869483577862139290729212067670323441744346203406510348611428443501069179450227673127560462272125381029102550514478650144898809253094249629207784581141900455444672946672370379366267111773392377257105937054891170176841386291016563026618765584551540230710667695174293607461819219544794941428100230907433983284681221339015530300531553837118977232856521475754078391612752608813028387552385138858104086091079340393078295416134316883059689021372691510530083429830387936238913117562292285994695175863730754080507390169558222825254833386921631591442420943467186467202289403684213690126977706715370926778257424640793017306168054949445960844718781130104295882468925697063258069454192485106749613048676987498050884557279328870025508821486213255363346427866055830556124929533962425020005064944690169576630231923553747328784568614542459194544918205437040414400013690941687392119241553739224058781349989471397524996653091000713444029408380648890294762024796766042708858899842698988269831222324539098332280576806074944818216724043751740290428077505718109999781593564390031301364497849743728999731146330517855175039214470256936722060751916519102442240168918581948938525639226338044532741497645655321819816383553348282114473263805874182538444369620773532800836958257016782451614161585451486131520076116630202785667077200716078566305570167739699265617981885107694424715167902989605643003783579826721899691845179140617166211665489461279091545959933299685330528204369693455346675552949101022133697175253734189251157623188379699394005493786185871551861649056312553360064082295776923087231134604103003187979574361710651937400891232178205661627492402087443355267884991040055395503361043925248008872920766749855086373519065358958217997044084669461296178957447391510624201262970882326255555696573621026987269876591727514701316472351385843799588588786923132496867443497547211500735185433196207419270633702068604448342481765791967204551421634559396323991275518716604359731473273223355582386628109832917351868544877796663387432797036152375112809798855125096989354454525041)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [240605312586149290105695335,151546758589470499554359299248077958426,2446462111622176821218375331141,991011925873167451459775781092884755279201,991001291643434101543785920620103127821705,991001291643434101543785362129767794699757,118392650275511238615957275399660454187371233570289,100078002660478418315184718575811084749006281654836141014283746063827557861396699125562779154673724927]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 30684452702788935342549656445938758748033084116474397987173312896702786329770734544348419864347419022017824394931817516248097928377370623757235001710559449087209622447632093830820754321524851846910017169226906024509020516622687200973500024283848035939425256909443202178844626298359377470616948566012525123839555074182538146246765301884715399812673514259536083138102235091292922849812217132944274165046952882933808942373305959551753053761139625289881885881710075883785234287487962904742541790300498558572740816392071347632023013477967495974516073477226555247169066334647559337921300343022252281860267562823338591666131428676126216626502545879119839012745132044439625392625325538044907005512580542543125853375629405366687991404152344431010329376521550548202897268662662858413031853335420935445168589405692434297907570344078867298578101953677628501406178139973767251067701048659278675793710740400559754202471851707583526968790562232181231187148602805009712096704887409973956259923612825385551320565109312138552339247669318852365256343998090491653550910643447621888403992616319696471493629529698828119060060753854222517151994703785886285092137808042429325054358559674434543399990776665210219100981587757667424383919909938940732249860258237860049342792670872047577147647364618145194683712691724660154426501358413477251530146040482514176033450630902175464441685778840233606967781492382034221009791929276478829010588105224927026490337644431978028357161898997185660746723871740494019999997266018269228294485458433330643033200183176025677667930202760112849009296197555282796713310660315655540632922276075303469813653687890240936711247001368700334252885569895644848263086208022643575879215794248523274402396030337367991848334663489504462547385944070961186955834956473026636047205238213783670761129460932464242216824416393074457185040614439044468794962293184589378069875817549875527646357499860525018227787718549365996913220873689278720915327756675693027566710661564941992014410646932236703501538487985559008652810735336983878336933690994235529593718155920294440274136525464566839825626746072891634465138496219084793274535316838132588154008642998405771011761742448392358417226350870452173365158658398511728731730602468323887377943383420432069338016557694972411028137963500819135587941751502820432820531048724486394282989918538791407504270441769633577700344616840863853127671318347307389486322383132992623962302928671753178619648727029935555956335767559429638966388676429694205792499428645031651524874284071349829052114975226599311093977124205852545958726717024893774839689091262222214470445507569150236622360674503131428359872825092050408224067806258123424396711720736099595649243644227993958202887021777158600276992144490519898859520)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [1802620848399663421483110657761,1802645027654141852107240140514,378502610364929530357775042533751202931637708732461183336536633077,5640266102890213076132853659270286338527393819365795720997,46205059965760266614196033971044001027366116058769063923642172,49418985127066110435085686131715315972988862771586118717763523,378511851239553006914423855619326996379056111262476842681562787827,11775784466115812452816686997971710440370302964,5591088547646643672788589114313574514255494114936430489598,278079799997522261257285631]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 175476693432158559263248331892394760445958413479699507522836151893146331598563315249114730838348783306454340059525167638170880815209633566410186857680188320560764727777504779739774025154958534162882275888444149528951735406116290682750976380394040999071329200295821129027238970937317299071428141630110312735934500865488002960303534797343621273552941489051379712495309749355372674460753721578239170318990054443484627221511538420641672040788039138797327753701516262963184906036601122186155370082787676885995596898253034692073034943032158153736438471441476748022871819416721899663778470338027910325282805230956236783431664822433413404159413319037335783553579431983464332443067123158815572963154036650010797291839936209399313215792416831918087070639095176109471194282615592589041150258278033419810564696750901755905668500515070694842744810281385458776982937904886277391219584587621852711964130351415535720782829562839806065850387360020600096652280906878809337463746431999628716858568814093999442483349500070969725099807119692426538086444422877701453175173958506975267735489909029222744263988312663574584644825603716555789005027829015816271277955507786546217526998285694759434785255795594364210758282605571020197897740408519151522309871329766483246643748927624644032227931349151505025225317677092650911177194679223142348379713173670030231424131342843280476931720529685346800886598154036888829168090106060213740333347400339256932409400039705047971522285181312426523004296027103316993520465100314087590955947076303084393550555727906318056143749758705924872920834846763437451541161656139570621290965849961929429703359137696482124828338282110514995077004991600023760726439674811505339157127354483112422196996259041380377967930051039237220249923388635759885088484644139000480847920477122713459811181667088050322469940237605499528206034993635528463641713509637209060173862748007120923408293887363972156280906153556099881012597581165634928409907390797111613782013181447515556923210174460818614088809422972835610643700454652429016820655460134512776442545097098416909975614275986438930341677833254742570485747899507024646203528543146526850803284004337395606099792193289036114266308516522009987499007521880681898337039865620420196924726902456156882972107922727311590254557068142728284165626382613845975902124269397735252619685502855413287856028548883081286042099848839489680527759738682816009038497716673509555660418987067096189000678250660757828145299376633059990216698985894170287776083791150696860392262745134339990539215954233459790969424815617163798026954363782049743082253533077056128993167989496428214906688032992308211543702324417453513659467650333421220486628165127487420035228998226954372187203833437904796383808022373376764554737725521961336639306507340326964826109)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [152875986763524827485514508329078517794,2099769984470629585240077791267,2099769982257020296394931597348,10973219008395674291877880070041100008513106106,132937566826751089391957402424873349308,9679514429417391606668926435060717100085047486,13793137919171639298458722815635649,73780429524024416881424182432428683462,90523454279286631077746995206885795280270520335055291975661880656202203500613702336934111,3218789189770516896453159579873,151546758866775114755350837962924912872,46203931929312686811251836246795801081077455430219778454941975,96835501282779415246012380211034713615465021927710,5640266102159462268367072171371804117248923365182351634725,5640266102159462268367072171371804117248923365182351634728,120971837358817639200690378829680111913,120971837358817639200546263641604256042,120971837358817632707184263304785195307,11062438344014789390541472778026146636256276780,11062476457633889065902152498626462740130591021,1252360083566924138571082683796762797830446,991021896949325532066088043984759883854127,1252360084134881140791674575775394546872624,10259333809232946305365398124788307216441045297,1268693637179129184817324664953487671980338,991017908859660258967719370060923690053939,132937566678198284677711769436978442548,132937566648481678072692858370262593845,1089024546227800348079814851502815861829942,120972080797264997016107721157585170743,120971837358817631526592642587373891896,120971837358817632707364407289880015161,120971837358817632707364411687926526266,120971837358817639790914131594347835707,120971837358817631526556576405885612348,120971837358817639790914094209878520125,120971837358817639791058273170702758206,120971837358817632707364369905410699583,1350368052840664906124620529891420397924673,1241471048880169133407858112427913608982850,1241471048231132026091004658861601567830339,10705626420838299420276901285663772852160590148,1350399958206964687640122625857200088183109,120971837358817632707148197123296915782,120971837358817639791058251180470202695,120971837358817639791058246782423691592,152211372587362957490216683645866144073,120971837358817630050817050509121483082,120971837358817639790914135992394346827,120971837358817639790697921427764736332,120971837358817639790733987609253015885,120971837358817639791058209397954376014,120971837358821270553013810591210959183,120971837358817632707184225920315879760,1350368052840664939974543479101037289697617,10661024929110468715079036449262449077770547538,132937566648481678072692858370262593875,10661024929109738370063894702934354245376831828,132937566648481678072692858370262593877,10660747224800339515590414863051688313969209686,1344916887369419400633120577018203751346519,90258119243465671710603655015679071959734607704408,51428001003308698126336866799215356223470941365509106862420313,151547002305227303698011119428452249946,7307483557802103902807253605406917257087059637072493572451,152212752118038222576861037402901737831,10214732320829645794369475847937610140332093860,152212589858761393363443398120200237480,635210762533953280977027235001170812934402430417218525107304559103]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 9040444976579426649936725273774716449428667394602608825149866091254879875837737124703160772593912310968268530044846803732351189110584444638942878298606947450653224160314823095172833081469414380254416742921890372001099993710541970896942852362182063789725013376836421624698762379096984331504136427324219909312151914811606481981493391286500184368339544702968833804063933259824134695340153003430929514410464166492745172675687696625809837349626868877918069589632928070603549519463742690687953685920334941252640409635954981608560401691717639383858649146752569102905078781041904235363892057092025572394955299006048570607426495027246461693475085692927622744382053263824549066581178932087155692288544106029038021965820521665350648932343933233802742486928520390434447284222944084701845311480123632401284872663239110547878160782274040059657880883397958464078835307510717728516684208860969015109162588115211416437214580570172704243936838898823248130775526436804799382517616930607111502561812247190871784319416974114355353974481376291179079096204613086599870825627490049452846257048736270394054965882560955448587493712771131193161402365454822276050615951667312126323086716506244739278104172781541038519934553581967285371107327236534213441961247900192635891902351359295739889615679609876869261032503655964774036610803847857488823785324748403599762100896471305744920967684669209353751739026574249857185280030068451069768971039168441811897537643861911487361636123475650270867697263633453393847534223454173396757848916625700744164971934929816296859856723633763878642244537119180388115496881951845684068828512904972523786213467632570316266318953390877540240908790843068386946066146310632002659029400151464208748737403489535389840773104187977496995834893550403823378831127669711653694763298138407711142900952387987808826635458210109573782543160825596854031418327117492232592706568822433024433427717761596325848214628820259701749234362675370084592074998635996517161519756477716440438132969930176102477384200282147278492730963837601388467757125424886080296443222270096403798625134790866872777704480403354633405396482858657315539262743866061734498194979083637356667776797073055213399544641103674677696923053806199297274762833029445624574805042483552617444897309430753058979691145993692971019572182482572117678254234121543277971041415314980885230844649947676798813619328852255334646996413614929166518211727223803192780917856742703714485951441182973927698551058725860223419450834223048216302285822425732835318222928943925792353070380838468254123955495037465388449071245742306177104622689404575157023470162697773051076254615796046585493347627443165057334442806533273393326689100393223409653297138000086889088153810180086773934237279551691898009356118213509216240210956269525765635112561331376734012936584684225994800903120483325248457751594300366179069864253144193603393007665347603618783394377282570596909805977374210631521224257829604939609206615213544591166680297979452935608423933456480025682555511930876882224846044516093004596755336)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2268126198461099825648582030070,3268405922373210345559902483191,14929656089136029095589596568777595,592711997137928274900463349647321105038510023288320900,2307798312290184488977617384330,4929098371421836551201853736134727469942669899306847728560,73449333974379149152204844613094104422457673282504,25732811074219331302263468590781057871146822356074001076305413220770051017,152875986763524827485424190044852483025,375215418194053807988651975741416280689519154327045694098879345660,27278775351907132788820958379550065116241919986480336231608124450088907775]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 23340947026300732921117153809758569811012568453802221835414522865268153707618137784271914686087164578691693942057003792703315351625616185962621601673383600807819107703511212018428112663197849806966467065646051930438434954178220111590467422153346846544081542806749953685773634028938689287046763090137520632576660376751032941224919699110818246281652286160708796338245319416624876195689805886911877355541273049844427496220384223408876105693785334978419340221387615630666493125089923215149486079398288317335328538617581940208730191736285175797232072506646625612866943736616204509468197636211326735327051229879128294081976815354090186007214234743120387993432707711727261651611565140324466403639549007964597993831886888355067676536167886040359572168004488678601754518422529004748683912331453995172447470543862652916382347464687331016569917596824877115847733598852631381925240104416212824466664912071447313597722430561009119442604479107869596147834067702646015481024842751033049148033149810608334338563206616979057713609792959794649323754879812200050061515888182213823383751733584145335392768457525592741953013093647292701434971392296545704664836201709807082122855983645711536228729426038839106070237664953595836120893197951937753118702215987019309010546324765059706000117016940353186343980413174446302085188654581254813017201839078114721123292318715581200080073089760049546620639481243971969990639131175960000942455485734978162986015092745410263536111116076198406793434350328443563336490700473470881040385908428557707904098565887909417511989380286204658076623941308564214297230744769854697377864468314906713128844059139714510079328598307856105012905060848870958015037054137281270672232925873687286846809124665627860988006111314906538948039279449483742886852964464720566444779924300508399258174061110301044091390270799030971714816107572003363471057853017493527182935639307111664962429589951338008693954461827791886260629272368402293057281510630159200576974590385524738121402540972434734317943066841441494763006783418882737170199999424982797414689420983982198885196098521355906607981468107181771446748485675478548825509322981993851433935957397037946086712158469876419541812011469956720349217404403316999780319958064192839849297883169508542786015124624834229789366396994019437372995537689085152268328254414931361795916196447337816376923274833107649058412629062897026497981034754099271327991069493204186616335405786193169273027277115829732223054989009302661996469266276593438245631307120840430307050067717820373954065340678500943162922436935333771191397552305401600018846386753617609227687941903827157288889968779766940370694942261483099362972219330948623013441420510723162068929353027973448775315638480256832896852352384168870608600621736771556162572459327633538269479723320976)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1822467784318362926684897310156,164178562666111823007346892654806332880,1802640191950863393590541317586,7994041549878127780563395093862973861302756706555686778339,8118282581143012031102139101841936464042227193,132937566648481678072656693233801786875,1089026542503831736742200983228031758267903]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 7735563630489105491600596132693620473104790766819173410167598966135282347098240975097496157076677143542719698183245486633380616250533818890656217810764712291077416470304989599451490825122206631479941165646972847354554757177974819905877967900775350414636374353451287501028998456448819609001195976577437447767992547175311357225468203033191320956918400337015347139681250943062392536830203281817983972688413760381184108780504306338757399921380991986025199311842977738718844904525772196097984175118268296454296767017464746550116735948686652040774133249417395330528295595777972589675251730439402675282958326993984436688186375477358785579674170708049754520761264596155868561196427116202983243846276954639518529686157025581089480036138135572294141099123968294566488046120739345421502183141214139144770115462434270989155156193272534540577691760106881801828951574405945259061351724422515368751424864114119301565932055544149183943423271650849958350626102233295533030685708933547111339142854108107862606147191416486836125622238248787362312771285874518995951755025973158514140440129349514268026874567289299918297080344232873584086903027204668753600092793774974202069995009438707430174201673820018898690697208902282147456107866348090303596318507339998113657201294368089028044109287260153989301516616525783823934563069663578154234853614626011675758330114423476550768273483379553689329260194563254401632264346175117815227498067255044018995787788669867105153610386030092293795343631602691965650099387166546348471526732290612268511509621922280014650654543350384704218770219163810829078844294948582475388368884800364432864663529896643511143425328252736811475607952899434045407035532470492209460080347260837228604348087604928342557810768794475626425669072648662625636854981217948684110371961080714957033566982430904357582115144808363931768792864664908988188429328935086876764770487157898957167836353190702385184383784094637220043459680843565610523914143995942551981614830145960889724096265494032982608333239518344484260521530907976407964226155698880160140555101064472098962821596083849374344123884000973208318547539822314562741022905503160839693695012369923301019600795656053226867321578000863366956690109442312585840661259460116983667266224503233723546181579683545800162589720653380516052937781299516271999115957111740458897219283768234544415978989234616891396236250475720603305893382882556742053594188882938247922333806417476288078206845071266228687195290560398517096110316064953201245594350057160893467003366761002253707619213798614218326456455559940364191128189752821462835429276496139080724370927711855193312911697646027254123977274971794248279213714039897420946316307589475660429555758592033826758960231579574987375292171229230775227966623394006768929481694028750628789885956210322889861513134305718720708774579932216)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [1802641400876683008219716023880,1802637774099224164332191905353,1951213548404042475274406229882,1802620848399663483055761815419,1802620848399663480856738559868,1802620848399663494050878093194,1980924109346891601871985211300,2307740279718231994445354006519,1802620848399663562220599015416,1802620848399663555623529248762,1802620848399663412687017637885,1802620848399663410487994382334,14767069990090042910956613330827263]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 2177692624826554484664315261408300622938141433843906793855422642981443298351771041891385459792124187199844563391290862670327230389286704665684181836365215942549809478231350580867880168221657190986396544596036484591355121419911087782605961029098099789985631944408324361172361623906565303719625085068573087789887872422035960544916949144299756871292710174676829916186955057196455114325983504686964384251217778018549129597436893117680055903555443976436992420992521711958614639029358908596248511628427297196547484923504626487300981980426742501516890015491537895848661816621086214636845913243761389929797325027747384740274940790275602002893084367978898518782266574372269929245532336842025189444835203843100339687112914008263859093210407966397371903068746197434700241975593057554500193674019502389861630514372485363464531771910390603969762424402639997022372111702884669668218190336506600214382060978177696520846633367986241787255518237074079931196056728439370252347432916519599991627706394227789463873997466124805866389316607514014029545899690023288304491664726833432836721563683799602329580187721822442009109394684507220953116296301831073273595736535867481634057605219463952332370287615847537045866423535861814394152117159786135732970847348379396836930678598387465383432354150067967056817933800959753564779456236721396042918289367105365853831711659617374239624940783123095271556922194601886267787204467171567629163400669756264719238146735402325439364531795585789875055275950487230128185043397120946446159091881079218920189684256545517301695119331339221306365605561593062408998333362465908178690336512433610101074145230118063698127482564585274711895782391542422831722158517393909355790875979797651503392883949666202972508822591158403689285720084088341631457085110041500968373401197468758968669350906480282833183517977890670133239127901674853596302815521905648595938037080395775958882675188874568553674384282802171295447251801707267499373305179234481078318295085917893763082529683099814199900452537926748759144441590769085799799451570689755756065163226638172501089174715149663694730749311893539541759782351227115095837048584827165066224670920816294540547231785562577463117280533160983919486212382905705468463175910049993136935973166953646584419563670440391385365632887757166090057358134969513599951551708770557609355087748331145620416819390955957407042679210621166359445145498983839879486513808416599339397488791842839467667518743274876744298197549356634047910901578113418829707441902927532849038677923163447258243903172263039502267021430358559103330684486995409665520268148982705253660089888928966181764735773254788433099514095643460489763627575391957441801223084378512182989887676564796833573398738785473191243479779165919069169852259901824775496793141722657255157608085522764857565481092463516993040409876896159467082671782948339494147912)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [220046490283162033386453084]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 93 s52 30720 (Replay.Compact.unpack 93 30720 3718836609971050998336968808402987317275256164973387915037586993657731593970457981726508496473588910668246544435976133690779675133165700175390282445937809804414834620389922043965222746108831357982830896034870892318324961971714188210181032252642785446488824074580325695579039405007223552290953025286632087834198905692853207378883442050612380363434350481583521044015752856589273913635685912961373439117871145226712161304004338159053400501154453154149090889443707447985411833859852920876531673697867682188394198241850943742926837)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert123355.Roots f) : Sat f 6129982164199485469502769407287330851466071326724259840 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30812
  rw [show get s53 30812 = 6129982164199485469502769407287330851466071326724259840 by decide +kernel] at h
  exact h
end Packed123355
open Q7.Orbit123355
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have bit1 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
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
  have choices : ∀ i : Nat, (6129982164199485469502769407287330851466071326724259840 : Nat).testBit i → i=16 ∨ i=20 ∨ i=132 ∨ i=144 ∨ i=149 ∨ i=182 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (6129982164199485469502769407287330851466071326724259840 : Nat) < 2^k := lt_of_lt_of_le (show (6129982164199485469502769407287330851466071326724259840 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (6129982164199485469502769407287330851466071326724259840 : Nat).testBit i.val → i.val=16 ∨ i.val=20 ∨ i.val=132 ∨ i.val=144 ∨ i.val=149 ∨ i.val=182 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
