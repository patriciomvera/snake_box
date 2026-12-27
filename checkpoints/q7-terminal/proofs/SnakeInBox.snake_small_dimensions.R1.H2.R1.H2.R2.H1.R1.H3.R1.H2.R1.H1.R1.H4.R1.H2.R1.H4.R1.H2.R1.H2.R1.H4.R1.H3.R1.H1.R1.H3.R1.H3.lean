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
def a0 : List Nat := [1879216128,2952957953,5100441602,9395408899,17985343492,2953023493,5100507142,9395474439,17985409032,5100638217,17986326538,2555188035206958122131335024651,37316956172,39464439821,43759407118,52349341711,39464570896,52349472785,234555518615963271040208914,28589718409235,81366276542484,151735020720149,81367350284310,151736094461975,151742536912920,85764323119129,156133067296794,156141120360475,314497105629212,332089291673629,367273663762462,437642407940127,367275274375200,437644018552865,367277421858850,437646166036515,437650461003812,94561490014245,164930234191910,164938287255591,376070830657576,446439574835241,446440111706154,376074588753963,446443332931628,446447627898925,182532621045806,332092513292335,340888606314544,393665164447793,464033908625458,393665701318707,464041961689140,43223191605,43223060534,43222798391,51276451896,59866386489,41612185658,40538443835,51276124220,59866058813,51275862078,59865796671,268409573888082166671675456,354084893265985,354083819524162,424454711447619,424454711185476,494823455363141,499222576205895,424462765625417,424462765232202,420063644979275,560802207469644,560802207076429,217721826545742,499231167189072,499231704059985,560811335454803,490440980402260,490440980140117,560810798452822,490439906398295,560810798059608,27652165721,28725907546,30873391195,27114180700,27113132125,28725973086,30873456735,27651051616,27650003041,30873587810,3505984024444309669313946652771,62016098404,63089840229,65237323878,61478113383,61477064808,63089905769,65237389418,62014984299,62013935724,65237520493,65236209774,65235161199,292594584795459331124433008,230924556079217,230924555030642,222119872073843,521231064535156,512433896722549,512433895673974,521229989744759,521229988696184,538822175789177,538822174740602,503629212717179,244119770468476,261711956512893,230925093015678,230925091967103,261713567125632,244119232548993,244119231500418,261711418593411,261711417544836,226518455521413,525629111111814,543221297156231,512434433659016,512434432610441,543222907768970,525628573192331,525628572143756,543220759236749,543220758188174,508027796164751,244120306421904,244120305373329,235315622416530,521231599505555,552019000922260,525629647065237,525629646016662,552017925083287,516824963059864,261714640212121,261714639163546,252909956206747,543224518774940,538825934344349,552021148668062,543223980855455,543223979806880,552020073877665,552020072829090,534419296850083,68996141220,67383496869,68995158183,68994109608,63626449065,63625400490,59330433195,309521907705524752691892396,565217435881645,565217435619502,565217434046639,565215825006768,565215824482481,565213676998834,565213675950259,391707462333522993746317494,278084522922517463984017592,282920816586871526075568313,35864398066821676568763,3062691850811052220,299850058390672769097076925,299849025210910239417864382,2278033350423376699349369295039,292591632992110981029728448,2396910654813924886359117566147,3909566533113974983,2149305720667533018003201462473,3228691500125908584104825393357,2911761924663645854868837699792,394127380098167098524766420,288967216176001799005835480,282919045699440449958613209,282919045699440449954386138,36602664210308137226460,394127380098164898964639965,23853292336130610137235170267435230,23854421418456275657709227801252067,2456343869352921047289408688358,3639077842228515047,301302427095272,1663975189744142149404938375403,262366273099693114425217261,1921489691195675020040532529390,23692162141631490053393275460751625,3565411190811532018876851425548,27423967107993678410942685085503760,19960287941298751254302441825538330,96914870556,35569610511186507862302,278083342348904531904106783,2278058739635701282138912624929,3882325049794409008070263050530,3010881754089642880998727749923,105504739620,281710119807759430652727589,1350395303961868101559635941053528597074268,144237952268736739834921761549349687648,1312273045042756751807949299283851659579746,103893209443,79197147492,11062438324074016377306001594361678706929602923,742378899988847124855914808734350719578533738426143099,318896762884476,318896762753405,384867997553022,455236741730687,455236204728704,384867460419969,455244794794370,336491096281475,472831075520900,472830538518917,472830538125702,345288263438727,481628242416008,411258961105289,481627705282954,411258960843147,481627705020812,481636295479693,9933263247,10470134160,11543875986,13691359636,44297195925,44834066838,45907808664,48055292314,134154647146907,415665598665116,415665598402973,415665597878686,415663987790239,415663987265952,18524246433,19061117346,20134859172,22282342822,52888179111,53425050024,54498791850,56646275499,486042933825964,486042933563821,486042931990958,486041322951087,486041321378224,486039173894577,521231599571378,530028230513075,530028229464500,521223546507701,547622565286326,547622564303287,547622563254712,538817880297913,560818315170234,560818314645947,560818313597372,552020074140093,552020073091518,552017926656447,552017925607872,552013630640577,3575315922117886213334668874180,20122438280618156032669061416751561,11062389334712916107580946305974131678319481291,742375611565534398062911085249581712422181714707878361,166540162823462215884695543317088462210336540333079816302300983018537282501078124336683689770414058626355280621098064840524698111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 29661107350277152308499735705718526278229831229533094415349791002657340037554706678696355273682093927649777763424334806739053580941593290664635490891412988265511806143651107362062471064619336769452783279527405407798299322161700863904253935384739278214921746408003373392318002768843554634299072645429519148059965765663870762686818628360240363061189848745676761571339285355525739088256349758011824969876484916498886785782769320778780342263323098702998207600350229322666103961247642977438994218652341637367892610641990621407961485234285290040846937402915841718446566643783600905028947820571241883743027302507936286332723750217203102093046887569382635310851921841908425203304441347173724982593370040045037624352494576055440088058318346198972344132722251727707791931141719268337476886158884783364374469901337497804721007924247031566662330812020120719144768793412339486142224209585548495366164036512308180645740771767735851224600799456292306674008249402994369656465286807459409720442791968123792201599627128198876929055266419081290818479539068920583543259586467737387456955941292871601607612094593369297796434375147666060056610738578628476745374413342709807911453167077710748751500484302240615812826218216842020079598406205118294788469988631130264706678359464403855295259572863277611987631428843916863982587250502261586697853690416989660694071527549855066848770182278107741696290286712474513961346502030342940687462872516108905631254716462882009692747117059726553005011006609502634660572740913006007346736763196293040700171616066684253547238383632401886931037575190768926894583498946750684439948590658032929618164661632230561762147583142653298017497818262212970239831638395884364055070745185594843611487558910039207332823401977676724200286577232478899753737594073483906019766749035839043779661291272405757888036718350261278304281871213694650430572336666190379765592696611224367764302260335045047353544407703989699004009279195428030073632567312608017097525841539000152831681396176035702804146041483464474347798955083210210980230180711486664558126872887405955060142608645703477795696225030909730956440885809477883079463278937195634547165755158078614382835893531231643486647137412071525415818045463133849111099659235553561618325877064606860657817738427734174285796828952978595037632453487767540638940132128531600623137541297604241692726578789143386683233460837296916487232712506499504910857957495201025282597526548258822491271258042326039765571768048028477747559532157818004265615511857754809964479065144685965752284491377222072445082015385260268840200268093355309039466843811634799139137751286629834800624015833533088085385165201120946209728685094786054983561993556890955849307235907526891486563069694903848952833989214534310140890625796968835602361447381518633588369240797508225739364885685572516218425576512276426826753287540385044999865276158377898158182212495558143077631400675807666743798136838859318204671162766750773409769807713271437013950632831114118239587468622095926884574951572212715221766461355502815023721015819218083436483875677438151040596493542799123779104331640194522315763859813365031868996530246044289439947610564606796995233719402489272561805111348140795057272159027228914749178049346239217685081840218961711946689213935961504714883210909243486413856071317165446383169110446924679159467840892123066930854636670406318881916630520589779219520226729621988295129613423666570210813230963989582033882730753068078813884472644034424182501220167173480723390531243375600134273713007567452152125793133066765086089737944120591889528876962486157302847879141157473130563302156078012423431057803405408327922021393543065693407424006874139818464767078481545723264121896750518241161293670274581442708437049226436546985193952915706434287370155487050410930885489591789178668037028516654222927342072619065352569477957703530191350689661896606838747615112793813980326273001808608012761160515850692955352470871982860361431575124831092940525537329154)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [742375611565469063848462265064596744497414063495058048,104966951554,87250211459,3228787004822648014279708709508,278084965860554613538886278,2951383251211518346424563864199,2951383251211518346424563962504,360286017987654852763095695,29207848483590993992054695003427472,288963674725447205700965009,288964117447304974730203794,35273940118061768184468,195415907434041270216235591349547635351,25976132520603170509465,298636704595842725539156635,262366421232184416066540188,523421762294430,3765464539717800608,2307772928242624099794636083873,2911758293311394482908422017698,4341982469310321315,281706577456366148781281956,3704061686203349553956886614693,3704176547585766961135075660455,17217444018808348951567052540803645335059796658,2396875594194809223538098639539,18580519568249562790304785380905655,4125387429094134505,87789048554,105505788652,9655417430976418862912368667661039,216682743832433363006815144208121402205,1246917560754998626147461111587488025252735,292591632992073584747287424,1775128179374956497860957062638302279111563,3765460141133337484,276876040095007368611959695,1775128179374956497861400324928026592809872,18580519568249562592146401776604049,3030621086313075354549178930068,1246917560754998626147461111587496078316510,2149302093151934221578200552416,8827859820681908877142912228440508315741647387698629153791]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11135808116369852820379091125553198287804014601377791594446000239598857602327957328926301873809346961170314361545484957406263495610530270419177428885426630587236813437354818990215832877447547114795503083737424741696466300824331553032768653642419690469445851926867968156114384966650805461700935838672814214348370540338362566565155338782988573582064026291063368361349715806244534800198735970660848184613383326294671082682667662464168705429819786355838395464425279759241009572557398621775522247947989371080336477661089071771896523138335653122107703688601545406603195958774965447085522160606302681247040533161613558248608945893584091772945012211572586990079497904538485252804379778613336341498859658951722630065545022145022694584532014025046582909355863469379722526991840912869010360813911348941230578759285486396320534500379942903418379773025077585050629132241736276467514930127294226860858289156322015314511204840466062982931052146846106760466987623241189677951511281816361378846872947603188900004550493431567045629772213873941157432897000671616524150144078953762380371303275244761545469090346932141680082221227884481570426061871120375412520775118412294408206124260801384101294032352025026581505797905791218247052843760576863877537790254446265314868317023564211844033864974781889759054138310654359097805804579300632699135725203706858792145821076344216970172416806798561819052817547583654186944747687125766941613326782547200257588418677511840155926336128872339982056474342532135048562089963435637721552782577824362860796751453392351186425060334171861658162670819676130154745071544421818051898161790693712618922558090588794270351999638295304393273316125131153956849813329738319828535492633665833760697310668803055199060819256216113639593156301197009379524010743772452568808328570819736414594841180470723129030777711787163728375646130805631283022170497807833080342828263974414724076307225637695488866135174836447040359054467478469786098691701746713712702714621142628254963518305999741035178367515564233398946491703869331966897431941825699268373455054202654273620829583982314428028594409831046015058078474242192929545709057551580295117515002747269710352604459192768181291188344435738440489124793860632558285206522604269921962130302273101566487246234795918042552465829161288491288158130680213059608359254416124719641221659566440900280240295050946363898727561289267535991391228447894667307121954619400322248085935198352966677584825767961529869766331671311466705349300110418000861191486141887024685921981749589914019283633890143342652130129486799701435770005866918377411970018446970563788037268106525663080167869234309478281685050154855254006782903890690637539222763305883971717966659530383525153159773553583989757942802116810300786733470645135925301078155179496646935770385670754018939938843795781480793786753510375826521223645550711705286714178667286180)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2149320227777602607122468705309,2278068413257056645059750237240,33796921365341534590095,276875301000062981915251866,4125457806428247274,3842767792478071286148475917552,96913888548,29207848475128070496804152081126715,3909592908510598460,239270694708249153509801625842879829321,503629208491338,503578741609805,16227878910976850162965448258753873,296878340314525,2432069154112705951,296886931232161,296900086699427,103894128036,18580489817793477399955287208105438,2188861027780374527456269248100428677322239]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 712346896925579059634790969777147276471282089718752540804526360887432297185681562406124981869275554205375889360375872210926476440321584574966133413110017629709537032840776513985439942884828119518799548830362819499209494541561593980775421179899601984999964329371821232390280947196810834057762174490270648096720794131867450967291188449277869747254612627904288706369278513161304540927865115058370790361175906953071050174659599826036885488793872381887466877737339564164050037416738450180737696472751049424386618569206986188339132838507402529666346586556188537894088422292861301045455703098409613700116528959670349541930320884751689159168592725082658600964787078784673286856238603749575027641236993107326487776880943064542492338292385291327273935933043213020356495165214975218186835254620143591859907682503001570437387264078689745401318295067590505238661339193687948318765859484002145761980175362297174746318906036936909751960389100708980096225458977447525851832343968522949125668343098286380264504860525179238668526725370328870383933420477861319938885259372608640912621738665709681442067083748965516038409120074587965405788591909404788765872572116613336626658299115514962246548680372886206476982447394162268984696512877812500320736994460431813673089275435568042830984979228034282208736574565081253622417896333214749911479560664140424725721199107362093855485147970044417341396869731302729850856041160238753031249694476039773871260849423949469452888310467633970529942238749155820638266193083688900401806012779985956172969753626397018376723049708861262144988438747030437335737163981862370250631765489050143610875287529521629452434338548061719571513336842842251570912880055515919820406696624269328817836559754188478924407889773213587776684440248937147732817429711674224310299688580770082505083184088989660206158120973171923678866494196359263094470094132448994977911952297820960375957634151327899135115683903697007812054481106894712969403946933123561413654724490482622291306015035524292989081385839822918337914425323534743888213773240215306297387911754680619482495595546158831298126755424870753752163827283443230294823061686418751629951274204351475218644620947903657340627441140970771959845267119481277662221777477890416545193172044295405635034314866547223465516508038812764379950582959233139805596080228964700737215743744632346785938667465748152479605689859369188990149383899247695038333976119813657471969673070626571805511607476514156444851243138025435549103761717177976508195870795008345904530274529853410070150135760964014710380302695233973738262587126982668239317215401399292844409127384468629018748075272669726098731411948147208959457433678778491750552262303102714402629964065947131250262761457441410583058490319225555132724067024318159117737132984140703135511875556)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [282916093679888522831795718,16682209791848640604795649961300819403163244047,307102580146612405993412112,2612397882931156642,3837500130100778659,1246915565614930734139501892562983353587399,87787083467,1622619200248804019963447651760407800092389,96914806502,79097585371516003404537866698260354794,10214819436437268300596773111222135415661664038,2396871964465330664978546595626,10214732302218750012117193643418695638809319274,4305896495001180014,71112722287342327580044739370818976912880984827517060180645788,15740754399247557053280957216495588,373862678501349,10214830325473009770627603939209573232244430828,1214270393329432000420995627227463173674997,118390286195049105831721116607815130152082954393590,82419292151,181851742906222697062978973426830046890142088369696316351028209000866537150463]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9815759826364478826454615823541323447529062609483282324417935146059114276282717169808412524423136803543822175371453708699112806604759008471597670258510080259712160011568875509375614292560558565480945605448334105485985902972254773277032351960593935140602268857696441381446529732433190248560622471943750723468299080482578990606964152855479961841194490800428147806847263754294058978182394252314982043479512706271137618258262093688305265152261465781430285908529951798014941755517325325776434812085934500404872738456025491113988039602896072381560608153138450969686761446467894124283901922379376887946819262591892432349076390269839356259564722583476975950122717003516675394649961514125207476998009042618007265718063192345896729385630459119007341970789762127460216663617350064355010468188494902456167496429470870186989725464571819399303276373183086305298486103941573247919282913936310280389345862431682348878004332998657350369191662493133834065344040369524007166991025381340559273230501482225021133482902472270945142009796725989210917163053447879736392476559777005190465277105265614896187407942384460131914109055102024624566543974681818481694220030912247842122136449320929664201494313437205264685233192384419224500291831240138534723323871960537965544662597801757492890018812382973677572512864807870244735636012490015127861072102921257596721795717746559218471872800444663619590418897504951826832001016823931132624713980086722796113353258599558875227632982708926232305431817933227086871508520774679769717032893917052183564948766817414156104517514748142918274768292420357445702738450709998587204220606092139449767712145269521284341576580489622957888293262409746874881521896742178632695206184927890169687444176833357391873398375171374900823762612473337902361148740830222537249242692554243671773483736340223469170042079498560595281588061592595769124727372047683923605450007439744761100060817499516514327242216250030113070501529050939832520111331952498827808906062072448454737894275266079870426026802774521048368241831423322202106473052387263324217748822663535509077610086920052594336542772936324463693825569705233495886953902977930079234830046267620727893006882238765607091823428726643891255498630552450697575864452778296451815730111375959292301771222233357583769940632471337771213941598635897173283707534649309744872098779192207244191087004800945245672073461937914388555222903459255155122804776443085108705568088578710216243961154498705924625729040816499733348137087211643187625681753192150753594707854141110871458360167143797035922780252194903937289702763029161700772245350511691374459968119902386789753538301658703224984803514682817222700520883435407682553449582489536854250822318679395323625979072780529633929820282324861848694285151924791234721554781163244613078078883360158735717728571584302129106021389837534557884846541249994)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28721021134292413909112796619020324,235283010780315527777004643835865798693,129353109636087127010988691569361432404768999118905,3747381948401883195,394139483107977440411195472,15984460230769244632283489151195220,152211372587364166417477531525297215767,2149302093890074174115677346072,299845630631632324575074585,33798236581391956023633,1252362078625911925480123217257731152058800,10214813991920857938702619829648326422075808251,133737659214894475388211769930212400500334443928063]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1055062779869071315857139208962473475973416115203721205277112594923238665811624256692402703346345686111510456026543658398905820880330080419606839217962765753474992617798896004007382513063803101638598217133136424103656147471142993276411120292902301063459402285994381960610503604116657761990370392796458636020547435513251201711585936347763746023611562734947413669494565718116151641567697620943571061205462167915623565591050948850896943417905586213036120306505391854476225844920556156826018696285040714889095431645252567212446326834416286193018952409598411371766715955205792771330308679293125432449325361808196372896277867352382040203818070976203959664127109795662383777228565943547946337699659395502295093943546942354178028834716346455549612617513330701350276211950233593984471972015190313105805274967706143083058834054409536844255706371600024580060781468653808079908964724544462963612125961743756024154077042018343232902508110894951232847940892942569440465133611150091411978710329175297023881514918630917588949046666991026091838539817611810827565052752787551033013455542792491860142162753199357140251708706862246911893637528448523974925964984415756031222495832178571304290965874849565366728474969525628196784859547962744324223488466556529570197800345993499363383332137107030107094333526696295649757286278655143289178130461773848973241570712635919355417039683125647514040264315276109770390565754406239421271539197763680700492576125599254613902096598550893565675192875554043775883715277875827016110213424954897337369046003258410275710835615432688711490563360668272761523332627502390925637159695100049390456521119008532515615397987591484523515245990557511930670993659271696553728426651441170339158397281009190501412237155512181059653289495854491358665019728395363813196261056041410863794917100951882649899620209401797983971459138002406085815621464079384450912997098951113879046304204528140104834329038310197594126823753993793617837156159457187364469971144010524372642178221935177458339664082205356976829794238463257006058659909337627885952052557788470717325009606595219384052373698875091657778591448433681785441762035999484114037557552007940757902851939731250050122399330959358236577118595853783541192231663536708583010324897311885065168903212268003895740530117020779201917898214807703634790960519894941294196525645249005417520892036768132297622953903923603003564548403634659806204898725363512665010286008236369116342689092806810513841873114215135992506957296194803709629578415606350777926105782397785499970387803317838349732337575094278344228218186928129151461046905523086762456206883168323290485479949074299541821154793441066290312677439822430854280204077398949331661446867166743327352415049914348739396732903667070701721619315318537300349308783615231298739864879516)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [292591632974065796194671120,33797569756140768762392,1011759593269163425205809768882314933262838035816978975,434459206663410684068583086565745444524854066701014267234024036903,3693384939876981288,1246925536123151603845534647173847569668850,5836428531488941908024138256790843435565496883280611515133,106044037970,46003922967074035792161748112174033018750054115702724715092886,81882487707,83679890107964596688584328959045374326763931835353,604411276397578976568728235540548854815709,2101662996175865296840846455715224156707816,2967267593895770594233132395390480739705633389686659685363,362215282457979808866349169359186739407910030614404095]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5454984315182907877385193741193498765798878200950441819914705139231499701342257278633410861829347640369954155898786247180397269927931081012625432280388620556388976931446298903009881361163998106506530579172041592396912362744347356157740748971945281181480976466750380528972444968251428891159382298031801961514928703852119426309519901689917701553545422806373278545025127711963616586724793047402541836215356488105158788923102537144475422663516658316483427228627009230102231753526717715326950563461240735513774896876932397122314656110017615040312771330441478691233867321204729456741949672431079696328809644093346304235121919999202016494790324596456176289344748081758891440894245824632426973537589157275926078318190008477844392749754351380078336026034762409361005683576776032010786452787742056004535401570227498440524864921988825967807499785000148689520718734992791973417892079882040020982873404693511319351590867333708877819060182358313947453062679361238128935589932597726980786147301317323327176764724566349087535541396328581073881561551889544004405242433875217437157307486913686794266030320560448787114200629302947626320653200547836559260327321629118081049590717939255155888253491743235939604896950306118168635977963979057662999594415697176767768661284537638900992631870552516986147688079126804744696352846658790722510783266187551724692632608349350165044501980870477784526170412940895421177194895526034146869055191225015853283085585085891535044746574849222487260230729003841142781326146567283602571013910188232390284668380831555956716437752105875880824956811991771328824714004214221505826144507881745191122423960549643366164433664345527483161046078778856012994454782529460530782225864535337453922682963771757034141994559903930450000921333435314463204212098917652724484094385239595577521646600595917927988811504654684374267981047505294130618573640900420542151828993294512759380872420801085284218915332098634475655251161890087521746961372934021535661171301684667835975655571116500770316026374351761842235202440474404835274942624348056158942505808324449731486340905686666595080946960996578988578775040254973492689462514053432463334734885523764279962796262380661734383365464201301674548942965849682675163187291717634557218642502673178075685333066784991286644663888160840735546639640918928911659530081030945999257700545520263421946725811005653232982565949811392126399653812432125120067494747854182364551163319050683835758351904506507322745296401146215627189927281582828148378116554972138171978637734484644304425403600893384367238363834639347339820451208106858433122532857301328196416930636660926773297622006414004981614630734057877623172738095587826470518278598198569127918473588368272509082407961047965834428580192394253057533246704278706584251545427349)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [282914322756406653020871797,282914322576209866403421302,10214830335444897056711954218633468536083193070,2367219438898717858919283367151,19392261632577077708887936091856115,104967937275,103895571708,544502301713089836208141569729043363929345,544505626892539032587646281418657488837891,10214830335444897056711954218633384973199482311,3852592724201769602497705614793,2456335402149511085418923466186,978829403082802134653649584157872909205675390066105822,394124871142814690421448159,2149305720667551032401710947808,19792636575689084412028739096440379353758833654873616400694227835545059992297223101951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 37736663596324015789186098090489900184180783453774917796820603610964868440578780779520212453576319472859029309024244443565003991885502217873938444923722357820046896630060842238353312791559140193642754057348291503972333410017397501708781279950602880335719226008879749984969533142062121252979718705480599492114245451401288656376777391702387098777269294277587220320693657717586863035895500649639001049624189124858323923199424316958637247563681604504561542605602403289943198088211226951719944067032620855723200278148894554239544764469470089715771421087137978759255454334347845379530547720187491290157365434158284910130457167061308203674074089032875277984585036463812098245507495168517159630938390764975852946138414552910487865295919149186421317689392772596274874116495441389460381124529017272603148954074603116772398383075130373027816643762865339780941762803943970299114322548038825485228578960874924950412255085825567442886431817216915957601345897687460916256789880271953363540708727465083243075456568284267356662984021171626761085886366272654440674690027949146224295214329870527140562831484620643725538306634069570737433254993177419474795977463536351189340187081733285398447636997486970706035493227886310361502863450474436836030021395893248239117493825434252407161447351383104023761167403772094598849930915894102087806844183276597661680938412797456194039690402073570365870184564662048364225060444882463893334740411463971825429835949475053582411592030517613692280112214032503378666516278473332040765315968027268539467225034643794441579575201458994316164548974074827939429647408126209187646920016478732764208455365309250814792435990756402383616367614912295315385271352900597838013583993315447888339277759293903801775457164278760485600145917571510360249941418590534049006714341641570856447923164801851529197349688346973030622882788977026380962299880373530129577368178950829815580418150571219253096416503265507356171443437121150572494054747525458088648881808498235762933074576599740742436040263495711204949585678936140914638359587373479121006082077151489262755565361533205826321144492371994141784913940954790156834759077193830186209713096354331868681004162675942396563509685654537898408054883152412378985084360277854842148364178702663251906734193615502895879372135150644170630493608184559656949592297250435156066053774110159228228696531110298036229089519088694287157602648523312575754337901198019133249031309389348242156050494471379916327704477490103647168619453246162630336007608683030981390639258354250923847158192790816043832992501846022071713552314094202492788246941496800898122835590356930955612107185371837344686699670653604792191621648177957471555289627978227127915647935510235527960957735892400130741952774630794562168672885348318557388908)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [79198068234,176132364908463227563160824933768044187,2268129830108589148410068836022,3621327318456442677,109799776054,1246925536122973335642255578204574509965152,3842652930504078980343488716641,1059660674941832243370366855572114053745797397645401960,77945175886810151853522851523827232940760578723464200814010220,1980927738928345627981630283629,8827859821046615068092447001230181462785300291102750285687,108727017424,3575291738435648902801964277714,104432115667,83679087019775999693487016980199538186842680795097,46003064679757853742107237384511428723836227142935074891636735]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 381900955339799218670558398694119248194449576618280324456121411826646410732679441394476499837447940643129835449145474291405531138388344965596457760038103757367504250932236323651022486319130440426501485293061925920475958556335263047685432288599180342338982400419030759816087166055541662238900741044965748547120879605566975132213662560558816818588158436386306943571488157085284484225157878720253793583223624524037662397574926238116723808015194071799742366928938346846373535499334779961535434615110232379011418007979090843700023344225965315044109948395767193679760146873639735614185132112963499041881536142885417209422202546678874446774260443808875849347432419642549788110302245162393949571031715059655775549483650147896678501757578195622064746255278199165961119706442209333411858373415544356634742137021874544463763425155965902679261816664932052529456672157575771543978949450578944340015056162937810170691510641343192146736500105947972863480983976850433155492022887164203710939461929823610071591987152014718049998598880121347555084756611335393001335073756155166967030130955238996936877438126890954119787105897102303268886545354241195289115800329425689125691430668011469822820929715189740361720905201218319806031746945715723103512805117918069047773161986636540741072047574411066713882467686485529576669764866053895942963870897352638453914791393487782120181925886397509630680696885454751004172113622371034765668107320920436764622591487416350914107522717659886175967791843988311474775391761069721520140117927931625954430556627826991589079387481876161426922346313912458644760864043130765538073423462115278996044940498500957752315480116949273400871648641876547771488092268632422876184449512516521588008079907557934681097825719899379574419028851993780565442801273892644246361557790347201759923282128626653852947439185935094776149225619846919963213948898010212535801258721399891922969569163302689809182108915770371834499756321994774669792827370578453928041331370675846086182219837686397648833418230903574220878281101973728742761604769768795451754910392249488916688998963668482762917902999087762320472825941928809741870750660880427137798441290846487281388123224036261457710636188239626279055152131448649530507739699571522111910787657604040018127983312818325997280956470098277553720249946159222997697516737651795956510629371104872318558028660832187209360550758416488221025695113013005873504918788353086762497541991518376521064419994875557287184928622383484225166531805039236739303253986750547655308930346655178119948709597327631973305777623309909143747192965312451894790401167802223963300841734914946437428741883218834996906814357729219690400980759611911872711850967657747138442289470837158654011968837524852947079818282119575595765528534453349180040705650041769181379111522243998648)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3218772259791005426656183918699,3268295905991518710798022418588,3327874188676524754552574451869,1246915564235687251291975613996062642544840,2278033350423196544362447315148,23692221570006929876630333915537668,276876038923869125825765640,109265068297,1246926200736971228100192030108104650137900,4287675363072975149,1246915564235687257338524614604755068002613,3188933410080268601,118390286195051099673714793982805239619575246627135,1246933512870478719193799904477627950833991,10214732302218749962583871609183915983780716911,685511871458707639939879371269367580166284551992287628,18661966139872606074480217139224977,26123274044024123728319,609855792564373712666781675319540739908043,1161406032866339162568155663858341831815746864233521619,3260969009052131796,2258202126407666979458011931096,435231005953420813896262106,7538561221256294361760101770124171024791708133,3211617680006087880330214391541855466402554344,288958951854499596549300713,2367151733444378655951876858346,199496669756871295999648240,45801952183039516528595542167868599947351435080123312716849654,1155432511592884768054516604096275217250810788567130623]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2756518472443673932878869149192299122124125628044268172418042699004986905293618375783127298573058267474990473655575373313218010561337385762693017406037950221528258730779453520192132577969115197784749263361615542557074455329986977951482609685057644798936558545438769176793641918810777836482272172640958095318862734965557983229690015611134470967958550818557517715435391820387544189407739648835864098641582087455603270733501686536965526221491261780326261961544397168611700519586398686466252477989667639192813983577063323560924124349998589682488414933397055139901420286963368558500514891482551948468367142913321079934148245434039770874119594606534852086796661710491083813751432665853972701806836991174382333429095983271833360516391835635961271124882986365979319201769513157769217704093232769527970219342048795817510417786494765043576966323572825899652644733938301450117231160325342799998543652902853539137451649035439455112824006843176612507004390470738857619606896541867116728522554877398236221908924528605791044995453786986950008821212276528323073328680457935991917609932270935939292111893587081062011805510314363114655394034931095190490895756718286879641492310293755349036133432190174132717401369255261013114583604790313214236191382915674546017646115727094949853653929496444198826906159928591178945257688494110354442672245764387996650736293304087982730010384924755114533161154891912219365214374449015901768877360400338766128322209204497831967854048816534323990379076671192349685422074876433464317841035802249135627717119034252273720374647607973953400477769410453268831884977446590445848681231203784771496641398286379048850847972841356298782131747490995589030132229541056815330323092758439476250828197104001065757355703659854782566312776574135583914372966029056161174446848760264612803647245735244453936380398145426337471577572349158138733147602353540463310082251617376247908824779059716396942718846010547952123701622885325486674433705039596200440487862891352274530190018652534842330030338560289140894714527514616452678997074209752783349631273563215049239611146006629240801125404363304453275808512505921759843541797599899730164771697922873033530189993729655102149128151664532666530185337761629177527449834712577670167142919043037783264423699985981900716157585863244462495321180817669280917040940565551167523833299791940929985219984069550984149257502087626152370110488986935772477913381411592097007845017775694914383242874559243703103398799877925088203957700465972263938756507158921915397492337983019590894779271508129457779109851957428065536954209709975048646649117384175647000970842138984887526385213208704140079506738069803778909619444925851567598826103353041967191538444088309833570219343497187704563690455772844080337119615218021571827661604059687932228737855162066761539717527264142002979443567797014180945385373804)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [108189164102,1802620848547237321293275767554,20040823328601719793544215804486407,1600809227456254112547882032046550479446806,66505863048877674050957951470279133411004179981102,96915923759,3575294156582436041637713093424,3639086640470860657,246649647148736427540620147,2871553584899701638902156455361265919514211779135031821454279780246397,37887217126206441812831572287729869706,508019204367243,1663993327320821089229205775246,682505926226396933378064520379814820542467401891095520,17201503903850687904265241064809442,301058098658525053990740963,1285060425142518177196685589749985197695973,39867749440989882607765767644483288300572736795103412033068911983136515071]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 50533154281636775272792554719888514441216003386729274771507712846664621500697034454173797956639359685818631875164117519157300299962084400519640438175676464533222046180702742643711755712808704868642539178293217751454813562563001340892009541905082148865373134152646997017899812831873629917166162016386961232790503127305954698762237909115703911835101611510251899839129958326225398697606602663380282173929307519949452532388432388519580127438560324051230260388833906673017232765806223540956829212421292997407917454951852246311169016471263858261955992578133209882925491081028656471521910987904442607756301025252581951612753934758211042629578614630620587975212423197844995337163947746552637588385207791235631085649498574377933827137499983374936530419857454173133179143996650827126727700564421238384714257062708783171667093435666579944741712364169303424058792028803142628070954266530523962693970201392507462671690316653678185714971881480264538511495396425700658203440119203870527865660428056034261543024028534198258220350944210544355667885008755930826011859737899169406160064331284742997222649914023906287233944493360249958382049798924762482757734369059457303945246052236988809705559583091187182283784146357846051133092662948414449896217968942981555254025016275250416426222316124390771855770767690772704882014355493444655532997790688087948909929539078715867309771797193500676380486942575274455709983270844701712489623582968297462250015319997915512322093535630758634713046566697773770774705955432862742312448793144306923277079590499434807789845053209789475459765924392419216086813293144369278813761502517941801542950618345067579262390171866381397477447571005052185969848950463267976661302321402812680497722709598129941194306688625372861527322503721153140659486375938377790166458866076965988688267522485114178595064353541479422775243923040182760945024113194102888740290931514801432169248072105955955557822456722357516543308386124750124188461886953261256964737354181638594079668506964289115376378050034047029983717011025783098868532210258857610232697708947851915104051351080748649309710508987492886505504873588632345832991932961646437772642741679369903363233163356421262340877349763323946019879814394523378221064765396257807923891002764365093600784011435404332303538007938827874897228214768892523241410089833616249072846169704202626563810720424015500262848431379336425973615079042497360790759368124509063357771343219987290075393853799403613720999447553606448239380389689983761190782631131521600916864871373529712799972143399673650945449146594332757931121762364613709942772465112280240067881672981616677814806528333523796676963407797634140907851411044563475407437449613613977014594940854117242307712737591872092837784569528528799129655496540748)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [282919045699420644520043646,2258264998077729777039077156041,8118369696753068891971510363344874058404767006,2278051486080783541588917069098,144237789940113500377189496669308364079,15740843550275412486029811476145466,3087238096759251225307118744220305161882592688622959868086808379303423]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 459428053599948642443553191384208008593584573865685159934020690876009746904985620798823130370622520860111866105472644895931322706317239516669254277720080812326574315859814342396759134305361634880775146580335552807903599461129610237972606932052569215295474351680005806065661480562190355002191233710733461999836718372930616978954773780990347428424208921045494490567003396031842770396606266906673235311349400202090703791627305673369196033184460132984908742250444389748957753864396312604884415070313052166408746032413558212749169828936804319143149483040453672626367771391597227399988871943013024508312677977854037157222459559568342790863973368041849950468008808028288974698674657944284013980861988008963742642887849962060603653918118772480345405847271341577687572415767350056100227283344318650240382913047176228173196626587871512772997666388777265938029765811223318381463079848716173064667363368305930511619312928303983544985731038544245765366227883776455205804905082098979186346970185766774307237754168876754080522839991542456807554690821653203187066194844534932468025280393291373260065737847227281151238674993033269261844729484346027210787157353989184182994538461983787498519836382737455324796990319115858380470837853292654992535339559510573448412343961679804424378769820597856678714734121858759987556559880914137580086336841018335673205717071256275678207709392430072884497204271132982580187011708324160295716421825813693532421125099762566903162929257957349031892020432047798881042742370124934026742070376275979256436364736000023797934322742387277948161225073331982187159892678700787483832859383457276578073697388196781495802424879425271038856441363860502928996950899241001986434094161013244464173062562118753261374725439875073832930614187932301773390968608145029815898206502847262103752864636609875296647170350798984649824434336264587877212499271057639426793420298979056067715759627691522378109907454772231484180535395379320090177733723438079290758991196551011925343701759489956407680945731592171209620714073149577903876848303936359502196870189035432689245564521075862271303178243166262284375308375975967835240234367742823596511146912435746966043269842148604050703676591115868883153413092236104313799583453394915767908309665193105723046063633564361817869384429919489007378751149336282047141372282926778152170061087879823043222225824707840967103016611809416183399283022418568451688679834251751722394035638014788454926636393250110886763484833589491248731717818186244375961414176398891051341948172685768915148415718550232077123250023660303894915238467816188210866071287151404223695285668367391241436450016084245071529379682923820910283961991925494802828772367940812165423450960049728963321928447327969625499442534201072462749335121747533170295111464580189192)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [74445287366438788073227895163492443658,69791042022270743177541075179040613900,508027794302522,1980944667726472660983952549436,3206688293241660992,141579009281397310641899062450952775237,88862860965,601696213077912653249058182860118275594913431922321074,2446452440215818051571854419635,2020563584686955345891461146295,203123447143657589485971130,246649499088395080793564861,2367224269879125369826830526149,2446452440215818088959276295878,2446458484549317859571072050889,991001291724563714570949831918344130963248,238183772210709203681158961,238184510080472146426079027,120971837368721156563854727573204543295,2961280731619646329477166081858,16227878910979654500438817869276998,1951173652671187286876158666573,991013919715171032350799790336557321463680,8118282581808356621601373419174848092434507651,8118369696753068981164849736695999679088994250,9679607006162291366299681565267363886853695444,67797605765930421348157676789390551005,88861812702,8921370778381612030473828729626762018472241128,12264579700959091173029055242764871658379668455353943990037186444242151241398953879551]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2932986808088094020958058101431037071926923500431343656992751531694671266782320022419944159122974269548952642063718289587377256115736871949663720090535353634708107174894816343570954235061961814486042544574081770100804826656757873652614257413825904192747927981554755817004280023773389860830475330823718132296470823392231974247258807475659288681970548344444964495056772098101490134709817683210346748573936914730460658420001686038936011480283428010805532684108120223309968326571067788883666601850782712262248657088590584901591638047620104461478136101458298695493614427642254204465865088129157674780475603472477062143912077089103027745032693229685133866461554946361690653536997662290304767406579694746262982772375077452915747754572934134291009456356313943629654939369206881218132127084655734292588584045815455058830387848955226837340046036236899975502326448285795603231512312631494280333089329001335096567796846111902659019763791233444652923359048973935069332277362206352023152967918401838804821511012444828159172760043152777831759560878639663771561909519975047977066600703035561741049361865235770956837550238849884020252855317898172532722801810553910090650999751538325876312345945292307782075485534610247938700210947198342962533375251260809740089678124989625198081799816780550040664051023417357188105727200094699965205267664066728373177859216161285039982621341510946065995683809140339775419557968718432890520556470939926599660632167740877238842968360125974597082110850489314160890370295324351180463611607264016533259815731625661080221829257551798718337189282639048783415321021064231812833921042816012480901692612469243720398095116085425223027473993649136921956826358598619658250599561118441723317283501289330471785013608912615338629607505470353614234686697429638807850953183194792653159344005478194628732628105299384706930700885918143635207965769490983778535931022363223447428781033502342094800568774470206197251155690512544590008260419030525099441565296349641981949767178539704529653028405568219806249267887797768091015438577364738923728232162467796318406552999211239149202386088047718690676095338350128474360704586485030160533328505384546101551239297850088818993070498357036955881832945746990013846388996011163206268441255432916669385265639417204366753310498076863286414371440817893105429151531479683813958440026281316557015601633972559092974735921721900406461441254884755149200869954769968691476078582288297415664381343705651741385274199827004586711203272256651990296327343951148104462177460085853902505833193368494882367824529001020807945857766845862061266001762202764117718708595660180074034508451399894631721454419932615596345759480952470070435122019308319933458041993187047393036467244379102876216205784093988195335431906331065680996134169518588909466081489069713909577520357161929290842568443934113127779618329405365948157)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1056356776093243526482323894586938698639423,104970299633,3238588973006864181585641023734,2367140848684296909324392048964,16102439382782965874954212630538979081822873936,2258255326671172860003532024145,3565394265407101325135066704245,26449272389840482984091314104248694,3822886994239327986807673792990,1802620848547237330091247839718,23965573109961332189941630584639997996041785198142929314182075858410416639]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6287798356181911444456239047002924301428481788050767374147582832967705224237870076854353762571281931084820164364268491209937048550049057994367536112794596710149551020537715677794127299851694005578039079568728413688457112981082307397053048863042510250142373391147685377306599169685022943872004818278360031823186711343563154183092266534549707860798975352360113832883327406236007708514619899085338132651339809026302368189436110908878719455983536795163895268158775791200102671373961555739723782824165134383445916095279745664016673491220009137131059931182410274562924466752449129189415918077494328419354173622739176735658017806955360675185040915003305434383451452754527945197554352920020249622259587036632376557696191152861578892212612016741140757396303743989957819961389327775833399334041231502528571870788139748693885942137350696983728287049419283157151006991708926813108951604165734665464748019842346448665328390792280415165764807058165578318304662423898318972649602551983459149167283140886671135091303656700647558823705740788790082605479430925370031786502657772877298624438953050013444567562776918507859662400052307872712737150596925809123573569196536863218266051765894291598934905493890282384331185864936305778463446650794084025253151529071618138845439882552816107068017776948200029097963028765086389130679951436582403786749009699618930815771454348008557826963326233292675563280535899123002776060304648314876302077627756888084186418163036960131125049357426498415845539499251778596861654766662713030764939095300738663562638680938715676952402862847525833338658734275491979898071372656773197623694214901064859397752170197393734656446440854228407890014058482188083922898540497683135175241139059074872094719671487825337899122437447968018282359203861142314812545981100357914590586550573024415902821302299903970232163270766835516022657365053025252035978786053956824638355858709495390769619248916600321847741327347427324251826056658421533978595989412912947287900096449798982464226577615181913433957982909678979058561168016566630953190820892647541933102898289382174037641488386420091659613849087345200909888281163005127508308425020442763716845287463400865359342770391860462436296246300013286083948817031560202391368128652754183845977746515230264961816409624009824141638209126766807379215847391781217376599089819070613234706645100258601037751478360666855858196520620875295442382222782911148678430198055538359678873078475341262042644970913866629232045570931782911726222811128932517338213856848421559870390029243712286604013651216650633731701123655398488879887416485981729800590274556156185838225952672861731707919330993920466858529844580891933708464152957298967949158334981696948062351088686469403450710200024384436000471080208155412895769470291698361567083328097797517875128)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [235767396311010240947759625,3575291737255057282084552977010,105504942709,80271878774,2396940883273500933516998814379,20041387907849553199985187104041644,109263891117,8118386040940829710669051243941810167861488507,238187018351092676570622845,8965890581735183680263224334214512621168110496,4781930902069454361025882335409244571213912969951989738438,598691364239689353016677253583822051164180011260586978,4757410974877815422250135350534422067323431449045420747775]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 379468434290555737789631359696609337477782203531249227857166039468170244785927786756269621459574727289143517949810187259601354666351528291436891505908168584433665391805252872728062056140062041705802565242086670947770409676699124362346908727338010934381308587412625347267960562702626468999918094215911967356914506879066400369689383902085445736924758620746921133867276360865427690969179295898954704215944230783550264007503356881686361952375483417736082347261806719180877695767389617640183751902928209683859897094950906434223475372380495084147860432325768601163268544395355841856015872182505274626087336329953844941934793360801426687699276425499487616471870179670632595304933460620131224368569551498305276976136876726616508442641000068326301151874276785296501223249467500908951480128404613404815049602000966813776047618117434412546962637691390665948323245775306981945457374015197526971894961994527958652297319754502783556782148805716160688283184551427658984706950019439712326917427160289214789820264850844673779119182423170346916403915136784401558706221794281704130021090860348514918710694555101599509222646024012959041915942069927051348534433011504876320669430623581661588960141789845344371324402967180178490183554713682870758571909730369040512712020091261404877197374145532447792869195411839483442544464769956174704119569802846631899690982166565215497810042103898194788203292735759212014657311983803560104160889472727070846873118180549626080519734838335977006002071456126670450329196239336812153581440947160745334466099749101790423104427197147798443795642756709341869054567710404073426337614664380586953087649097622953610871925218608924066439921614075718819077807074219217818458594294720784632967576698302564801337148015037320726963959127625321333075473186999588879247892809472144201859047546923061348156052762204659748047258473636300142753002246823238081840585745044436802371144222350618595634969163493888070590279746486285455887691077816724557516613911638665734660431266603058856666885700285527321955857480653604396008064286715841553293890804072166176479134387308908803122286996625570864742037179814035393221604159956287054941926267807016132496429735863303155062993752196468829131188822582264745535474501019692247452444691030240877712226471401961720945685267832129861378588393867003496005727057948480096059415062565121740035278575787208590792574563286694617152391579930228121190008456099706526902886675666837603190351550892104139276553051834625873662191409123054852843297375551401153357919299014667109235550974386037377438598372532184120181115099417985768390816440813268183585524191118999805444330595800317135649117636410594087352793464231704804874361174862236711406300771524869211837238076833151203181445616414950452826057675458834972656921447576666696074087259660703395091261553038606788)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [991011925873177365865588609871295763983413,298631538930970957227174966,234552418391893227044318263,609855794268313996819993442015708583177272,2149304513069284448745956092988,24352242315251202370621,647972071904853103229900819618457462058049,43978389052778664537154,70455412641155103647765980082675723331,16633527038966778841895925552884810,467872003083015801613331532,133603397472060951423561101649300925528,109263957081,4030856089858864362083179506778,8276025394115401534195717943569504,202051742443376804695893238683020045409,220049294602658404259015811,1960147406843655280451436709235893497769093,482169396789523687564913117202572705976507862788049988581152992560,319264445614724292681377274062473341646950451279428507961425145168,544815664007350946017205288513875599215074648217103798,480526303448477405439532321523378452704589645752632621560857374141,4995938666646028311470615068642697745610714558,601690730974901698530560785621446111066495091093286335,288958656688560221032263124,1274170061470987930426660316492701957762520,21425474285477300881982651278257039382206663155161606898181214910955007487]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 23327317906968951597068586799431437115100849186485096419463152005652088337941740490808609812049051731783773685964845020714718956705967629465664912522073451572880115408180805351145729500943202822632565868280291936864562824052991327266472662112250036470845489064873546511317073679453847137726008917774620796760066295765647866655636793406970600765529904524196167785059909700172103495246360403864095883006076995654242883368957037985514491797111658878392301877285224576097133224374336274871881577726547984078373351023039248188038239617932329001280055821888103322397840527020652889639227919359429852456822594807943694863944105127666706334953754064739232361097644821532199507208894717871890940737088090913964662657608734350775416800155484760236985022727731631004304484581612215006139971448584859999346882725332198593383644537921979455393325769705053402733971443513158663290483656854825381687226052661315859674219005358274734851272423141619792197095368896988535160909178318272449664385677945062331832833311892075179083171564093712942706991639670807710012531721142790104155145258883051957502420252376210654654219929729154626823929649193102797486119549755902557785645653021200550893546475876825793612323871392726405100705704211349117690998638239314881715881865037623216306309696113482045872765827184589557568175962452352872894198667827091065453652434101936953349898473242408456699928068273719505436048815326724219968181375747303604918804726188400837994943409951109797767415002927673105334722319100664015771040302898190395076921535918082800979370648994177497356581618879453561428003678609774914833826377165692830123737903336760626425455385845014173537377042339745256064350715691534493522553762483875554768808823689180020532974489913251190061082623893715698700997206423053946053054233373240004254217801840666192142945999940148142744455480951713996793224662918361697159218251172915514173937066713164899283773461864255055387176532113446467199803991133259532050075942447056279382251045719995312887535374571462554386716038032822643130229901964761368922162244437476140233803146490290707472490682291166522490188189887256667383975675455211935437326422622624532839185522953810000527321883409841062797998430943345464116021269752563252111470659039655348692477623826820427251710465331403246865465186790223244113736548662123810377645289839971897957988400054786413315053026875959250288364682690439797580198659807854313190920719533513472608448924912455962643311756028639101788255272812826406699445208507483629176231410889272967572769663351761563093127579982712175815843375008996356345109801970045841032119684559507851432984795445083375887211352628891248439615458991896565509455417597930461999392322106050157361033736083843174640921275451647741455958142870518432621584530289066362277615615266740270461444164252907772478028504530091290093)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [252695014585063440941035051,290177471098002231313247830,2134320797911581731689874573277234311933546,8118282581808356671180635225066966793432084086,65085748203461425633360754059113372737525072805848834126655095,2307782599648928689904576245468,482171808005759699000414900432219304231493615893533781739069189862,58657996026420714472443840595536635119092181584159131507896057,544808721696145881909916495452316033604617071881629535,18905186674715212826199315438645094,46807710805151464002212542740511327528230936912755301330464634,1155436531570104356872884400310360255702052121914453892,5100689968723374266498488822851681278969194463109233258495]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 13437062586385642617624482269989966957365557868046900389459067689858219435627999792369036835431353434532271953075072175478251238788094279998284528771727911942209853653031502675786524140488950536089829138937750303370348634891220044002959641296981225625789993667724350515817385062334596614097026230345206823055309243295478157203155104146454716575617036248882233131741089956791165924281232838684077478172025580827960634858816827432870397163076574770036402739571599243090424629806443354338706976739224437721904866976583325224529756155792714620009278104761722471105291107926013293456538614490867715932942810530546702083922695320735744387876986320910061727024057326237681899829566908798190688935096896261905398361294665277494109025961051948402610974645264590452615191221741395796113526008873485732549222959715527067898877466949533727656326211095943458492621794349537413722148497718845263582281335167311318763127885373095164250223055636382741074622989532595903316791324824411143219477257603182773361445581420136691576081146551191455994794550929950536365516892110589523637538067722060251850484157024814334774078040289167230325033022497532322968936269595062197392726106988194696081333865660898986846443205263206986003407838341674633441282173455906525904741440750473626057582002684366942965048187828071993537519103793783514299666471753006949364145108539124849925510442405967185073196340847556065440556195691264483875144758972413726519961956484317947189098387864794959148830380259892412895902030583644091331208275692291984354146707204527764033231930026812439601651686186579161033216237707860749775211926414217541366941013476653235072034083636360457125369654708485190314997616135873950648114882754408692064735577089615634851230712533196911648841726126283853538402035285190440937833813403420206528828848138105510765340548468875742318256625807356350007970671137516363676182660427437409245921805035778616356088293753243359407825517325536713057371920679237644415666377846670921334116229239156314422898107343354217382616477907423706535881773412510064058390110642387698274872302078852755697773399360050989373684244584679602829860924618973358869541025521090123256444523260907726547711716609654906400641077591040853980378726588063671141533507602415852182381490793510458907942717458923970837896462775472663634764604274894185778676131204967191393389856971925521194012980157267214642044097395264190683283535735096411413090159221080712451423688056395724763540944927046486535397453224366914226882029773563818761418855093045143810958314562839462047150531832775824258727801895870264487251615400305214422628992201354767179401258995027585454692839248601781721418345602882439454665307624133800282221021042798538814969409113668786169320146230911502869397270381886306875344367670184739445426389913288749011093771301076)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3206688293778599986,77833615878919871870279069393763521688387701682231,525629641797691,620742834869557687781642854981856970092604,525629642846427,8018702168891196511920359150537410785227152114505201758482,299850058174506587274293524,2307798319817230951899246899483,2307798319817230951899245883676,4341982460720394571,29074608868498182746444,3188849830553432407,288967659726572479690584409,120971837368732045161435389999115153755,4995938666646028311466987848407895711676510556,4463073048134425476946618730464211794353449749819681059168,260537206776316129356674142245756154209,288959394504290975447462243,290177471025944645061783908,40378781482947212832158722920864315994265808003563383484330418,299850058174499982415573427,543223976636852,72517836658154505598944241710898357518599753516979724124107203,239273453551752457107313677977481654726,23982717071574012716483124317940441050619555344776031854684257658805592371835171254783]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 9579322532061909883076795835206756524310701808393374121476046760257170720581560331203884051314610701309678683881016263103312028257852431391585873946202935151611797310105398708828169077637429129551329156975938735767231787209599254269863878520586353498704183778565572582801628649483438400223500796509836749569533720597734802349505491201196116652311900714238809180711279799561791905892023196318896050479290834664950019604969221070327924860927226952787397443557005357266418724458376326181735532289663416431143314898265837121800835601433384494311535684254969110276750475324935876185900684604481556658173007190660793045163499726511300076204565561230977308109900356939483837742997277656799086076112060557165705146841529250276359897124316271829387942722164303721779213251979614375241397413311122668757588679695046825047955874121718237531228045296249132250102473595090085233858053069693222743438446719971803935486957635507020387873690023329678425988427867851303523858087227398352319523126841065719925228295833221203573632845881079975308719322479735187059819369156851296245966728398789919885595108133604030615485057693684659595771347661140199164344764976719216414015096316278904782156691175561975356858200181324998154485456936757794280723974939566253817190283167881283248567176208723255732227596708492257110061183570527050678524134653652397425424402465774447990283319564845239282833681765806943969984967136600323510745345363624816750276860976965289996505383471808462501411186729751195758982382667197972010478721086811231260123676694982348902486191591979837780591897079128566610983977654734064892468364298239093494463916622718654455447506721307880166378617554928193723586319106516091111173250227192372184971648884881169392567363712762492009062233398950301905333916416246900904864829811736363978764480592383227881471730394029868009383573904491303589648749815879148510072572904667677907463242904954624941027290772983626596312333612920105011914158067426189562347851202700425396916494033790037986470039889199612000603229893187689005649359394474080471110387937404101396314370751976564584039715102035512236868365875723728326203736803994113629486666360591780604810448990817529888388597034293115850286336277340988251989180378006439759235583003149824487131319677324788133973608609025565182647379680031013844673856845583374483709810939585837640363877846029207365104350100021951360106140528841388860776005001811065714153838912929239921715444072312895787836945130596639390045532318086186442721956557521719120764383731219478819955652740834017936856274234416343133487547171149382933892855549606712594700994706070708289642313776120106279801835150560554846913094870703866644571591650932575070025054869611826228062133605636494622186793401741614873701934650928890393277244082598927235500997397403871678088567361776517545894455829788438347132)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [239269558863598366089446624063407796795,14541033327220176081044045016264631905234956867,158861244975334781503872687420829053519,23690844828339848145218240549892688,13024179701569101190129015382299282037492822756,4866569885182899801549350553547706940888703844068322338636263697101551,164844312875151818735133589492362326769,1155448590475313509323267528250540800118042782177899259,282918602437082549750674172,4929095377534260455419609976114541410909430677977822671687,16057527556863224334791798646782245619073561417,141045078236721695690489368126746421116887559648088,802232139642898867371323986322712885489382614563631963,694485491155014885930994616618583849627501386476827605,34273621754889766567414258296345738153379250536331069878761990823589362261562274018837643920319028677740381484031]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 13157116057996530272031726651324596713817974331311729008826163649065003724294095384500707021610183189893242291024991556114815569064803432453458572469908772884363288181106265473403168305152348290123619252538442397093238829983891891028658846856554882726797634749258819242970686886652646506695449815619399580623797866304519378693728864852535828137023566721948889605534765795823845893212711518289019519041012126541673319958553856916897504617139599973383310224607357577601955863196446152004933175608296889005274996866911612418453064024329283479274943008634275860385687981431311103706650503907362264364427549373202064586423339605921886680654359887035475781404765620475376372961515484000482257739183914673747214154980280965075307614522582890271602453465942278174616262819524050189861966917822233775269908725171874514899594929099409878015362906815305051935206004786326016288954576648649100437867940234049268460046716617217542074023004336072283379326641313260178535639687166282271281605989290221294008632549562271174012048713776000480212401887072403067301288828632778740110888419686178372298676087834944242261758415912108481396752044004254504097178194630212688133142323011162608428389698173178771031608809480408884862450776898669775074268384914155546227617513448365867054495425087433062320295952351826645845987146671938370813613485558529892401440911920201610334625313582441519328216760238384531767307422549753756864919410280325211524103768973555527412020316898093103600791034421274136345127203836798825084579989384991252894315981353020751077075929611703493358183921657696485912267612787835779437876831356817786533113448453868993967229777487955252746574530515266494979908743814419145303473512824092559205099013634461851611012232935825167787404716672252788235469190120289368270488410155803640265811794175294313580475046723957049884900687796411679096502895300949773222530883519725094871774736415702235428258241135750882189240518493036629620666037165484004780322744405212268873581644137533638400239621645267665693694569633983944957725199781519377533588105507850947758417591182077352924014460077925267967715995546211028965051353117859171813714859347228402721619950157619472443034543138241181170850258426118121844096084369276772002180671362659790842841468866960475957886961652840144802150188341040052666164504628550722673350470828006465245836645787512299118486207087984512762918878155429500948484968962912981561576548661215665160816853614852257605057204756999330900611635416841251021140474130182957132998113664340773373223072068878307016547542771755060413569628405910922163952143065099746091228210405469718770010334498039963737650970564081123598669606408871495613023914380081283684308854168629562614910144929935141872299673565931702768803909147540930565566770054317)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [84776060855763470290929913910734720146170274395215,4463073048134425509615721500679523679944568660902747223136,141045613661488166976745129422874235292115451065507,30699075534602453267621,1077615222556534972432580610807759804571742281479238823,119125497391461894631145164083242851954028365198564,36454675853984705754341,3218779513788681003197914428651,598702692349249631347253410953808478624421315848189392,84776373164215517837106089831899792377862421755354,874067868120987407605816500961194544821687090156058075,2654387658459830530014699468253,5257533550725136969258109087950682194507864204976691611605161317152233,29518375677939464025579,239277266496174915761815541922867197424,23082136077851546558442413002135959498967190418541158985609173152685372921,10705642738437930252672207566620916111774365183]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 101745235072927583582767144042252306996750871091879850509212028627077088631905987348991444788164995770850336879104808984417611322084333960477679039358388848273725638729085657967549097203069114715342465198697431705174505679157841452655334598132094662146504198144140568728136500615246730057310400932869075746712287407141927118961073102694248132136945767918804001140648152131542156701475275820469547854174264010264025658334280269222978979192952141102124038075684074645070363692096091044373161754563321127240040896410548075371738283431459282713935911319692866806642200703879717212893054354066107761619729386200104502239057227564620294617561824948214943603654155275116202403034445398647764981489796020753246661992097377612066477323488916795832362062750294760658931234327367498612282020259770638306611879985543005928930581316141651440607452225772680100263842256983379539294041536824166682108887077281056443883909470826307061845224100787631876513523645917710424856438065767842514322669428385774546092500040535484897479474184602074866124646452058009752047632278165962719941827889596892067960709967806466129893723891379965384681323314394657897423513431819761363770894658367787062245910670310713511789371188581680962210736227539299536563357796728948747448425344606688267996343077380984293627734152691709423734246385849332781181809148054876764680090185207437613258072440216955278822875352525601037494573185617114392296853098179078180160625321950418907588269426282946384465466321578462761176008344478302217369911006674191359923998995924755212229826071538560453442371748591764974565692221787740942040423661371457093907307528550041971834202375792351890333429615786418190248783997693353315800209147203435647363308172628124269975812288644443423912628295955860400406783239731437067914355689826681240000294871545929521889231963745495862046260829998184087736959090263495571623115267637368333986304920040221082242331659944796708760061304435561487033944997917403569274160749953838918450487031473805642456336669588393266879945203268510715774375301432136173426238061861650030489756727827216369568730526993806232472179528039099611898198459794221214919085856103544850958981592088480664133777826212907462689569667533717284437392259887645344363465475043392452247100817363151546539752928665495176392426820616527751432231204027212874659928252135691023782159307191706103948126953300664680741949046270670224482568556771103365768827915639846579122918598085365473567241756473044433533826952089507859350737844296538147262894761667183866212778279813696316319686595700220797083615224062672651082036824500770035964006042116742416317282349901656537155045978223413512754170669421406672799171847244202299059195924029998390455909990469760072933679290696754099808749492376482075021567238323199937550534933028071094733462550092081)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [84775213345778158066225304322230453724808676390507,594063706687365698431317206243616569932703105965371379228059547244,29960647259322869429869,6571939582290656236066453809821553695575051478660104500855,84775213351222675936960319737644447443716967774033,2446458485435211935071866533715,7209574471677083503715867259237516796384902672517004769122,5689246090513831381770400686174605377788245973577945855889,393318378829778079267321351910994020065642370698353791283675805594,3837500113726027676,216228623758903868962595208319182257277323710627907955045068170934580194850797,290177471025944637277059054,1600847780747612551633114220447398058244087,74445774203715785041210160931260315645,249068237216423495144781823]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 70316692656687937057471464946808588980009345759545914770416390125054684056238947817893050708641598201449235093264695386614740413461924315345243495577689862496535719868621599889618221054314276519182593638816827993755807815540204231908797298826611927328396297672797819800439202015732543717174142783253182237458599749606518286616190546828736391498797854964802141648213165945530898838753471055993529096882114853781920174473487019884186456081311400282777071492042010326023363264447309158628494828699065429911851940776672309877874359429911992137074834490796157151675352603331265569034760175359678282911144002721737997188032164933359431584470619256008651686213087446934672233993547580806963522532746929841214250955564098450649930468173744895533634222008743774091184177445780542435763662012664626771915302057378614883393883974034860892514163579252284632814154196283845653243405035416314691804321042744339474948697327558153419614587214669369187625693090061050996644524267767271161290137370159780903293649443002678402785692366457002269532960082377183230788538106017649783352701637590536829941631210540534622279698918825210090773532133575780026667504667366184941370106946353272174080162339826570921083031000821299366291709094649900652003463326334174913977849631719157334210533082883066720676975902965565547440827460459123420178099457776308882845083544259608260216061204148252299924220461143626831644189569077890005082020148615427100797281753316811277814447357338788520241426882861678450178072042011052745352633735575548234396524133992978784799634305273152653098869199844688969824487006204959240739304734246018493154800219156112122444191320752969026685344052970523181655801355389771975137835867303682076414423632030918411311544963366183034830674073153682340087417169339050118407348681216804883463404361543808935776185898833760897896895337167279415260001152151257882958052800519939227633935006762318003368045695073162450099119157333012384287227430106179872224677333782191770980057368576824246862783667703542028867748177669774652253033720828388785402275330394412529897993932101184905560606716537485434026847527759887003929479385567157172117430971381489163680238639281395483575664519160619537865484298021987869401309060869731993614670210485318715842602551201386734508788367083551964235939271891545143188324352747027541960403839452952448485159417685916659490615615314146450653684322266028581594485508067131049083970241466821750209951504920327289610863572777101546341425856307347905093800213138631236949341006746563810188568636902198250153290357291041893884214609049635601187026198187795547524117545855820183441889681270505506320370808646124117767584365262956899246489938591000000770957853596319343700139912082620826271469240664655071827279279179388)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [77539665216935855743318012474528310178304285542262254887843846,13114139568054844349733741322330134376143370252,216228623758903868962595208319182257277323710627907955045068170934580194850894,10348536773409933750968827723209204539557689680,36561494410317213819373480930627904269181180298476126829197673,394969105494234735586099896863933919760427883151856311820521748853,2101704867669137846978218495288962510436734,10348640241182064244498280210452644928808302975,5689246090513474569847224196184509587150925222811970058674,3260999799672682975,19916691857111419306545034416362797752991118936771945943538672598091240637406493690872170425766096892899075472963210301585919]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 324370333716166771245384749596020245609165263240780023839906402400520671525776938723563184886999177736610466862985607312293557751050852833518424267730254494583513552908016778253908960952768988281472224177139265686746188586044958984445864999202974461609867683505979163526081270470489438159628074962763545967740587320680328634039311883734005739274533250785045008809919441689668023805926010208362213254263163086802413299718947969158091545762830558082838193532313751602043842704689481363821082015378962219085992258052430236832034281683503947626388568919974000031526215135277892083543403679145215691747883586640239450706407042478739324504663831219387019527730012733854752998752326237492309539091040560430791330367912911458203547553832250991354402404190883784190304596959712086897980773362552500957515606381542330044783844400797181383386160030633854869809415771722234962221225496806385396522993963979436186194001031665396335574296181242657422094142994887209590742854016473924844453175394248765121420783402346121627958891645329064464080926896346565225675849906306388794175029744148766254062820262650229943291890572219327251769272593514891933820878028173601654785878524134193913884794677701250085458825564089481029189825823347469904593550525358450621791045336048765691982360563086555159915184482114287077714163319193948285475194796341612358185754132820275117724633910806970678601240511638734456490780716210839831454236526228612711588273108085973816734940326603936681774260120501687586315750922463657130316582880376640967967500099456037211057692448241500098672118610856622248728969420592278828995240033191717810306497202790059494125309298964502489878899334092534187028912214138837019619930948574816613374699254055164771897036636153433851192141043239065498421168756902645369307794285847456157039329300349169157045591439249929221856680128596156357285077914690001543047273223989102897596446717547912582648672686033151534764474254431270608669610088589479227333647456632152167431748433399631392233557874938917948903668723256497699509389951953451533189832056264253773255500198874194519909191229637013980011259048091999475136568268995812800377003319987514187184337710401143677838249857881945195635674667576170177009446969614390927001279668411246006239256096219901938914703545675535685211446784369778497199406719619709410606506680931233054096635451234609562197013136882150639518656908408303926159580622154733677175273217401343475303879955787526889063033727087013048469211699883619604910532197024535324826259887196782412851437756510843366259058669398136590490895382586914057564185443319918564416209908598187941832753706877266934893990493430148505656552953379695025270235442703107591544075464602658654169087352684810295522412115182751352)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [191981341042236836327204300361344689856029140990798476033479572599826948378113074901760577,288963674797513595832056679,533191488971388822291726299488703659418988628388558874391307795309,1263249117847892303584765749091347066272713,969848839425105461253213507109429275025820415007570891,1218280733745161662901148669713873927839014452392803277,18986375760852204857925516923222991,991013255101173145945019284592980394523603,85142729958804749295426980754755735142201118833624,20041387907849553199985180930030554,40378781482947212832158721589039934095594978132190324217887741,3228797885154772342164125072382,264782796933714012697082879]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 179978201875287872142316708666510221899562551569779367133936537860682507493680268485412811808649294371850829210414572666441951017736364704435888158108024844459905016725460254059160544075801301571260381885475802834361650163219590800617048528114868773044381989796051793408777939791764367239473405530898555149059844926609067175585756803327919921407752136063136504918261771691323315103377921421451756657156497248683985951110676737515821905520654232611676193209635497346927990955299766656322178585477726215579296618381017737761767604270424049049310888523496045607580455609563931697308197072696524080845340462504222667360630036023710908184903037358949181983087061651656421603664928491444101268417618946284938437809165321688289210780636390688405336202776827674588390073636207733748700914167869044084294374594696430329596709436271708737530768720656810851223172341401782461608049496774953821954072738779918052070302918307354041170219939816796240632478112010380323073429234080344916935133986085902739618883745330671736347093715501835854966390723815047162586994266045995026573012884413617364109858689189799794110250819215138008721659728362409648288583047688648275074595258445072136691129512298283271678865225093394215271000592378072260484248513177969419409142453658294227225696771928505587574826937983557669035788963524846509057857157161737704035893678410578245056048406728580483275720964458632981490955804882216199137952032798401730492139819476620968243905828774530087520853572513865025621886829436524761776650861418933575132640500390278696873170919177715483088848537755981087495975059505402607590269441655366499204908561661234459664071045833644723230268090404930438736689573811997130161039465706001921608793270095250831326049389015165910682529474538843045919717173801086280466934831693854706580559949163232857552143154416643881438183578210120703346169169936721705955611385799368238500688659411990384290310148007783232266957956377960676016736673801914999139253317137723878982580220729969016689537260761217553946364879488068695518057371381062104122910549051123439709746276918547866550139970669694042841894906235624449480696053376666465146757263432598626249464165425424810754716708580044889275923875030548565725004292333619975332470195862007169531363157995658572519098813889112086094407433913127922100646975188803882340444455503116087693519158191111840317632903948886521719062816300954411498526733677969623507568871098234738027321253729872164813419173050116353751178157428785538111529240671708435895754193209810320659901805527748078399045395499341478631832291340299269274935567393419857118690248575060558996175584976796207861597560436890012200421052010868395473770994085638616496004517145884351351187301655543648261102188253052253476860180263367439593743481609413)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [87788207117,1285061751449510255869698384831250851773458,76006203423788759778694681985977870207924235156750,73780429791458155273515108783303638291,73780754310006977848903078885227576599,76006203510903704815533162068398673770019054697944,308312834347990729443196379,3268289861362420637652148993500,393322396861488638343047921133859491462678600262201197964486262261,2505109411956810628284615293105021937687980165350672239289095855314751195134967295]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1484472258313486710019608710316231819102090388689374826433277131896717836733570974524634699381021941183361405028458011840296460319217301620199603313455346035386931371088645472939391514525340785374620609085185393787276707660326854782666745147419861498994718133167633386396907653620754900319187228790597594372909561517564088450144115782297089723474993354472183294279274402869684882783264652401066867168788957469914236851343364932816457703102524694304812371847323741854567464029713981872715016259700117085032128578418122803063587931118609894982919315434356976816729615074737649398005653208694904104883547877637042591631757402982154756995804731107087545790555735096998113090910946310355707446002790473879821226079301279116121388147061212406330078788443749622826311877082604196312081940282069802373039899327711775627301457801244264543657137941826449843762990107364866810628932446966741595197562954618890392857539340181396156206383814945235623792882227826033325882663786555828767343513533088899210616077743900388504751048563302695855802193523421133118921329460900469108283392000005378278564849130986568277046669509328711383961888023101477378699661189704996229650447635507200575049963312979813974522109231863110956226910272361889976386529271890745322200265048536890256331166685375466235876468975220694072505328675041859099448192002861001471128704068364619654539085806106131585002719682065392348237125880638069528880279025832707550130818265103544397462161035519480856030273558492958974939001812115880418277684597065127857918221610269244832035132277434363104192693495259977640336395239278119326674993636282038081520586340723926866217513209323194288888508425933856890825800480942547172919622248259151163549453003398597283251552036442165174406708407501825889782437275634804796759834462829950754439133604237745624318083066926375221405386003365868843291568238402309459928684309203492717164145502410379913749842379235114324841400679681508574047730460024075914743306302028043435445778114532190480778857476695318579125692578820786341689277108431351321643103606894032270150198077998293760606329940294900912243064289271510484407477657902808629969187188827393860912013176766545946798875361845006329859516061103880179047058621735440514586837527967048194324768347112347945431468899277226865604641657491761837822239125151617390886409363687591997022639036653247653336210434729552931169782678301383774002445092698993248632118763945634877746884749532396706752942417742284623039791758187805925128680669712703235571994846504542449848602234941476159663902433387297879543284931183309316720773734475208189010171420120745367032529700356637082055702325222434342415691892120279279613932769589604466586908776110771515851267988581897702650857829618550733896026568)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [288967659726592277073903227,256560476666736677325478653247989464775,991001291724613293827738605965763339108114,154873723306696127285232268221658316582,991013255101173145945019284592980394524509,85142729844464555394216782391852496066034895306593,8118429599077637584464911923018186648963268472,118389750906384944000636414442069003197894200049535,275665195561770093664944000,2258244445452181419596343328642,9278101021825366381056925248773443138143928300,105816031076330803270342468694233462975620133247154498612671024895595043433916963954576375399047118847]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 60014009357951396724160724849289767670386375001359467648601754259037905315538183163886932538531626606985919317054801360943161479511553638087692185171795322286716878670864968598786041592690287324300540349242156525081003542006292064176331024621163994468878833471760622944949902919155936605046451953909190813663793289033713747947842574197932686496895739987020248242312990848894111832853569369337063570376289675985931785614414152515537205020947754247179941366148433662597501113722184922331415122462373499401696433661108513595089759611652433240322010657323603762265514508458007505411084273042489441519457112646506149346216096851760278554648099720464190787948879837408575787040646840417995615443102657042174047020736986461962131667572615232065835188077097651802670477946666728048500309311604119178867591267655947072988162408250023826715270595662998780016334852814742743862421783649949541636784924635305319361769199247017937653737880370794674964453124700615285750710243573645584846719683571183807776949157658614035460376052182765995014759410470265448682489769645000798427642917995183628405298143646252357879144688139263851007843022668244237441166294119077362457328875735351403175993582973222982682614793400848865864443987145994417517551427215821523350850054792882312933994380625853282804790830795242308655254044943368560722999449345698784049648975829433473996057263372762641744265345143026830495352396837461461897093775126275633832295043038414346747200272303349209423023507727781791165072549946597377176502441564911988770306935753113495715770503271145449712132318582331809709432608073470900516260999299388952027740004710802948440902828335887146946311102259276349290699722463879141792523559605489209421288721635937837874544971969459571208973937500293074562357233273231255567397930685593011720180387238950917848942906247410528976773258878576424114208616095040986186563793178422103011616937178692638267026511838894831234022924789741751589070612608550871330507594213636834647384834678745330547636343050725005787170226202401997161805653768411270573493684284940989792054022486049744942403705169421482065893815794017576629089513779238980371144062485842100117651801400485476014342450984463671718394736254138087316797831429181258781031332765241307235366925685619373472290619280479048641833663296402039634937904300850417458975406800812789626776091193469189081944474322173032861644632075974559513430136185986759395548431010289250719318140386644001365272094389283808795927110693583649882441999153614026045941464129361933465531651178851547533569341138979111516669188988483575614069562958611235892569953032982435224319507791962509611830984968280376882020294606936470188462298022885220120621436036676993052052874614416096830556914094831578854742350045692068107905649249621676)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [19554501074556532290863030562078768,120971837368727208719206304623465349233,1246927531182238410243158473954270625939570,991001291724613293832608726545207755554944,83314916128390298102100183169168172598569768239332,544808721696096859976725606695999423904849119655837930,66506175275644007091936560900072232392830552129823,4463073048134425553171864466747813887457224993044211188000,106697737807737720655006891045360470386532726358305,106697737807737720655006900716767027303566124007714,96467226346421400227303793809481796083052240388387,11775784466115893582434542781503700484086776100,11775784466115893582395857155276032350496178469,11775784466115893582434545142759008310919479590,11775784466115893582434545142686941918909382951,94274973890425045849938838184376423773442679193896,11954190427704138567532979195031488119022371113,11954190427704138567571667182586521672409858346,97928727983752303145547097559748785540381423255851,118389750906384944000636418068846462142937867764012,118389750906384944000636408397439905225904470114605,106697737807737720655006900717357323113924829659438,106697737807737720654531522070274884360971462656303,11954190427704138567571667182442397687435575600,544808721696096869283269084706371420374031502009385265,118389750906384944000636418069436757953296573415730,118389750906384944000477952072411376550717382213939,874088695991331914877010310641405463675154302180540724,685499082070267016922625469943150833411434132076511577,589722495538669898366350849659497519825779142785778015,2367224274601942263196746629476,393322596968569502993381044439553910107594071935231864368246833514,398961902550824314258932077,3704061686203349586943040766318,14719733314043278892665148571505766787405136314,375217025230171790532508614405533050329154379362004941112707924465,1095626405054540889136514708705558143295503984024109567]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 82539890655121636338272502012848934169102261730272175195861724038756576761863584718055583384082293122746634136541332651164461942669202763816302944373282390845552412513508172947423558908772059447614045702883144431393248438676569529990410025533272402495740982245785616683846570979340749415553789209400897273443681240725508074758478865875789043872378030801864059316971652766953183610174757038065710170756466774629346144960476269174674465143975591295964667964955463970909294190106811098017627335635628327689952452042879371660980931381864877558736681577779980304127656093134592814254421708481784227166621009036401519192910098401665346273993114817797586536781380561234370155148210418431855089559468355881878512277491944974499238184070358092712072280772696151094985764208622096101416737612305150935026842489062236392284659573241487300519704698631648149361410957616756673464834005504733216180787322312984587118931312839225237531139150798865553985896778456087927186329260464706048879412761367750947506953729629295273293853817638105173944872721729767611056337120583448842353676665515942409392204658058510866297462663290923720861191975988850350688164047364133607650120689049959175859289457683833476506118097879785747392069867800568570923850891791004208983287288715429722069301522877409164684051817394349940393148306808229728375086572797704393858398792337295183742975467242697913502853412836579432234652177910178129328391615609338975864688113792273800678345257986348816285712375168561376528253355745143072045443036896918999213415340832741837024494084534647569610551879538545044378642978640957315779461698361026631123428437700559233753465271685243276284050394357100980075304216650654469006506439029243960848106807383812333143583315686029755748763416185724700554992094143438995439391687972825069168288446035100815668186221061510120938868654649769490768716574173931552997638729051586664987746927123079285576866858329366260488296369288621140405587932210745414492083905845751811692138583743771469329313552439274929019100260059434092278887251415799645391130755673181039309531510987507707552510743397125441042325931402925407614748006018583266051562072333362305256167639909316100075303546641589198279750324956391878434720055197989480812965216770620989915338706860578054451021400870421257679715314820359369460794691797308557020127496513587417555803013125627716072816745525221967294284958083626964443129676211649817308488465486037015171816857167798295636096692073488362393287855584576545998454779302848857004696907668881720321072779023789380214301597464282427365119319813837420357203409096884212301087839161522451204592698314685960013731182308272328940404054469215276548059380679888004255813203371668913731376702455395607732410334177711125128986685199014058468565695536256636555936720400960240667601721135264021651957132528024983579868049856335830535892139827225)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [286546265808071318334227054,156867889581239044610695030744224711279,282914322089616595336217243,154205214581041540964937154856764326559,154871289387821034456013079233452720808,141045078198529645242667043991957550738930003165873,9006400127072235997027843235332789,13114079655758793593542636891650184420988633784,609853796125914654684709537496210761532090,59060564215059693084846498653744544729247606949741963789222796,2911778842984184506757499011981,8118282581808032122916407591187575834298303419,2446451223467497819668452918210,10214732302218750012119613412996847021148619730,8118282581808032122916410837814532807179387871,27499806502632751001546342640470496820689088565753959837265058509571507199]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 91171587333838910337128133301609779765972319195264386169383355472463608455469056853466492332846874642685099933307052337610320757262258384687301449909681600293448067281120105932469108653110416922504871686271903131437863764313758840118334321855998173959119374604402201935003742771305068079228056922415750990312607197526727858092231143172327628846450768482816694362940194719487923421025396535667308852182619227618652529400212160633014389598594023482735710702523439928983722160008859164846202140382000065427230858555278066265711322259382013250883042588188507844734013510545170353504384483796708764330973489007179215818779074759308178854828072166683701131999892196555397633741530228394857055170442192737352646721589330089139902770667246772812381395618470497400666008485693688069371283888807648283930876438400817642233310229940567808314711260110957921348584368521912912472672493798818994625614924933484480397744250619779059824984665149035100685648138260781936307233448159799013521318618288718083670515740345432757269373412244082592432163648755579284897938887313319758534902825428756688171330834581980152125859946333685905625158689828286895831089935061337551109859597137801592933144148709401697345400069296920319405103099344297098681324431381190021042062811946250366710813630355993036729565374306542433103669433978102824746816942531506638448730290769313333904175721072082135585249090942888392030690566607418040457781234615047384787831819610736340064155059093435045387160815383153285209426560973807246827716960773561511125317019991398302447781635947240329732969235499047571553943149588114296403826597989629777920200799079123287197572564629872846509198165954064382315841317521906117803907228491015476526610486356829869911277924916453580242757328828835792848350092796233169913434179121766167409156507222405197458221859544540033712127294729103422165243024103582005005300831405395701956493894521064281354447620286903725784767402106415970792633185422279471113703447903693337244435669020080664158717653167911676336295979302579679814473597091626200311495690612411935838722828265474905527579536306805015556979709351167752411078831262579731676482740103708219094113107272502850521977175740778677007628039722374769942081223189330324073362351357078486751383735384489701568962605548672138422089264332752539487610490431087647072388143325594987221545199238729108473673418529611208707459304614025978246011493089641379242673359997093541802545952281796053384113106127786154226630264997145672588839581566113236415449838786124792358573496255125095988955975804921407772091418701646110442852652067491103899956022771921551432479815726147968663945906498276876385846440054244913587481803722176615932071658957721546747862325919074814570609379550079275701997227254021011125014616777259522844775710643092)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [23853213107970162070365619144967313,18905186692849247370118784086066322,3639152611705472196,18905186668670731338125165897860436,14767069991299708095535864244356472,2258264998077729678079272568186,2317676449442260668992180274556,46807735325074635842370397581530146869502963796533870187791759,165507790830278349758188129514035594647,18499538442743052019320236127077798,47811507560562538844684655917145727590618563707529326712341936,5713825888851775757667608009937912117020380069157000463838,304170613886591438519091508932483539347216312282219642432581274593313574638761521111464910127884119930878274774025727]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 267678375044661872623124192397962242059045340372540100140993802429697874703367893779536927554340630867194672203717785445397740004123951819905275374507313165198216431866843021591246121127249892847431379244902003031452400440526812280300369914872236451891879492173422398126590930802975614406883819739249308240333659559843626449003607148749004605582400880693998331663057349520830715532635185344941054339870011409337232447791943626543714713764567701113025745633387115508832173678168291533755598977641735856892287427875224052408224153249723589661623400950809846610288453528257384290157664354099518317366024297631563105659385340042833350125629254619628758664526684867248547817541954727020015501083254588066677568328644939558863632216786906188149213254881044429254640866634560641294148376056639925448824415086548900424860333011407366333007278290985343700736993901281002365223724265698119007306753488039308020806526546941475444126844143271668273776817492033372922022902293057042039161518954250632317184061991408490685131664361470949363759269904357455902143936446024642146887114252866327370779404041495788804560595120621697224343988833413687367598587973280345707559846406110132924099357038546133288845370618765007565298358051566705237738982325838048533511149524877521081524335125884155310547890844704067648770985265746426725114239968915420110880645195452385680583898493714642071977748095532186239924048127840440860281783551953639610178577980612116923096583274529748531039690026974565341413553392780574879783976695212214899628696595614769060263579038867923755278864532497075605380365062432527784019197790519051629968822228443607550127556512235823777365149825691471213375506024286084245667121203956842934819476313992282335501628718032768753696274720957115082343280313096612233150611447033558797020180512163627753045013608482228546532818047853004166426936200178580499985905889058074825826169168279091428780689627051319629320002171598214848686087846759644345389396346890333846606017357029367358841544030127798008398441205578202689321058720514909112911601827279588253347525306662543666082895623714629766185536102230544571051952132501749980176450935038809630410354201328557579755431768197327043002877794039776138899091938132051549391954077426769166908316853425107644863703740083048962073369883144519691143923961580021635765705588756689051773745171098086252565646244328749449586263950900990113384697632660954555323900854394726540725156788963280498756602888715681520370493481969639163243444001208460291368537959379441199090055357935810475496507388521667695170682849572329396231672607969659772889815866910570616328821529305406999115622015626689529070702067965349958453312360674375754887595438557232510933817865785807020035879051955537326558714951230591492471402005219360655951703050480241974510384315037610308363559075287233760728661)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [78660290205,4463073048134425449704088360386980373878855180005853578913,85141391663618426949792291778136624492414138599167,299848877636953254110971649,8921289080703973850101074566673178557021701898,212793525679316638881793804,1600843122769691009142176148514191517632273,16089572242709679146415270342226513577122433217294349725708638775991241175630082492206,409780053831667160588517586521601537670931742204351476838970181545,480534137271464124854657113480566895682661755313074394492184315831,232887872641425595794006042652730990424310752801134880415842246536218386697830308927537212422723463853977921222531784552699086847]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 840693164915598576323909163510340261451463430592086038152804776749886931888499134934589511188438459740410221749333284940116838279416819131893671325086022140292218669644996318267598694149305659113939380340695564980192389559445268868061025467598452146532054316716510456658750255735156273104889117136502370503936579915007834740781164310204544445800662809436354263506994369844890963483163266069784535712132662390604446396054673263422106312956821023767816356862005309131126744368792132655499822824472325637255469260023341994827894995023262935661976105945008438902289863177155327177878668141579178703030708724869052149546573576630053124465227717183390160940294084928071121254314478043788682610198280399206606932409241365113805259659341741468124267315099916160501710285693674740470042864911717657341360147243578115335690445523973121868474820750993224631268127382858256134411669960970407649637088602571679410173968372538120643094045318801968247256830612380555274578805582166898725177351013316301979677527871488500447521609663619407094886309578824812125452875330237583245899385063919734928715833461238425736683012583088115661239157687630585156008562302336151108255792766678042618871075575962183712739225326473076992434611818476367402612866378562640995027094719985118568923555188742653887012938485803446368256116918246243012071140079299298761230438050550203534766777679083558419008172934617497469291562419022817012897423930791855849536659555060226058838729685671210200570141345229111260211915541469618398655632484268848670959317080197985168443698746473206914797893419023078112468915917626919022645140640430438165275243327789927023830939907993770775122918710427078734325590543760740512606101563802130683765867808090522715844959779461735749027946657086877510838725722710215184031313965071855108914593000223813611973405258271882545689920148875606020338613661875919615975933905356624015296396369889382275303764270748092980084063185990253143130112881436358598567191115468795084645501689842382123158528647948453015536248900207504690649280060372161548742192198133182490692896793262118396783410647841102810671999987292067250521620207310918302914425875257967729445973541484590219417965842242741487585463625414182508795339512365595940341054153319920388306191290840065905712660880038131798782624278346412125341930909540741610751405177441864514846673052169880483007015333339620927145526074518873131731440425071556578800573828880141537508697648106684281532945489111231734563827354509823444688228957369750480000828125680534207035737934534562712592124151953849808719001746580200022040238168268485149581906786716486611746718322223673837926846138453322462523035747319086602328358650757143005537460888240416396809032461662205420405876039783210519070641273264878039923175133931077723639508515700792)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1775077670172470359315650341518717323790470,1010485734540611061060589585573932697118999491566842998836459911958005089628996546931332434281,170161873994429165339270841783045409132,299850058390707948902664563,14541436274053201702067467942909499154259724660,10393236287061254755763518381346979086669990366,275667114023160361093581279,275665933431539641534794208,2911769173643825057766522833377,1089024545984371804238181970795946450635240,1600839801728408045203553976484313907153389,2101779314090922691793496211893946139363822,50021660369634996829076419061442716504825833059214820578445823]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 28304439338619236877289416134270120031216396216780776779479386117878862666551352564472452211861582484802537807641219263965493847526656271000325949551016529646663410777756691314805192770650412614691510273339291148595684925937716409097848933525642042576860546854626950028652878261784451426433456104067678866514456136049133047565646892569715043904084754396547200818738319146588819915894163603238349083207440245603155511986085283685547297603292883646643370576711170551770550474707740207635760970625349566723089839221110874299173587633010945553331825333846577584361669976212761838956941204089036991773401570654121268193559004632750564372271829911170091226323344344940019896288873305540970812581509379864631348328652822092543941707367436377370788037967744504145847368497416770703101213075635407511320239841944211943733862688315801599209869516302399346297370720961762293514337508633693612499119204375326231388157748457455035469566679270761650932950765585447445492772360473651806723256065448304102612647656236160141885337678510873849834761749605818246409266896166757512161392217367918361685870045375147947693481667461834623127326222362541375379503025037769044188721257379478399255098376890542161433179477905062741210721063891192987600695176690785407890528300118341922007120508003880997197046400070367417754151474629718505091297540431527936256548395487085266896730854562986797979266353582483137953989969828114630034231181420880885681297738205800758333180297386770967015323541320961644347572455283531739230220282567093047564099903602147821539181318067261375730811861375798501266869170536123755678146887078779085603827640546993262580205496138727676055357407972336629999242217809715402208553126317112637168872427103555886208891963381266459977111209706351065414553128615040998257581699988492456297141685961063931804251883839791103988008817610420538701234589084975239929910016360810819287100081781830293805973894518337827651775820533739005287106071179470097086353794847306956933504632945418806736923800844370149454912449556590280496627314914292322489758830698313305119670209323802863107030328711721919975738338513780888815594237726254430647598441532865794259688291098688473049750833483816252306052382533472478840419236637713362789266130584057007295052875953140536187662430424566415212706891693643900215365135699189348702757015597339102685571543874155512609224615000170747631218025166662004193747139072414709501012353711901381505259091115739882883073593643248504461997537182905840029389603417438716558719670824258321109950407428751337407720783249833787353942074761187477488581028552064572099435887149777328145231052915368611118431095569338871297327441401547238837041450264174099214305016682762020199613322614823114996219776870954311832713110333530619517404051768479744178802832173937722988)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [17306369275351488121535403274303735572392528449,2112593905682554702335865215998115554282053,45803055684596684840710143179880789689882685635544253236202073,2258264999701097305330195515994,292586910049096981746993755,298631539147132740732275293,7160558542803460166258722639326449779159375373196826430051,35782589513487448876817357820196818573849636841826133508828799717951949416,745380825600771965114739376799365100679703916842601164,87788079851,697488511822726530924567187219614448500235143395953499,164843176941324615278849690179581791069,2258244445895065527899312606047,299847992103104144410397552,2416152137191602775020645687319146810908670154168622122294089116987043175188351923,1328270806697337051794098368708493661634747475450511845684600263598737074129241122404630219715,67812549733225971205787048262725173695008772929979264837030221137038494105503921482140864393785854958,8277878760530870476379910660243429887187783880237007413807055552463157318765509489126339497905151]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 85112551165759319501547203769107397311882797675727897246470952221942761355456448786868785470083096138384962762486308331829437885462246024865877512515125886328746887025174908706496359748334100602404419151762381230997636212344965700370810489688664126519776943585095794487736812306514135471439431503832301295248885407492786150119125290520674469637851707964173864263010661868320478558729759811761461711237444011305640249375099087969546692474382923168946250540673941323378751438260889588109877851521049125780503821229735993213746294643356720444762619608272046946336840636933429666813189103650725627282629449664317679653863334667273820027043493784092026820855065314163416583699197146158581480380103178670118438800172106550366539321695024543041436052966067992878353784119214650837551905624626084857505152769523638994607652571113105040798248365507189282327212922949953714188760575054910156293235641281028507653910622686440193835365907329052718560575314586561974299909753948616661492785858041857453171085589267289101057929547648933223006584015534637038130588141582852765048642853622815899369091148187600190900455249047034865403804707454087309650882824039175507038121116674172529004770287235082516412624125643216694002757815143271765085806046926192548420631224789809939059176553686612295890172389310116599366860356961267643602286948067666530742863542549292013436876838775514525288207919833175400416558231110020700416781372524892389165619634649709302420195401801596700330814525076264135414424625986165370174047518352310960729079889737075633798917196515374501137109225934069831831018093011940006399037234259558676667422260616859373954985953599458929800020876974622122191309325647176878834817934665713458650489572803107012868089699820107951900531889789733397141266138681427144720622620771799409873764352976581078916428604482592510789196087173544841971704038126892803019739167085818698439908150850243308524018841820303132827878997879240339780528498017101924334920121258374840906485175124271502742975427549696234092257761011795353457998801077592078016411528202769440159139262791064122832551018764902994387282667053943411307278334592122351213756590198531348067863326930521045592881512459722656815626309406408867918738365076446425529374215489775384209214245277478822680903200047292478141973798209720745075919450723403753986791495956661191153271997776566623642470336112239056597869823683650665263505580682075855838296191491796641953446991328551933641485826912212486636435548963947739578916787158988151007611333185932621293044429872532715508067130801763597452719341515760894432377322387238672468217644085867818317115942290146279121825469547928255071105632796319056218231750937686162081812434313573640917558354218455962344424227844195696219967651359923359396534765907245219501274345623129461577905581082196)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [18905463995046300890041890715683907,1132534162887086922190709181880068913450105,421295371734089734562552594285429070084491809889600175521655180442,2258226307728559094914793753755,36307083919984823585949,107429782265651923389008034044117349966014769745059,299847992103104142262914295,874089792117489122358502798802271539570221599662034278,3228797882793589100729302470020,288967658807765583911931269,108725063046,147985159062335728093983684162730772525923862531463,2446451224648341848697612750216,14541436274053201702067467942909499154259725705,77540842317200240003943175709670554515833089941179360099192206,2112593905682554702335865215998115554282897,1268705601447907074677720044106266710658503,1606287641695408481545290567495075402108367,2258216636322002177876828769745,9538970687680587308253813527273739828302650392331296132582,26505806740754088223301979876884127407832945190286766152220120515999190509,4463073048134425553161228208605161896762707518718352772592,5296849397954207991355728323108003289789749356498298031601,11419310164863793605491274884684469730076151292,281706577456366149586603517,51427657682384001559339969447102883070511990042414068189908479]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1026890239695327350113857468104531126415406456395324855426949970259586279575732310079089251629588251141691142278810830930090402749261309590053351590373782803468395644271787742883960744462881228844547172352680256940705716927645147866135641860251061194065231600298403335720388124831754902126904148407065246373886325510730246488400378447637791975038816996108930749003543037476691875458425645529280432123326617249375646640809322934953206205616820913797667963450033060896214808541450373502972707411824521228891504223941497305254866629268349532643817727866977187459696466318267881239690827011775096343676991008927628921364560430296213507823656194359563875898470917029206855688519948276569678505577166785627628388920752349034946363876232670945958670023615148910555958769080784208620638155922279613759064116683843518421349458384293218862750452114709626986679198905128282849457156317142378811735275950113084437154464969839250095473350153781050371582180417898756349393316395370444617047535326672826783907361874725152899110266262461025586145707512781025708581406042284075818450186203876003329943085047123309401387389247000783140987241225037793603654812107409661174127283935383525206564818794897387156322166504145734188592357524705507079811446898196681531203480133224088021485222921877568446454960853775716808497426256213598236173922955693505727815603816924351990553381234648555521802957432514502784765923790281202703571843859761906913324751390130791495642898760497298727769018684669337413377274224900865699560690934414245808390074211403570390603914925179573201089535653539082001954974861574555478959902924163948741690500424619033014000090781377686380882044446087649261184049521472635442486505816319725928479070527673150242563263459215230835830671943474206625236350930207047226360072557306799396817197143633335504940451648267877246207306703949306810014772163118612695483959397244136596654307776248686314191399712111236669533183708422545643372835170607882732649618237750827677151628253931318418391440378582578258798879678820540876931330062864671443088167822983546861934713388769504563150514365354193437943038070627714286098545289349676941126282919103241085918661275855663407583478826152220640598832816950367533803623801064521211551706384660580383445643952073045851660395183533048369782645128981694814702992217375610563765776762668590385878939977205969191071457172227933075553547294570530844842974461751719279314244551554493454276454270859916145054305596512102392428029122457824899978947812565932710117204080625842994815530042939681165099202591226755747135017947058158536961044391031286405800178866772285733936735344507973215848922393881959433775242971882854599135008081392225862078355496289096011150582887291177543575520104447930280043401417902895130571237371409251433215298550649064494594133572)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [298631539147170127620427368,275662391080146370400767664,23853292336129724693519632208973489,11107039833078890172548287640476289140613729984,66504970910168074863571348914580969464223198891730,18064594612101529308347617695573779863595863763,13158430668424792217209759675591140332280172244,89892744084584091104862808726244854663921762062135,85142640505347550822694536768770814936631134932932,721435582284028034080956687322076075730733516630544355,1838075509427729971330904396856952597557355376294287500529113484794616953289625599]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 122797368481407882282075161905582736590246669116594402370796992194737709998510275287743274416024193398264678533979709366117818141006501531783489568427012940607816817210181027645340861047463085891550177431044498333845012286396144875290474039507923705548646801264516448162813736871317581414205148051119927977823958108057549068604873829003447946656463063119946063625883735574474466327802000014733008641742616578418553279244501742903384040609979901420022601442893984161193311258694840075454264717857156887375579138285731483594366002105153671998382933532532334215885525332442815939700517763982504749445552154929622781492265124352658496052879799355430344420355992454148820453205110822848905561846823329505558930601196484433629226041108332764244619900407317709694729424461218202330199659193496897685126520951586132682784055917610251277555253257430603988254479416726183066714397295571210997967596555016576551783875525662633861230918812587623483150619644414563325173308185941232614082846646259427694688751945064359905782376003796581895410305408984082178053280294711529580977621925720054560946464555783492224568004600920731877954888225300353656044725229989920918241433099006524256929761220383686053461753240122915044615491781066235321077547745561914184567815387421833439572152995465318405636953750681245196222212305518093439704463919026513418931367035048054455077111095875736735946796457855414283505727352576114132982149369437296251146420808143065535316152101618372948821047917213072984760528595462678294595877502469286113927612803388423982922216331279396009143613445702182686967983476689265243325397467206913366910246448857109301975922922308428093874329126537273709116887278782047233035462609779166306735721698240886720964274864533224486230113878633802485452984841815111061868046672436246256521369736933158472879292088939812468453642217338047433121141002060675342902308661774326110261586230906778566584756445593905459659500013049102244921150341902877540017273278393419863252038104660861604440821527875558134727835608049688880576847664700968289343998315965545158146539526158630143237414293033287107948376459279904116590490140735842250852715071741435007369356292305857511928909109142734004649332956709407613460674690545600251548310542850873522280334124568218991332008266946790382533208853624827958287381048479273779912050130442799315917677950553997674642068474487136423809534488583748937454949115368244011172123156420583184818257382577099731171051739160950947773729449434764170788011564242824248608812113657795245608903539611015778104250405817794854741794356401834190874485496882916012371200904231948102052030695141290008855476977601661883173044388989095192029909798757483211076447920478090723839370512708574104021609767581684)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2446389566774615638922893643784,880078295210365871242674872370273712323833991662882929,4463073048134425449704087954738788300845446701059754119294,154869828578933998162420417129444036853,6032599937359158369978981173327525459813115745938987766072,35125771635355364315489,49419230341329388210271374890193410982080510410687326449783268,1241471046364952235870954422574893039636969,56220330426838817527364494399913036693030519093927061084295504571148810369481380330072856230006817464850122822143]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2444628362287685185467517562054453947770736876649005777491069828559693679819748248303172240016952546631168010915536946096997578294905564016234743592551426561161153625321835059532339314015911105426914334087134363295619907008827006184729715753946150570721305265648549420216324580836401452907397128768635085875891039649775734980529776107933446052870738562630582468193779249334458751086731563189414241482987577545884228698224209633833104419601245826022149550483251295851822806924445281069238616767381333296503644072215008583528606321423737469964295916613587857965158460204008242876957609808188463996873028214594716779534678810076547489376952557927976106875773144497957882345665055570481162537993855597862639967753339681196347392916302365351024400776826039290121440578820692153806922823022347631500153706198306969503533315167270688969674557032522610350603103982214853880957429935608845765323423560288916537050623892603692362097862974764249969179264925530381408930722234316825018976238688084159149806048116646181065531482392334919643711896140907727293313862278872876567968640713746020408167156951918716244890841269685391458067381521811110336332755368749111412307306838130724826398731367410905633131412831720507899287596116669155717921045797596445468994254297295408737797765976187469565228775006580959733488597447204352508722825311780875995783808283410483811163718901275723345940580242360997926839038018995362659126883621117305365646141626935273433884753818821588870392508204904041417654135440250898921630239783551970809932626208176864954614275588083555220293514097528248179491602546924969810841387319632565523771897464586253171288208566385429682925437658857734637328799323722031628888070077874287535211558485060193438339189697139965935387518327657636224859920519085735929024868580306450311713378016468878469163233767748664360539358614442343600691709997921658398179302182357704064619035546003167355053823611406488193684439842069266064884830503934825731377715282499655181876139825277138860935731533294678610819397410818209366711545212200187567969844668497344706763232736934231363701853342146168597151532956998272626463562733510688495763947920866384616554469071503206369849301100207459742736613459843167254627002823747575551133551384406667792518919001327612928419635490168272742731207318892108130489011994885633610697905375967537318081054465371647422724295847690349346457386281619747235157976415679204700158933093282228582134821171771051942659285641936485942588276342937779587971978754708075531199431857261407238911808501915435760237346509041553885462641300446606957591509463394819638441418113309258625535167957997034795690115757500172857848266686887806814195798591159409852249576201717969862194653431119266891914126418405128034257161813983829854813402147697202941)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1350404611154284180420484125818252733764256,10393388733562933450035954195442585028449030856,1689834492015244971319124693846528866014273851541025146023456873409469257773241050,58658045102207943986867302441678929408323565949916589383504604,2112593905682554702331142002794534424236767,2377133842644592566745471243009,736403917392036125151089605482602580838566923627353031,6032599937359247649183690100108199876418570307631231226871,2258254117744488417888202707964,18499696965568594050740807287493631]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 17559606693260898429252014353563412472513141015125938862079248130704123473547664324160298756492232523826299849081266775880175024186893199951353021460164362865425335620855531688134819094898628032466375005466699543745385672245155735043362203636813450536503064024505403200494143913431776045550389574858435596234947353313622825257299469261047971545600591389591112135175134774383775404836219118161432467160692146211447495852047506676443785042720344003124283564931094885154992169022731944961196462220567966180746229279518288794805919945453167323100125338245667648726737679397726401865387097129738272809670710673039628998759764179057909732377523672371563928935196602744100475585868924510990272322653601868784446734582749428813373180543898235894934992585987381923036846645380827231910447957194638784188812559115706339854905247617119469289160555781280370727058678770786632754869225437741829638898051406075475469329321418080736760003464017588132756048123821743480022321811867024783483514318531248671926211972254222652183316619420938010451554021633829041519885635160924490500620239092133932608636758430574493714978854684095185678822020840931371447116590982492406056744970668872570652061421773894765547998669735954907842499676514982570664606043567630908492331004672599922493496515515639622200653547845997342780483465864455734855907621020195883073375937858101781890104193596405101910319708712954514915331655717753536742025787652810828526336299554395242935029115778555294927928507562042371191771368605794068180958825624465020565902819650625220913584761592239796624626260154874374931126605739310412199737883817959797242980686715336131369807366617781087842342935035970566031971557669314654356598686268263367222107445792161941442920610588952334778043869377280828100900497922379032358026274930311736225225418703767213510670357324690800810676966985890014540435921391514034532576743692975823224041136430894714800977713057942485244437781306571528945848688706223952596930894621371675525641112456091406070036304110510206101527703005889443014659521767610295756666794177693007904238962540232514375879425128003350825677109832138035263483440440447136478787985791248922118469134693104865934329036136234789534051998530327308001262111239283186011273101163482595381511151196329825090413803043318697534051201501812226327161697683040718454186086383024070059945217490250708141360960658583742001232835201114315290035511676485912533526438330208414125576140264531186391867425673993221688119452989788999751545357271630503783425928229848487916752189594914507933709720325038971116007163912676942072530652166889365982309564859933023610059415721800601183832740986425794160852243093793661239201770695366826077257151727439753682644526724582355125880310660263294734741400983092)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2446462108965737588215557739663,3329948381294522812510216792937879184946276096536229329337796517909722,281713366740963374803440944,154869828578933998162456445926463002039,89892743834125635227085820288151571512646445520322,2307798319817230951899246810563,256318692468524982716224965,383448364911525604507706863917454365587604459356966663740874511847,8277931731423609184555717651333091989570542806819491806557107948079801050959011112049642112767487]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 36668769299148107502796328923187451409779188265119274270775071428857558014969107497082491980657986426471955160380773736198392316104368424033922308261849360617934260752406370477858249086053554902620601888909571297434061729917890698069800156003596232755458599286464818379491096678421429438691625946351655916762802364674419282701016759775287050810904643250403586005111079236476533398686111385480640397260011729427758535274433375490502827190098630435194118739068323303128043269529638287281709629584818138042788770469197458586412475015276466967419585489301198048175034617733366891481918584465509358078564502851144290923719561365992248670762559805769286128189617896835817470993149555447110800477117014199754425703870140747660361803029813112318067163666727355873118463982258387257151641830078709233760579021633862652297085709925311593902981134475707759724709242127300082302148974895609969115849569184217483293194603773677123037516461642491038399236072848606233233524888460539997171028217723364811613561542077111588215740562250179014854797046041257873504385165176885859162070138757241614226584721360514191824853038908688165519425218737647546259368522594701298342492852380702740227487958145334211148423359745454090172452662099059834642659380906230665774177069305031656005765456542018404912323389074122699902625666488808178438725506661365920027943884006952999830216547976620149982796342872695339354857289611401016776760752473057505792375567580078381633464217437953185554415888633894814351365719400021601244801860221585537006786538435923499122215709781535171011349282971770947029822624648202205963006222650774999534181438574434697460656712574611923589631551973473555521193393154049670695199390352875111352320726366841453830087016267124335053679551517767444197712113090025054913465327568760334007063414383121136062301276018989502664248499917633082111400469733047298645007503734683925622595164473114664054504642647878661924026757308583915670183225442992919482727673377318867341280597132533408043218123528803164519559958939323945481442445661669145866784486360309521303519580398374588150233820957419820177054064591238387938374297666898212988898311870589790329420408760415106970447683779315219053254045434874241995235945958408383649114894988136074341874744557673199644927245409492857615649509202532565557801072336557969491321244856675534487216558426329428365456172568830968056043523211487517131716821082405812495997974432035974414444621312094452654641090109171295627811721653715810115508495068572507303228892304766419717333368775140821548931869021354979045343498598438806034477172909448430305357928402926916346754206974096967804215205258330826546036859103562153668249661543687258269582363136383780501609982955447730748553239831991443397247101982169777667909657695322)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [355441753293967835296650786,483825147514062166035853549552728901571989284727181412314514675260,10393388745527364774414408016497043865699112816,50021660369635728204348628477746287889653384041985747458742168,697488511822737431260288292546596983967274554823825380,2112593905682554702335864657507780221163494,59060686952412956586786499845759311104130402506993798111320057,239753088133527659973053130914726252280394420503241273737437015599474742417407]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 564666141994909274291648874140873598788191511134091736774898306487770674240127991750506577361975539916999882834127693279918461940522454940373994447582440169782177903096644998942485855289540192690994515991838523979449645136776872825204017410105475884707725377271804094833337542343793218508322758111559471196767022893098188229375348248992585402315780262532636410160530809758176523782417850771819184405989020793698339828597717379503346003515183772052633296556269041913944780564227805175247135153874920663104307656472422506315801077186677686685705661012178103024312429595344680233324907266410025445041378047177151302514469604172755370624510120248149742940277969994426110564759480638562857932382539517950183468540073263045206572707654342254031950872186470574043815796368317291777671904096552609202018333755640127693663812732584275763174811679417650896345212566315829847860735419622675279559677468371524696242086430121885656710690513425827792706468381086540083863613155585174964598149637293811796174141452166163292652738525892656449792560169076183806073396562015223923451536707366181031307116190868036422004043645576352432554316806046124026552780802195705553720499816792983605996416529397058333994945719604871038299668702594775064550706233818567440030018210292329713538219399497203282997736312342753808262721573355128206540101471312963226352280588175431717761002956038049168645536002222327096891827829588172462642421819622720244754210305428281849329153838791767592002665179226816532073217203660270234975794265110033227998860849915041123774419145679907673299576062330534933003497988407497695790030198568366217893853044477455442924718639083420213070517881905043572653463916885832672474696536952542289758451830152647146864943800943051789927039746259743545287544726962688324698050621467288458594224955289728070142745569332263072329952885734988581373699187972491867886732667986344642279050810631776724699908546491444821939367225731838901244895526327968753374597565000748312829918907280049123041682015490811536349835006421083160529120218550798341754530247488809141009689945862074507497871168889843023989254670075206915466564329217363318888725905817973226027481202957741126541528427720554528200575709466235993048278482215267660989234457863879677043084383054796539071233651904790758589674562170253502934601558926118125998584524144099509663031151942428645189874750897973960246590245370122286725839011224234485036989442931527189869208902805880188653043434731659304967422928830705330424295644864209594952236470741777020316942466313127504953116689689759826094160780085966005604759174690082098300252872894403438014130220569323428329740128892731546837090463153362930279214147055050594068253914933409867579512943866827675394283065148059721246793005894519489160677973)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [15344154189571833750491386646361545565360904218,85142640603361502839370833118296484911493501442210,85142640603360172475560110397930037363387149080866,4463073048134425449712065594630610553918377789074301999422,85142640695928940465832374507317608589416697715044,298631981905056693668731238,19554550619967972547907962041293198,85142640603369478207345542613533907753855183509961,90988870312594234022963698764919398059646692907516,162185370095844352700323816928892541439]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1527258862937790328622035614594058140235957379977648355249317725217614263712849088807851107129880740576415118285928056469533689112726740247475548579474971864133688970855028114400542619459299024357009611509816816671663398611155595231248000776397261849805513926780323134553823245131909686495809815493020257994816789907709160498910083237392066892701207875077085316220708501618424184888102571388877406834939112136116720628244349263507250911783133745616355702577886683290878809734007339337975667984115638109359876479017118604204496811060524333729963619994892065376365651249154193267024041403591796953926575200321192554334135603571439072729843775280326563852136611162335248804626841038677759316644204145133496188239468262344120126860673009536530359566511829525646609263208319059475739464882240807192399497599703530757433741879542712704463603100607720282809470828529785170384970500746857087430298645516471588294456406835428683463112132178106034128498812846685392675688686443905755530685703450350871558728409250080285316533681239961203400103708120189715627433116505133026294477039842098437167148295438381233715136584511793095651328319317713793471792302400394016737528908984611210135717682962731923384691744280864206330061827275878560032558424940901928387159479973023344056309056526341142103892391581095410466205198043494497754232093149597662926039885693787437541646214622402368631409596762702914207582020630119384119006272511706538909195721926387929910865108679452238682032065359732807521626480265120882487654801450697998633413869370235821545787917069983982519266400891039757550413653403726893036112853725341796043978518130819345371766497567621383803183228086641751108446190721881316140945010197431721499087599864027495091165853954097114971027746201887108339225977437963734318957940429124829154484576036729200376804930491176904246262195182408132370974144955811588862632625923276600990481793378672348783584011918196331337737357863907146902408764863286531355045348620105716866258220371612817218378754120184232859088522221486813392087185425789178132726807228054197628349100507121291665215407646261682902641236527585148378042579671965169676033593143772247879363438936194412727080269922160749751419686136454909469111467553341354021601004734331295255259943906341956882156195785518078081296613379015208298965399102126628075464166739870361742503515546364596903277569753636391581137053734748327279554497020655523842792311688964446405333417499221077575446497647751600489206648933757970692103714630355250743440603410038393261790611610836329170500055258899929771761705663107756442800103738370389389241291718742390724537432635708742773877972168755668179119171415379713785562116807936720058009093813315394392180646050391861090460700436309495596602422758278285)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [35273904087050425129741,129357971318349705363330450423425101682919334304644,1268724212100508375970855147042377667468279,742387670292195990917415080243253573548708866185255934,281709086465763952779418623]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 4650570730462190776978068543815530257452283595439029930375488647842784262548793558744161882157183864502187253221110930569329446410396498715175691346694581208280817584117618013588552565406132771569061162148975741667380498392617221730844868603993956906820127683299816600911013272828537756159659413717110621682494648859818810996176904299610791151415203445206898915051738939447266852561332490115938838757439136044621366643251842273385586222167524676336236635191849706933366255209435648394474456330805069208572042471804049866397511533710180178437074825785154492479359781089761577457294115066881895791041158889765542933382864233337450765402702762727179160153516430778493444255350871224859052462799615592914110957026993111239986495542284682314837192804054660661823741309087210272967908984730501103851188990315274147469406544217577551038447306790664412211687181010238030668557840413228724433598922138032223611803185792708374658080244155065481590986900780065501776226343371054189832777930554745577636162315919825465598511779218634287318559598472058637844821517601100462407767914285099078866991703191895860203337029467523613379062029109643044574122599753276949925747887761873713020519345301178091199393440613947229619600455117465290283247954504122371993136083425545408370372001587314740144343603690844635923901537022863243060479068492541431483712887267043948285506132723125151835494416897912697265310861513329690429729479711311980394069681490702536263590656410442210665644868639709998729539123766271727062382767260726976428945397292058738623218705161004061599362464820866118544281807425575331661044836781161898645119243655906265315984506292340067334790456385884502761062935450675663379294307345536671180643227489048739475681986830356719629298567385717405799257964344889088015421484969462254598406314684109829791350774821049844992293579022308658353058787566901862636571177107810967097292433537074347333926083225667291083203667822865188892489611386740494494880303404080477778346670958717993160700402219042272197255478348967763249740399068609829122156153683147430499883442598180311889093961248083991147755785080211438286039858905063276700670816264456714547567051908738395991258272682800331962201379440547816054260042764659116166712150341688570990270283662071598126245575851764878793860550196524569856203087780211442760735809005700027308363893314777274183630065963804328635526524525486084151364717903158819186837613533950301187932921035159022746373249515161622497098898288582306147996719357960721066071429182889347765166173342142421981346594714575173369806910198114802018837435626382690094944776239719020932918863496682707719136199632717249888634651085097118194488998594488051498514982280927811577661650046161054240772529620382705119283930429918287305)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [154871289239246469076870054396476021882,154869828578933998163285108257899175229,298634047345719865560456511,298639065761038972306578854,154873560869122078063957536488620056027,790283271378309968389605784157265738178646688647142911]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 29040907099580573252831715004506773042008517659156971905240826115392379811939447410627937550199326678465602512272799516435523699545268356104392369882035516136322626917465075804704705473266464076415568570313879093316010221899491715319476989765118621268338107723714955470531012708556751727364324612362533026058251597880487130739137194371769267659025859956619737092483038954391657868850646678063260129213328600115228042261677651579109814772151164627585478566629481672452186149160884218003181445310701647003471514874603847353049948073347283010256424340619839365933988958902701769792092745751270171481429365461776327025949363230783929458752572785588023346892042954767624809801699669077667848244361033690637853803150866007720884192865887352629152352722883128809326941398426260396216036610174026885965191384861245728150868057045035068626093817581772669335462050766320719006292000608211180391985538436057089396667785997366987690249945567387796192460572469755468667571859102704185700348428817737494262065369958852913184122414629459768492260500281875357987238643593123180240838222325537688690132810494923301755481554414090633767277930605117754295541690507139116697390917975744522134530185097917674410658704315927039295610196266407303981112284369135664651186082484372003259495947318167055592902793195643115623224201096725292845691048013159528567843147334795022876543617936031912318726072561358810145215787709626321300022833856284737263852146593017735565314397051212239280786081387612216542117679476457841726430657470471341371802604994891458700072296414407500684157178472944714331140724234570584153839018394680961762271814017169539964481150714259034285151905271780517131033431880913371255917146593484303641215128482180130434715975196271126828603732737557813829046253416798297368973902163719883673104488063090159110254880987770649397112149489571525431524091212759797339439166142399850251108371897759579612836168742467694095125785731853534038676700053476954007897399451340284684095829333829907593177204481905791444866828029619642073419669857616997439114335473827645346883941631569231182847127028270505837241651056183350844475763126012617671735291614346851802169852607061706751330750258628076701102428635793148403788183348888047120749381624925878486468322430951106306641760493219321765625340087983925191064893383865687679190352001952266386463877276114666442863498783392786988281552876278772439232184422651367624318091013431670728451329167607049356335605555037591160468344902229735362090720935289164898663499763496214942946147974875587072723647418227396287498244361135462286028164328309338768939199825082904824632835690067701198521684409143909597710282935996782928419449438497514017745407014856121057507558785329556439594569801994253293961373510176729018736926305)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [18905008371451904072492910985633299,309522645467199111530765844,151546758589471708480196928275762142749,17218135440667372909555976945483306355996712487,17976502334882053206768992130590042262776012329,2446389566479467733744077757994,2456371678336679594406358769195,20041417615987626012520638660730431,10170141722791396166041896055005532119213039170,1059665426160448773738092632557074574085586300360580715,544808721696096869283431175605219337073732443873435348,36454045303848259215063,235293071152584548433954134452302077712,1965591923172709286119686827097256353816341,72317803080202940507530825779296174388166800707369577768050463,275667113969011607881375524,223468942578914704160948825648176677081227884741149109057952509402603772534571,275667114005145962584104748,682506657735528050525007671983548760600906144690692023,937149951986963360009633552154704787359347724021741508224014106614188074570907130812789448689,837748206061597295530900515879146490446159307917237198625179305959496144519173529080303946104802841747455]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 3174731710970336942010951278445069933671418204259292886768254657454623904713804192414683172273090532445915359217983129697431045752481444103103829059294257971664898679363055800428737906586512143348138042042638169191268017411898368724474764463783713064043654812315064179038306547751666674052021543940502092363439159144171218169735996251330935065991573535740729160256713283689667994870746426866995650354558234200174099899847605697754867813306769593409158251973674265210883657424022705445751748199118054638155485533009414447113046929346867082358490169112981202811312838394881209831197645973127403751180099676044005372651409400562835778978953926299629370681827881861002876096362448860000663350259236310695761116910893378219457154359008584024797277134605706364247320061316253556391257659637675510629643585862910582848341358877544921852653246422714175636527825850134884044833052454635361847059746188774702387175378435179099785481694786128756520357940642188996817866523640496119378649444732323161087707398937710652130059398895943141940533654903357650268942895943034392327616711820015020843796256011054797306299412181990883197310322260608504208041576318215005080623832702347156129913455870638302796181509317926410780420817391794451253051912933770044589218421494046448903601505631897127711766626750344506589421529356622838855589232855406730933500435514458117712227769724931231100474365343746709704769165428708112201950031072613990238151111645620338622364094785195740597966591512250003532036875751167674911528422750695140517183786685279782310236927425765421098252012019673187067218045978492785214513058685751896260128299226992887385255104939635992024725355959671042078699336269776046648908916214402657998290602124007951184399927202172833260325657191981865357882929597369587682180832967620015982269395527297347287670868257081771451749077401705594165480775640313762096526024147082435305952550973320605907982151296115073049965396615161399962830971747014822898719727830907200276829576162324109119264112613714528137979806809944697503357266070371590666997238005765490773427262381803288643943459067530859808748540601492701034463925664636297449471950031725322672946235109510036147045021758036777883527663351763770862776162050333722524206732740923654340936420357561232594420625112818805610582941055937951796521779547324091448033582879508251690010159218935154151514973833839606916570071994778176623819544630091164232812819048359900559969271779745500773240090671666085187151403652565186435027969008305585861911674887635884233551113521808282447176715241012280125958324789243077285309170143239664397124580433496471059570148280580922578418892270907735370514736870680591138367789962180736123572207107906185394234245368870768493061994496228544736743470355858507176318264737697400332051340548908771289772893654052067316543784780)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [10170141722791314877942318796397961312406626381,4287884272430538830,35716752072029514686633,201914963991998286870929586,533193096645138707280715228892882517679960951253063500612411875532,215354976308825467247112036169812336845,16102129034630834471892474487652790443079688398,30344891577600328690414754941690074,27278923654652673847736143521574923923834066339076824872811409682897133787,36454675851785141477597,288964117429286178174230750,10170141722791314877942318796397950316216279452,25401500317601298753445398304852645453892619116963432952731206516528636415]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 5325262714512104325658125833357659227454341871443919207429376868575439417343077759536067926262276653271179249753725571453634460321345089830013301469693341612886203928279973790054562865843587073911298482072176300498040788098920190409443088314532858245506198062132684728611934540481869129719890898556649325734673927331645857176896027588657318267388586097715455717068864560240712237459241218740357003275874904547330868186704604589024336261784588266690838742440237180365007513584597748076082459691794426675194639195032075157467174161272648427836018697392926523321441511924921978918552942320645066710753503048468344627247094480705319369888139786724841378559217602717067670594353866072628829439001094566826613194403058285605251248379013168832725771005692504942044608107159931354066505788403881653435540444093165400722857452129043053210296612858754841908725637309590884396063304821337643199543360867432137576240630834717341147455396434442007433408912509090286995378832602809754519552636689121853091356804717159439821232714321642398730125615783878740504965920231401010319494575204153454037733598233947026297712903013154733160765403805241101868775071543833808676009615056148399509369795897117957683512927160725411951313404305160610761201487731513627261095719715136287262056487522465513907018123407124110862431378032727700901565724789172356740523107126143262348636207026395747053921066533147268107558176290363213726113813312293017150503365540761761887204176292171672784529251354505264543998809055740206239276523886897991499337912955231534016808905009065578994750652169012219744836680141783405793264577773820133194106922013299868999573106967406433599294668510989241902278857251466862637172369562715459602157660416076788008490511358290816122065087734443796525132856688088502811576890199579604284197787521021596100530716306786021261789118657963767926991549944067865846591270946229079215701006196790207544996412549225195975217946327793603110142906553644965760670855752119886513566284040902799864620099457273615693502279941918164983266161259794514334171720731963944963697314589832987655640807330677726872078492492884294451615613772243606922972063354775699020401458911983789120067773613760498017648183154609374122024810645155420504865090056090823030150464868673115882113226029733468979065477575435554353283729782358172689013983779637583257852248131402866997366879930931204696121176316234499819599369736472732024773991610821603735509009128543309590395159903208909639141972263118123679370278425629976376293570912562868561318483696496383356775178328454345788950296010815130601750338968231498022888112959145495538119279516419757207379643681985940506534957089221284577094878832122551811814036175340335711912805343305334235118095564678679525352940788299038400288581839152497256)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1830657577606226588987486724422212308877993571725020279269800800190496282987782755,151546921175569545687703404121692857060,406483218732799034939123530433704372818031593294628742519526548293,8207665234350993879825102716378422591000634299,4512211681030872895876257322792139935936636905382727640063]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 263594076562436866699618617056882984180782040747932019122273565856254530142766961478103590249500646826477293991900644160374733526016903183500622001084152904629502383075933226310411695393741678223137586606465577616843344396888144385097505186594693490171741972845543482232487240402838295680922244181529360236595747010566941403236792510197136311175988397787220895961726757485461433133460968975104439513959017726435079500505004840257042781209522063306553929119841305153581838947240996170698863338795531520078655718484404214669166621490596032798588201937552881566482745880311086403824213964934195973256187586937295128325305381140124891652800821181394653575078247518679769749510008668797252012636127319740672713455602572969243449900739098295154544121404818053157136703228781832061006020102811700486036994656484396497861836450398502868189063558653227519483223195225953939529218222649228660854448261610151944747198848780687038578179254449057210055415603544063425577556639159563009317193044391601968324318852027830763389359005996348935317504191839268854344247405975199364048754468809601984211471731055619771888078707600971303939771408690820666953700060787644853608585352582635369409293942211197223257208278317215429194907914448441961015446422398462587736032214676817232736003882709706467582640317737802443097135415431315490431171565928861247881034558695320215343664923137785692537991757540557322492843612920224626907952491673375758273768696172300364543415764564247336997413353749886102599740235049060640293223405642976009918232475131481268382991057861195895734506961128744553892583116878811699253018585309729254083158601744365339520171849058798085848923754490947358381208261164141592429092626496056160485922600642314493571117948757062538350949728786689940402260839848975877603322168281546297852630999807185950102908262220311928339272305466784780859883105807329963917677102856158336567724427343445971853390592678312073259841232756659843226249655009978005140683841482837868499916665269124658772801838339976459546813494907617969541089699025498843590996546760219948953350151264423587649140138446390302559194016556333864419574317884492449685122785534385114472438586908782684713834978406453609141050926466035408884064300950310452954965579745479046090464938281221236948902037988593545802427653876738668734889809363321287259365642605163176190607673560924824107159330234594909348802339848528330524344630847383971756797400724175712849885690030949764993952003943200340876214629768251194083920554286661508693941839212116059079649702791019057009248245594347084354718201352168201482266260745257354710722608138288911397381158918795651594673851068514692996862490628689554534529776419629073822239312311070082301797212697509425140467327695707727899449127829311184589019231345969309540682624)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [489630453722307956897539076,239945694230846410895832466784998712326,14929656089136176669399249733575981,256323415105223830003672395,2089866464451782619200746677616,2669334231810122658290200429036050238981586304461426255474879430354345,736399530612017980688325518868923492880357362261059067,299515177050781298905784891213633208037434333156621807487295907325,84044462527123341810412449823420772536277199775231]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1269699041146795477931369108973328757328875861924316102572983270268799786987679598970472132228074754039477401519767365139305657327179641950347354404430211156014061337512779416471348708002936024962904989886370527476352420368303813075531514389155089344657304338716202672744276650567020880424512172176267719942739999063097322866727500568776885375804886448998539083957824093979280125317732889209995856386692755687479279605032739872856842052421119925044725932531327740305754030976315055802301830268043993633282937808893569755659269545466031106953492681525306930791579696539474264807100800274440816551489559219351921366290058538060325068963429647208437376637190200513372261851501307435889946001954241556960207164926840867519137227466834812956622338607145632320805913705554316898624590444345294707582928572314957837731470765875431824449949479984281973881381966331996267791509413701884297453408311427368184865695080684059884961000537151346885079031681605977555971166120711522137502771170440325988236761832699011243327069355941142324400929842977793617115123017443160834064754177602261507000725525565192575995910945907140235850968030337102100683556564353512021331811603833582314390886588987404684371043745125737303086994520939757552653151906553397680922831625278498739728785323575344886521552019034045109618060734669900573388270539121429746110585285976156157118038066275226931526990896323595450254571240805137184954979348520985875018486267083647649143095010149715169233674507963502601827075768691212023031917711934548031967718805588070491720368337345065929109754281313934448660422558211072161665510930190631426415976028308368196503476260080084492397516065404470880167079040408384512122485659895286706065314930317941040188426855566311259849379657853622030517214955214202423996284928356095428088582304373493630145600786720389519479461198751918741930858831487896684846549840716506164385840511519099040647020590653707281140762063321707769630209981229113883749324965133548099652255812177036043007727505655188967360861492105146790457900105499300097937325962596757033733626285425819339944440443504039989902105059422441221181575145412568054573498481622273196115143077844441225955263922577252219381075638976898407385906907903263014591890277998559604671411971344759820086580335086374927188020909007665081468882285713103182833540161584134809487570328766085741344296517320965272929560701182802542275258810983664916766353425987973387683652845984343125747967122017400436109033559386412826971782985173281936927833491541690332114472115824359197477935427811596087635741430630833995547992921181678719994290161929982286587680231975364990631541226079123665282381222422892610065930434446076577911459408752906356538773066018443654924188292228030056487188636876002336667824350465582101269171981567146830450923517)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [10973044773187309487408980596462327408586417695,235287716933247457323310316045603006021,23677981789833270778927448981546851994498458643035972493763193865184304021392977323706,152212589858761393511017526631737092019,10973148219026853452701873462342986666122700729,3347527696463977645776765052858,27423927472144377828092074465552319,6032596944203805012830671488796428892203430289258477479935]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2139275179990560674597012222843728913817783550922524465371688089981814735818969806981889285621955597264743176364513580004439034409778378895841255590085768100138447923884381848992269473086577373175284523964164388925748172718699929084001419183816201585308669514221678289067715552168016063990209436630921832419539272379078409674340410340067260473808165001879000773418841179472235480045908020400050217720547179522128176885208000461325978174460528183426578138733105268750159118032802515183117142061778101743580553473672748358388338096823035626938007823074212653503002919158682188227853199829436492243974808689999419905801998981195763409060298013268604109216822545753476638003498646228488915854887494801518500169964976793174277879348124226467866998196065910241082619491432137109581857083923542360602667326860587910058283987553258741792762657463796469506156125012042026983540353807312465204154723928837260906985962072178079873530484978847299518526422866010046662914251494370993611148067647671701866339267452844512359477376942082212484733914647827130125375737836737660505455603840049087451831910567323872578704651067237278480068304361945965810228619071826337879920991095199724911819003871096324670727865922149118408089777919672583576085836322787670569152001579851016833737848121427371271740449377595799185396078504906906081184873701123252030551525579565875450638085163974968220637409455380686205811108641888426229407392331825421701106204879954703130996931138968911873508211623552385332130877887778791480288629989720932303112272948725349825057836205685556322814168527087420452707228771412979324199173538205743868977967344909017378386608112410025754140078763505375871167688484838642440717038049275663979588468805762736499419204514239016012255737696349548943209818296620555925655567156981505725494674029547207460564289775073232964342649264962630365526502545605818517374723180548636623469689065403064076428757874643399794571940746272219868572685053634559075076788057149363249051336114185588144713120091804823755373719331505749711036382014421453398355888655171575688110691892002863223188126825816531229917904668373638509304444436846720624109322802266118419986965502787766126457994541088573369695494056475349311193495738603326463531286186028579524519796814706388090021045190052013985886896883654505583857071845837464934419862580293018496241361821449757880521438203567601166192036482822998323401797430595852149237414333353412990175856638749537873629109254287054960983946767813670396184114031718890998055766133592005641042124304872748509089189657221416615639789587461568834385719546768688018747348878608582071680824939469196940002932257790951860861491376193825827018562260025475736452360762713364868300463876797871426704210428875806987342705847924760417935428948569158575649210768)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [163509810551535951336313177419775764690,9612554401343432744707393200567873108877816179879827433703,36454099353640853694705,2446393195765972232917345364346,1241471047663066080309480370434168152680886,2317672822222134127080195320247,5321414235996775453260279210814071083954498110636853258746,9465770086573421748431822375747783655677903069496228407807]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2832295963709049001849171846185450906459310159904841874471374684801833649702913666659343491439345411070231109211400138670338300771445370601392222422820638792704227586878088490778593439024986090883651568357006296481643272549496324017299152846036969872975188023969660583045208398469084401692107687805343170783840310329359377221050034165204146408385843235369510855462971399528602495318676878484296690242778430007863076110718278991216251600759412272515847140326559502544954163214448398091850068161455827795790672695665858589000848115129128510196982956625049322466619811938001286274451356655815457339710204416160321372465047311521054623983318731939764719672256300763718628200576589840359610241837687280441017508124724964776248257354357288473014489170449859901033703976988974603935868794310053910050365763417680912355807405621318680650877004100517649130202712284636055228423878818167649414125324572149654406931307995941481851617644375001285649560728169143859178008742876340800561127688506213494871634871081123992080666847427251551989555570122295037885859300922958639102714420196002552368771471902040330378719240074566039413048763415424980332649055288544573206357727779871421805916506462830740152842625831768745103239984833241147021749534835097352174881724600016789166623247156825077352445641255526843843879123219082891031178880162330402802658286115321550925181060807014153372400309840021554943728013445824063704369857349205186105904821162885083158210255636803181136056771735305381044280831594022975386575890458532244766781451033548111209889914403414744714458453167079210221516861493748189646532326625032740186030493146911154694847004216084441273635126273788261443382095497953288889278201845816707522935081356665050251604646969813674410467712020047292568225097146968589281595918600303373920053212071276937988167359307104864201114788482054248146509600982361454431756337347441577426021338345607310207005223625978156460495589027930249326613428399540537149136931359773470726260814309996685458762533814694182846911339814601531301762261124397155084122336273674320168375077769484134702319337596583253386638589529132026062813461191085918236808735395404139299458448039691710414377860704309403924555739527696673509203897390015979352233285917996719291982817473046415473537519158760337789620181877446390677392421051943440114091648887613218026264584945030321479325064219002235785912255914199256779428851743867917606694109532645562219287760493999763838470140828847713508011955981591626635232723508149674390268656118591039707904893457013768081142396257003667926505836580702116489633342595708533644749559911096068031409602140539468439505544801701021197972242693864394988017141008553940713303294179994485139232156197570097216466225103114587220291341015152154306530165488368153181419270171558377548)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [36454099353644615527154,72717824821464655378790265641809170820034105404211,36454567765394089241401,1241471046364952235869625662482453599841185,27278802331598046527731393011815336922606602084519692010373686868910009343]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 42927735784521361981031587883472815175430232724091023244670363485622745995641078916756470534427788833715905946403453995988258222743288052701040756195552660091613282371846396732021240400828609006394558256819404520075598493937014646511071633008552713083329098019419025872643305273767536083799645577678256309889356727525457447155098083055973173652926465693464224860473530453486576670938343081812752203189748727829324342928636765559121861513784565218558008268538467145951463394491127244389120563762071419924687149800470264200536956450177721954036214781781382951485524497374356858633031782208408896476560014260978262581280873227521794721322996051596315674907942589647281576950116552492395684759052185089622696794183854644796773629323166409018004940416233917957840757302419999206950767094895261076027769609535207339528615927463207987335642819998137847085880103389600259287913009411056657675068569466009433931828111496889337895594993377543885076070329000976867671370131105007977478967218147252022411816991716243131120151647252238786564260751105838066486606325763186900275600427099978564424099976923064399056129702914119741469887411291457584249659038684845731892724126515865922225497973978624120801953968137570620748160698316026170757306985856761315544614547305963433018728405759455807333756530932100883024327888454008127292864020743019466443580429105011185047460058850203379545131521944083753915087347160629449306017808673707349981980994484879053319436394658232736190820763791269250079330807710281121056932064621926674885674790008540545043884382122354544116109500410520408105342677117788344816977273262006898197016438631301596182544163503797467880471071618179477765712116327285430958206631947373952010441653737685009890229890266588161967304657796709932975509263451309715932862930911424494222985186826205090935801874249818098084647134100238113452003157837449593739439393068143819278756122706872372874975145113157030436818138339310227684075615463392929625106278501322329640135769753974866549293377335228925524105114723705789154540102361856128646428211558540152384037071325687582190479943604308469611746976618667089244161870080040622975464731366240600390613620467449232167477656640363486217726328249249442035614359624195640536806658827346989304481332493802396804938378242209688739025376609214248554096971656679367538210104214713960868133035917820031806037781905536325596481256833992166868336011025568440475081383008621487970638816341793454481935205966696285692339704193887540323688668964259264220403923447601072420316038067220657952600755799999031380706886686401428324234014450646685336556019279762211352961691699490740636391630173075408111384985761946617530384023078403652380246820005752539016834869503046504071995828282321646683467760005807657862704377881141700424626345608085)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [151546758589471708480178913877252664528,2446462111622176821218375331067,991001291724563739958392602315892132965695,969872591056988066742003129712433047384640935256681895,66504970910168074295822372609417229548840750181863,406488241174445822548437349962258373129107030574785391022939074047]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 568866752690710407302303713758797758223948806567685247372822357270793311490065593933113969066146797232528847495596765364131865727440805413634821797097349879967428304207404479212985449338990970271618100027466948931965810006978964564282464822748414467425266649897008224712697329174872082929296380610948978781622809449277583295414900549375876768148802382777015164256744489663550554915581299390263014715873255854496341495423893994504072075469316583280709151784810830334534927617591830301907833190349208933898711760628450055962755432996056503489731778321549964550401906284482024846309714104247203521077934981044264447241295738065535659365100855657326150564278676862298398937612612266268417164908700281641714198065257833409561276910655768680691583522345277229474581965923372440995582994868068743029631469771659583463332092197532683911564458850999538295822232289534512625299516035387062789957821658405771671750690192786284657856892635160286845073861183753954447736397398797737261896144916916989059852193881383181963928843766383244127263039663143911114546041063718980448711460966461182196984477726325658978646853467167828024156328518660707574006266066035002622806562354855636239988874907559457803338121842671835027517094426297613384863382407505449783211659996819775728382964768890024511926771155437383242653967895107185095440936646822159856374799738871878275747312674859126112303677135276746892734888844552986414999420170734459023108490848720558026512524150940793066714157631741868620119752659054945270701918017163452907452186120255220189830531425292455996116603589506056859112812340281484259653639106512952827742860109063159923807832269082994307918719437680206836337816376363045697788775275167871161587077266290364331559158264567015517994193119391763512269369942462051084062014080553833053327751540896278797768114735531630888341072008892018568368500679609436464715443844078984081410213432498754417938502470163961915086634708233772301179316862931160612088204772966511839256707144758519262495273575984382180048498653243019450659610416757861096872078927392481936114660744641505832809358563654864964663417918272017488426568814734153894964271741955487928514902170544822319307535422595193976213914744531432432124350562371454079004826205998756620985736369029128429381802975430281372423382031024386977780539631278309990186929692442355554516619105029728702169480820981018134497183402691111441048576526371328472829250960212929984824451828276059009203940171043731950525071509728167814914066997495172554640457109266956334757140844126111303959012909247231797751209276658899064763125906546867527738513536249039019424187779073597730236365409490267322233129881878670903345327252126249125348061606848301241467753965405663742366614781189637071702912)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [1802620848547237374072787070620,1802645027654159866505749622429,378502610364929530357775042534415816929530166668913086866676805296,46205059965760266614196034635657998919824052510672594063814391,49418985127066110435085686796329313865446799223489648857935742,378511851239553006914423861063844867114071526676470561589854171054,96467226346421400227472192345320775904031433519023,5591088547646643678233106985048589929669487833844721872825,46205059962772592561191807246481544724917113114527085724135387,152875986763524827633088460918754930653,2099769984470629585240077791198,2099769982257020296394931597279,1704665829989168265534212590491729559892087187555296289582440520139561319813836789,49419279387168621629759184466552053664941009240683238321123327]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 3089494677942917624903873621795468337668060451968748371704401748652093157098599793057441865205359515271667701238614847639829512418177319625921055552762013369684738051746292883058533577020288716134170067062323342775167804636805449568168551516847658276894480724325004396934601445617000744996974218770049121118614581510763248200632193351768192559775479020742336248663253418731138539382716824907402973480675957462676044796678819762946004001677866072238494705914752067623642727912501303785027959845639431400020976084253824035303398056676817877366738900959335865065896652600245472678462017871755196723666486786166900417192536127695845177476387384298483841717966128146013250634058583564971787810912486850795179309999984079810280822859014458579491734411957922413402155551052080407456536233727390770092777225779071834874445451219189078779415750666683144215347193384631898095829830190208452082663560422817964771125950148911849488850321636017849243264427330802050743515756029704353243225801792114481520732826017098066383552577717149407747366356411719639548325673443120869821595481230592610342425786182225848131235783932033169004597408843164122407309171526910249718847841502233064067266959696833361845811416939926618185389921852040426552531706748839273382723282702309765814017829432759375554409371063697730001923363298624963374203551332629042768494239987558598377245556002030259114058195712332024155058660633364037697321642897957031278668323553558882297626236862715169867751127764844840444633375533760079437925426036253477801928990071873137584372653734048594339608212386465890224838996002779154161250713347492256168522727926748697859627802365241143587174195826863320302906337654892276578568621071987878313464177598093881782477073526368268898335298671210568674768697963134195174275656616628707641588337953223970105812216601013959326735259268941122856935416795948421543260646766905763517873796443285703730631474750111848879226788317342413104021739781163445617167411942972930477476097414427169324780587934877138142939336099527693555418716036343285804304873665487958231198525361432773470197381959345916017023253515308148155996883016543233540539058113682322483929096251712991742466125725602934880069373616803419963672274067765976519326961268074226463853336453259965474059655679284494237316226379513131451566860124364423267277237044970783578548262586294550841335234059220665914355527755003687464074300774036656286408452300328203759394256713936705968515673774989539604635845080338202529980838095234306542176830252203482456545088113921153024623123610690825793743563470749024783090150082923166741153828841152937472716055865961698691647571385272371533683966726090190462086315144602013708652116159871146443193626830428122975047054699168828646724671468953267104270333336072873543326699995777709180176438974599398397)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [10973219008395674291879088995860714637687812223,3262536995492143171039156542319344755099076764787425034093789046141077,46205059965760266614196034636063944253774289359181744779587756,9006192136219936150265984694186157,13793137919171639298458722815635631,73780429524024416881424182432428683444,375218631726806442804716216268849799416934993031756537396778463428,36562180980296894146102375502775798967040135532216055876513992,6032626864796075275187841795274830930757565658949115670731,151546758866775114902924790552601325778,46203931929312686811251836246876930719492062111915567460086017,96835501282779415246012380211034713615465021927688,5640266102159462268367072171381707637563206407381544628494,120971837368721159514973421028873105679,120971837368721159514829305840797249808,11017651708103296193636663481790220213915283734,120971837368721153021467305503978189079,11062438344014789390541472778044161034765758744,11062476457633889065902152498644477138640072985,1252360083566924138571230257749352474243354,991021896949325532066088061999158393336091,1252360084134881140791674593789793056354588,10259333809232946305365398272362259806117458205,1268693637179129184817472238906077348393246,991017908859660258967866944013513366466847,1089026542503683179100750477701705611374880,1089024546227800349288740671117445036536097,120971837368721151840875684786566885666,120971837368721153021647449489073008931,120971837368721153021647453887119520036,120971837368721160105197173793540829477,120971837368721151840839618605078606118,120971837368721160105197136409071513895,120971837368721160105341315369895751976,120971837368721153021647412104603693353,1350368052840664906124620547905818907406634,1241471048880169133407858130442312118464811,1241471048231132026091004676876000077312300,10705626420838299420276901285681787250670072109,1350399958206964687640122643871598597665070,120971837368721153021431239322489909551,120971837368721160105341293379663196464,120971837368721160105341288981616685361,152211372587364166416036298275040850226,120971837368721150365100092708314476851,120971837368721160105197178191587340596,120971837368721160104980963626957730101,120971837368721160105017029808446009654,120971837368721160105341251597147369783,120971837368724790867296852790403952952,120971837368721153021467268119508873529,10661024929110468715079036449280463476280029498,10661024929109738370063894702952368643886313787,10750200656740397134438380245501865190985593148,10660747224800339515590415010625640903645622589,1344916887369419400633268150970793427759422,51428001003308698126336866799215356223471088939461696538833216,151547002305227303698029133826961731905,7307483557802103902807253605406918466012879251701668278602,152212752118038222724434989992578150734,152212589858761393511017350709876650368,991016579225887531377252689714670121546117,1246915566507525121383140231171529515758058,123351159398738540522533131060406375724746009868257950249695522633870248342880718363521535]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 207238194088398864979267133665496339167780602818475860081728275072198150001000347145659620905842259586696375017643374160793123982231553798993064957842718031432159385195792164946905607169201549735707503951145469368629577139699363122325295356874757120365029597333861177302950881370752803837807462823160513277051169702444309036746487639285291934680646646185929113039887538142108272937180342248606616118197179099912390367562403839044401334916616655768413360529298315000754332468876638036021450325999909776480062272848169177248732986931987526711441444845066329045454474694050085837986595006960786278262594705556116137864854473230645374740289581096997537406474155290736110460016282470349878609500875525254570038646851685424209238902487388034296625377145351021240513894105339606705066646201065518843591431040592022631234660720795405604466000128347145990654247786764188468665115212265799328156994215722880125179687426046666270742964785247370446493524496992724223313687358267586932213332721955458311526571267457476543564952560216224520918747920303402737931417217211221230044275723801582127605577531493449409868230784180392466331186700481994550386604510243670355759091640614083311704548149927885795416184689132141400939158805265624198482673342342486829627981823449213072109640442957111494614153800719399320658634838678582230021472784766949131349431491105753193377066065005125960757747676569425036834233513138086710234738900867633526987973660825812684190485127242366265662467453342605517519684666218120104177827424339646474274506693224293722314241447014166489549129018392648874413868167283755224223236125596227275880263334996580146341888544561315103876138589682291686533658106531412614348792113337907654357276758344670332918947206277687209429614613204283292088561053815806041803632945982923507405462407648524075943718409264344268966013639921528115152639746466471150082871100004447603431797910188567918315882741633052458073072472064197729916482986587707936276153975145763760125430054014533235143928792542468853579185932238207047160857340554968206410631554806080129681830896723572365361416478090950945496976411718448242805498091903551127422578193676479678339518807032503909978409200631549452520533692199434938097832421587314805103143607098876242213374666247983713455780729555586435604668419791575825709099744720924738136575624239871394017135016839732231333793302877781863380230537146436015457301274843740107698637001717049546170870638341250223018593211047253765840372842467446151217434540626873674521583220465130985829497582160300875061549946178407600412276189232568168652539339923825981112054184196384863781476605116331264972961240420080621023698795041196608940816406191349650436646857244800343242918797202941056684811821269676960848808354589014519039533344712276628270956196543905257400400279891190351174978860509638602099178765786492074307852093099554909335052340728200599212351578801624069653883104283373162823444025489464587137368160507612938259373145643642663366413643880356517373)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [3268405922373210345559902483172,2268126198461117840047091512152,14929656089136176669542186245190502,592711997137928274900463359550841419321552222481314671,2307798312290184488977617384309,73449333974379149152204844613094122436856182764467,25732811074219331302263468590825659361543883602357072512850709943782011828,73448664941130833610734894890936669090678460412927]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 47453696562298433002713521201375796490565879896304839231538322752599967705807500061877065188904886503218973289390309814742724706541439274734815510355225570725991048461312363214810482909349605331979008554009237789354328207541720867969767244468791722947172576520237699704552604887020375313114224702152687009119147147740032791455080204994147107065622244046382427466227375514646614296213998390240693698598954751107750629122704221775275195759812884952568328243922026700506039601188093826882816462901461109901469923780481049898281301983805943650137420243317594410666653217406480145405857360807706594899502202109406615346867629619712850366340988889663327193035815109819612413063744831703306303851245220180162910029396888849203994887573206226104975534441692952277790186666442850275299404054988237983700232673521251201718483009655025127402475166826722249341804616864607462904837827941498740261908393275984115038075576856257143973885666939128609285207110811689389512229676806506059978769898157979996502074489749547358043397268896003251193886067344163688925625428379233652149536569715605329775439095715711528136418857480701978048305551585451422964321693882069500907650728581610400217851759628851559310495792311508824095860703179520172754696101649466532310716386997848268910951459302559899454082321626599274026122654595871604792046478716241889737193727093681541677302683451156841693697983330713687636187051738046559076576949239050740067725885651279038616699882308339110576229040594365501876719876720662205759097057836583997544283542573706555095501117687067527761737022696486381081605875802532760866039780713642650035529492840117112614985151899115669555302624142614375003095838721453583079182926625873657646098066692601094340401025076445396896843992263566404024703643909700040346379333121985931303030047969502133334535978557908196716295174698498788809139591558667590410717834709938724736605978912085268347180243545270635914195357080430992066835951576501051360885256003181588432323886826128012577564520431354696101534127635603624613564473526122670157702729240999166607945600575141287101383869482659146846464308906941156726954780065667772585526300141692003855473439806267608678375098079125251019086533368890709170259759366455579528453416647451186200363264271474143750752794552616942689372660397147389281743329909122838599937644429474877522132371727355243810556362425086707795907949794976009885182576670921823527072550304773522282416429650614424118030699858855410228008816714338744871046869980477749973416653595171820814587386934262626955110405144476109961219170373655761376033326023786393816285485086979462166176994878356961180799208722536100403362102217933831193670076007416925789685885794282240577370467467888825045511604307763978622284220134416556271042526708403601766728103184071237654476882932)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [16308879789120261401794673440748726,14767208645420991928243270451754294,14929656089136176669467419454502388,10750200656739504678689542002968932269005764089,122303742860471762556210764967108441599]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 86780881739588485148282282951962782550402555751449647595449736491379072471547370092343265800300887668399434032135003411952283667278839482796350995945058004907030920808633998185187021097406208797443024576356752600319443762168047248402612330447631705225825716960667305240643775417719282442603346255718216787434090413942128113256022740997865150052246581738171295755786677261466792661611628083803033210436596289511197935897554835547738829319247737049736020120267139554112665651301271293711452026953884827790566003798383058492217601795134737700908169454088784096146321903731192960708623227095745185785262097641653412663103140301449444300975875913985999520274666315082750389586798043533092340503722194812261676882294856506654496903418304096054720801639170410939804912493639610037181842883286654902281666005405061044192914308015662261743976618538956017132250883558166092092145446625059761684562561015327653310002204055272300482750544318277542596085740932833679809425046500709533955400252288164842777824993743592927745924598724591203404160298309865357285225027981908637447198303120532432081920672871814550034646654122395299043252083771162992262486865857684603400097391803956610541745966390932861503576198750284234919518006768197747259098195673315192911288217967870792505252738970837744299093641144058054243872360713089798462004314267480829803492113458118604784635292072649200151894563452762684933253468625969992113193280537633832971630891069621445723604106847918468741800529013839769627305874873011007060626690603840631237543182835502798678465081472206910576913153430148169976396538975702251941426088948590779171226238280181344898586237761095300901149564772909785084067182381574770797236493697518951154216477708235121348886432429926623357853530359231651886355437123174918241245289211962177924370682962534797217907274415640646926238304241741671022620351013653937728136624755254657416528068792730414437386815053685482005105141527774728359063880609072056074560127532224486561014112850936281510204250609990434161993076783093877035133892994370397431600230455494265118162651467481159344305142562781933212644353753687833472362196500272262930766894688176590858104942613682106456109241311369128135737388259068711901215326680999944571298286181585185597823986935200075486574358658367402189668729336923403437454038183129831864227525506541790321970417807488210035625565150900753028828914648616104527730993810200163110637311864165284079801352406289139185078461769677931867322186871912552411840990579814278262672723700823131657075405936119819489480333580878977281590094624427626061260227325752763887711031076763831260715693363030749600627996233274260873685485416209183071484549671914126701674842266258325758449365049330203594362488614062350685153953601441935825000431089013950192812738124219418482352273942542338232318)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [1822467784318380941083406792203,164178562666111823007364907053315814927,1802641400876701022618225506229,1802637774099242178730701387702,1971020589032626574071301699514,73083200149126953536044873964640137205728602814414,8921370770404621423372279100862497703430911980,2709800489526374969654279478167945652412864633848265277977904523278335]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 4731461893900481200516387487461161414873395299252307552197334727868140087403019406705669156784594565186898183023849325406906123154121599580099207267733071416407989772509216579686236065671598519843570803686449026108534109410642716338718934599290990293192540190259033873585723728902626027911311629026218787501282819221792412952749652539098904708999029609078839055288084770879045367461283757773107425845541653700636513568109038043613657775878113662279019057367586492500743913620119759597963015273425930013240938656982214737294663029301909014262114252442139580793256737062885404392607346219298525395327712274230914297932449652778801472255724552544592981414390984134868570576672540332828535051333935679055621632510077509185870405031645977047067458708898400359435783259204767293626071022435890218482922955229028644575338797513102571707247252159693143386883967574706457455376544257671234387775780070393673664631460378942879909088946122073703066883901583647925822333158237541791916783216673542445083898054931325361774649635781129517110507088339593333011300981993937728342066608114887089823998701019165620881337339345696397894832575256891832389819051384545015292747354565460939215463742755469069613178676756575481154847894781015559562085147907381904921018422385537407053916619262926165395073347716610414117946526235840394868860818597380609101927199139292351306841680726872372532326771074569795618319926080236311808725371532687552290986231643955259277694562888457396998216204296940716528982809129036212329207308261053950574535995318265365133340188298072659863843815018343473582941973219475219780873283677538446653950748727958746520018906607704710745672176870870880164323553544829040923580072378165683208731597274241743338319828123431643712348347815058662508793810386972155056245482932426067361321023932626175892675587438261570521177203094153487869916816855434823637224454254599124837678823757644430809411348293923805803078695935358326911060343200880778281932019845069536915024018736891098950135844399448082010240571980695211835731687341131278380542356428017477097111544284423582243495062200226140544669249265500028968904497669418392992542458459549246108191509146703445378593805554117067863131229229144486843590421541849486936874095280245772099388289707341081217101910814867296257976754400223329240514240505625981063478657894204942699179563552425955232947920835331037238813163958138335141543169698026294329340816811501326770723780776582152999141730137649063077567786668830757644621231721809858075048574851851112966680127433372695583016996229920310306262320542393531590383328282299062304042711687697807480019649331334073304814566261655658747940505521272332505683732697458563358443922578435464333243070749688078643945153680784641353904278936)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [220046490301176431895935415]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 440 s52 30720 (Replay.Compact.unpack 440 30720 10767502039448542916078191577192325874481531657732357294002492155361770789555917170927194461731278551306161063358817600410611074328664114478736715111195438004821339495964253274120774885531922175075100577729375816825134864741351816306755091733392377937188309807947651071522907062103663670729006634135812905851938427194494476962563952672527112581562139954140102042082009206516902682580546663238995074562937521689690706809138133541596289201025694909150057821308849846639985204293312508661298429260267887738872144921738042785612287862161909245246836576340886469007451273281024552719408883468666953107574721832098959442010008131246615018225917580636949629194772861921916322148741152322707636662194712642536074393293361296932181270283846747588678697280469624234424057970846738429198504895335871639030773810402399734819319140742433758559062683788240332054599500785875146752944455189498240257911678882708198020354272003256773156076271761902986966112909884988804805559026728136928360225285380624632830521272268700960537179330237354094040754908473526567933753581051800545673667124762525082523936598036282724967463504363892434302021274401640748855645460295521939841255528653468327939089309128923732965987072908403879614213468536425631845613617023159716924411604194785501110924673242471975243325878597077133193591481861246939385309759675196901235547905998315215880709487319218854802509445487963545603950373078722459102098663242355680834513710865557426263897168510614018493951546653166550848384611773148464292548974304966396203626815544373819132116330204338898640245810483060123389151161691459137006123388989541837817760073789570368132610952553628455118649994355167374625256620010743962072719634818609619072820046854646610336827201044055225236014890718996466937031306222057023284866293920139388383675881684418802266742134922604348324557770024889526316208946956457997056364535595060566285657167412565026355762910297108063772995714217460273436234145267574181032934923204416040310173396408756199774373933941563106475919480372925658748074889667985590584945967674900610589702761181781289495373364652637742562211906495283774938972018812317595782992465401621428088822458605724998468056661466496481616571976925662690341875818291992045014320500739076956247409317516941462017338932236047915974961766222264334340675260471206503673650465621505148512086822125879183644859693991275284655855598500998633720613552951537915734301978686487105869910506113784876070131233805894646574620434210704749574247943056674065261787742328199768)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert123355.Roots f) : Sat f 6129982164221786214701300030428866569738719688230240256 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 31159
  rw [show get s53 31159 = 6129982164221786214701300030428866569738719688230240256 by decide +kernel] at h
  exact h
end Packed123355
open Q7.Orbit123355
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have choices : ∀ i : Nat, (6129982164221786214701300030428866569738719688230240256 : Nat).testBit i → i=16 ∨ i=20 ∨ i=132 ∨ i=145 ∨ i=149 ∨ i=182 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (6129982164221786214701300030428866569738719688230240256 : Nat) < 2^k := lt_of_lt_of_le (show (6129982164221786214701300030428866569738719688230240256 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (6129982164221786214701300030428866569738719688230240256 : Nat).testBit i.val → i.val=16 ∨ i.val=20 ∨ i.val=132 ∨ i.val=145 ∨ i.val=149 ∨ i.val=182 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
